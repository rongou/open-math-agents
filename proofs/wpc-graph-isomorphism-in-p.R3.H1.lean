import OMAReductions.R_wpc_graph_isomorphism_in_p_R3
-- Credit: @mrcoven94

namespace MatrixTape

open Turing StateTransition Computability OMA.S_wpc_graph_isomorphism_in_p

abbrev W := List Bool

-- Named stacks with a concrete store, so that disjoint writes reduce directly.
inductive K
  | src | dst | dat | bak | buf | bits | num | tmp | pre | post | rep | aux | col | row | work
  deriving DecidableEq

open K

instance : Fintype K := ⟨{src,dst,dat,bak,buf,bits,num,tmp,pre,post,rep,aux,col,row,work},
  by intro x; cases x <;> decide⟩

structure S where
  src : W := []
  dst : W := []
  dat : W := []
  bak : W := []
  buf : W := []
  bits : W := []
  num : W := []
  tmp : W := []
  pre : W := []
  post : W := []
  rep : W := []
  aux : W := []
  col : W := []
  row : W := []
  work : W := []

def get (s : S) : K → W
  | .src => s.src
  | .dst => s.dst
  | .dat => s.dat
  | .bak => s.bak
  | .buf => s.buf
  | .bits => s.bits
  | .num => s.num
  | .tmp => s.tmp
  | .pre => s.pre
  | .post => s.post
  | .rep => s.rep
  | .aux => s.aux
  | .col => s.col
  | .row => s.row
  | .work => s.work

def put (s : S) (k : K) (w : W) : S := match k with
  | .src => { s with src := w }
  | .dst => { s with dst := w }
  | .dat => { s with dat := w }
  | .bak => { s with bak := w }
  | .buf => { s with buf := w }
  | .bits => { s with bits := w }
  | .num => { s with num := w }
  | .tmp => { s with tmp := w }
  | .pre => { s with pre := w }
  | .post => { s with post := w }
  | .rep => { s with rep := w }
  | .aux => { s with aux := w }
  | .col => { s with col := w }
  | .row => { s with row := w }
  | .work => { s with work := w }

theorem get_put (s : S) (k : K) (w : W) :
    get (put s k w) = Function.update (get s) k w := by
  funext j
  cases k <;> cases j <;> rfl

inductive C
  | skip
  | push (k : K) (b : Bool)
  | read (k : K) (f : Option Bool → C)
  | seq (a b : C)
  | loop (k : K) (test : Option Bool → Bool) (body : C)

instance : Append C := ⟨C.seq⟩

-- Time is an upper bound. A loop charges one test even on the empty stack.
inductive Run : C → S → S → ℕ → Prop
  | skip {s} : Run .skip s s 1
  | push {s k b} : Run (.push k b) s (put s k (b :: get s k)) 1
  | read {s t k f n} (h : Run (f (get s k).head?) (put s k (get s k).tail) t n) :
      Run (.read k f) s t (1+n)
  | seq {a b s t u n m} (ha : Run a s t n) (hb : Run b t u m) : Run (a ++ b) s u (n+m)
  | stop {s k test body} (e : test (get s k).head? = false) :
      Run (.loop k test body) s s 1
  | more {s t u k test body n m} (e : test (get s k).head? = true)
      (h : Run body s t n) (r : Run (.loop k test body) t u m) :
      Run (.loop k test body) s u (1+n+m)
  | le {a s t n m} (h : Run a s t n) (e : n ≤ m) : Run a s t m

-- A linked command has an entry and an exit in the surrounding machine.
abbrev St (X : Type) := TM2.Stmt (fun _ : K => Bool) X (Option Bool)
abbrev Code (X : Type) := X → St X

inductive Linked {X : Type} (p : Code X) : C → X → X → Prop
  | skip {i j} (e : p i = .goto (fun _ => j)) : Linked p .skip i j
  | push {i j k b} (e : p i = .push k (fun _ => b) (.goto (fun _ => j))) :
      Linked p (.push k b) i j
  | read {i j k f} (l : Option Bool → X)
      (e : p i = .pop k (fun _ b => b) (.goto l))
      (h : ∀ b, Linked p (f b) (l b) j) : Linked p (.read k f) i j
  | seq {a b i j l} (h : Linked p a i l) (g : Linked p b l j) : Linked p (a ++ b) i j
  | loop {i j l k test body}
      (e : p i = .peek k (fun _ b => b) (.goto (fun b => cond (test b) l j)))
      (h : Linked p body l i) : Linked p (.loop k test body) i j

-- The continuation is supplied by the caller. Sum types keep the label sets disjoint.
theorem compile (c : C) : ∃ (L : Type) (_ : Fintype L) (i : L)
    (q : ∀ {X : Type}, (L → X) → X → L → St X),
    ∀ {X : Type} (e : L → X) (j : X) (p : Code X),
      (∀ l, p (e l) = q e j l) → Linked p c (e i) j := by
  induction c with
  | skip =>
    exact ⟨Unit, inferInstance, (), fun _ j _ => .goto (fun _ => j),
      fun _ _ _ h => .skip (h ())⟩
  | push k b =>
    exact ⟨Unit, inferInstance, (), fun _ j _ => .push k (fun _ => b) (.goto (fun _ => j)),
      fun _ _ _ h => .push (h ())⟩
  | seq a b ha hb =>
    obtain ⟨L, lfin, i, q, h⟩ := ha
    obtain ⟨R, rfin, y, r, g⟩ := hb
    refine ⟨L ⊕ R, inferInstance, .inl i, fun e j =>
      Sum.elim (q (e ∘ Sum.inl) (e (.inr y))) (r (e ∘ Sum.inr) j), ?_⟩
    intro X e j p w
    exact .seq (h (e ∘ Sum.inl) (e (.inr y)) p (fun a => w (.inl a)))
      (g (e ∘ Sum.inr) j p (fun b => w (.inr b)))
  | loop k test body ih =>
    obtain ⟨L, lfin, i, q, h⟩ := ih
    refine ⟨Option L, inferInstance, none, fun e j a => Option.elim a
      (.peek k (fun _ b => b) (.goto (fun b => cond (test b) (e (some i)) j)))
      (q (e ∘ some) (e none)), ?_⟩
    intro X e j p w
    exact .loop (w none) (h (e ∘ some) (e none) p (fun a => w (some a)))
  | read k f ih =>
    choose L inst i q h using ih
    let _ : ∀ b, Fintype (L b) := inst
    refine ⟨Option (Σ b, L b), inferInstance, none, fun e j a => Option.elim a
      (.pop k (fun _ b => b) (.goto (fun b => e (some ⟨b, i b⟩))))
      (fun a => q a.1 (fun z => e (some ⟨a.1, z⟩)) j a.2), ?_⟩
    intro X e j p w
    exact .read (fun b => e (some ⟨b, i b⟩)) (w none)
      (fun b => h b (fun z => e (some ⟨b,z⟩)) j p (fun a => w (some ⟨b,a⟩)))

section

variable {X : Type} {p : Code X}

def cfg (i : X) (s : S) (v : Option Bool) : TM2.Cfg (fun _ : K => Bool) X (Option Bool) :=
  ⟨some i,v,get s⟩

def Reach (p : Code X) (i : X) (s : S) (j : X) (t : S) (n : ℕ) :=
  ∀ v, ∃ w, Nonempty (EvalsToInTime (TM2.step p) (cfg i s v) (some (cfg j t w)) n)

variable {i j l : X} {s t u : S} {n m : ℕ}

theorem Reach.trans (a : Reach p i s j t n) (b : Reach p j t l u m) :
    Reach p i s l u (n+m) := by
  intro v
  obtain ⟨w,⟨h⟩⟩ := a v
  obtain ⟨z,⟨g⟩⟩ := b w
  rw [add_comm]
  exact ⟨z, ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩⟩

theorem one (h : ∀ v, ∃ w, TM2.step p (cfg i s v) = some (cfg j t w)) :
    Reach p i s j t 1 := by
  intro v
  obtain ⟨w,g⟩ := h v
  exact ⟨w, ⟨⟨⟨1,g⟩, le_rfl⟩⟩⟩

theorem sound {c : C} (r : Run c s t n) (a : Linked p c i j) : Reach p i s j t n := by
  induction r generalizing i j with
  | skip =>
    cases a with
    | skip e => exact one fun v => ⟨v, by simp [cfg,e]⟩
  | push =>
    cases a with
    | push e => exact one fun v => ⟨v, by simp [cfg,e,get_put]⟩
  | read _ ih =>
    cases a with
    | read l e h =>
      apply Reach.trans _ (ih (h _))
      exact one fun _ => by simp [cfg,e,get_put]
  | seq _ _ ih ig =>
    cases a with
    | seq h g => exact (ih h).trans (ig g)
  | stop b =>
    cases a with
    | loop e _ => exact one fun _ => by simp [cfg,e,b]
  | more b _ _ ih ig =>
    apply Reach.trans _ (ig a)
    cases a with
    | loop e h =>
      apply Reach.trans _ (ih h)
      exact one fun _ => by simp [cfg,e,b]
  | le _ e ih =>
    intro v
    obtain ⟨w,⟨h⟩⟩ := ih a v
    exact ⟨w,⟨⟨h.toEvalsTo,h.steps_le_m.trans e⟩⟩⟩

theorem machine (c : C) : ∃ T : TM2ComputableAux Bool Bool, ∀ (x y : W) (a : ℕ),
    Run c {src := x} {dst := y} a →
    Nonempty (TM2OutputsInTime T.tm (x.map T.inputAlphabet.invFun)
      (some (y.map T.outputAlphabet.invFun)) (a+1)) := by
  obtain ⟨L,inst,i,q,h⟩ := compile c
  let p : Code (Option L) := fun z =>
    Option.elim z (.load (fun _ => none) .halt) (q some none)
  let M : FinTM2 :=
    { K := K, k₀ := src, k₁ := dst, Γ := fun _ => Bool
      Λ := Option L, main := some i, σ := Option Bool, initialState := none, m := p }
  refine ⟨⟨M, Equiv.refl _, Equiv.refl _⟩, ?_⟩
  intro x y a r
  obtain ⟨w,⟨g⟩⟩ := sound r (h some none p (fun _ => rfl)) none
  have z : EvalsToInTime (TM2.step p) (cfg none {dst := y} w)
      (some ⟨none,none,get {dst := y}⟩) 1 := ⟨⟨1,rfl⟩, le_rfl⟩
  change Nonempty (EvalsToInTime (TM2.step p) (initList M (x.map id))
    (some (haltList M (y.map id))) (a+1))
  rw [List.map_id, List.map_id, add_comm]
  have empty : get {} = fun _ => [] := by funext k; cases k <;> rfl
  have ini : initList M x = cfg (some i) {src := x} none := by
    change TM2.Cfg.mk _ _ (initList M x).stk = _
    rw [OMA.R_wpc_graph_isomorphism_in_p_R3.singleton_init]
    have eq := get_put {} src x
    rw [empty] at eq
    exact congrArg (TM2.Cfg.mk (some (some i)) none) eq.symm
  have fin : haltList M y = TM2.Cfg.mk none none (get {dst := y}) := by
    change TM2.Cfg.mk _ _ (haltList M y).stk = _
    rw [OMA.R_wpc_graph_isomorphism_in_p_R3.singleton_halt]
    have eq := get_put {} dst y
    rw [empty] at eq
    exact congrArg (TM2.Cfg.mk none none) eq.symm
  rw [ini,fin]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ g z⟩

end

-- Stack scans and unary counters

def U (n : ℕ) : W := List.replicate n true

theorem us (n : ℕ) : U (n+1) = true :: U n := List.replicate_succ

@[simp] theorem ul (n : ℕ) : (U n).length = n := List.length_replicate ..

@[simp] theorem ur (n : ℕ) : (U n).reverse = U n := List.reverse_replicate ..

theorem ua (m n : ℕ) : U m ++ U n = U (m+n) := (List.replicate_add ..).symm

def scan (k : K) (f : Bool → C) : C :=
  .loop k Option.isSome (.read k (fun o => f (o.getD false)))

theorem Run.nil {s : S} {k : K} {f : Bool → C} (e : get s k = []) :
    Run (scan k f) s s 1 := .stop (by rw [e]; rfl)

theorem Run.cons {s t u : S} {k : K} {f : Bool → C} {b : Bool} {w : W} {n m : ℕ}
    (e : get s k = b :: w) (a : Run (f b) (put s k w) t n)
    (r : Run (scan k f) t u m) : Run (scan k f) s u (1+(1+n)+m) := by
  refine .more (by rw [e]; rfl) (.read ?_) r
  rw [e]
  exact a

@[simp] theorem hit (s : S) (k : K) (w : W) : get (put s k w) k = w := by
  rw [get_put, Function.update_self]

@[simp] theorem miss {i j : K} (e : i ≠ j) (s : S) (w : W) :
    get (put s i w) j = get s j := by rw [get_put, Function.update_of_ne e.symm]

theorem ext {s t : S} (h : get s = get t) : s = t := by
  cases s; cases t
  simp only [S.mk.injEq]
  exact ⟨congrFun h src, congrFun h dst, congrFun h dat, congrFun h bak, congrFun h buf,
    congrFun h bits, congrFun h num, congrFun h tmp, congrFun h pre, congrFun h post,
    congrFun h rep, congrFun h aux,
    congrFun h col, congrFun h row, congrFun h work⟩

@[simp] theorem overwrite (s : S) (k : K) (v w : W) :
    put (put s k v) k w = put s k w := by cases k <;> rfl

@[simp] theorem same (s : S) (k : K) : put s k (get s k) = s := by cases k <;> rfl

theorem swap {i j : K} (e : i ≠ j) (s : S) (v w : W) :
    put (put s i v) j w = put (put s j w) i v := by
  apply ext
  simp only [get_put]
  rw [Function.update_comm e]

def move (i j : K) := scan i (.push j)

theorem mv {i j : K} (e : i ≠ j) (s : S) :
    Run (move i j) s (put (put s i []) j ((get s i).reverse ++ get s j))
      (3 * (get s i).length + 1) := by
  generalize h : get s i = l
  induction l generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,show put s i [] = s by rw [← h,same],same]
    exact .nil h
  | cons b l ih =>
    refine Run.le (.cons (m := 3*l.length+1) h .push ?_) ?_
    · have r := ih (put (put s i l) j (b :: get (put s i l) j)) (by simp [e.symm])
      simpa [e,e.symm,swap e.symm,List.append_assoc] using! r
    · simp; omega

def erase (i : K) := scan i (fun _ => .skip)

theorem clear (i : K) (s : S) :
    Run (erase i) s (put s i []) (3 * (get s i).length + 1) := by
  generalize h : get s i = l
  induction l generalizing s with
  | nil =>
    rw [show put s i [] = s by rw [← h,same]]
    exact .nil h
  | cons b l ih =>
    refine Run.le (.cons (m := 3*l.length+1) h .skip ?_) ?_
    · simpa using! ih (put s i l) (by simp)
    · simp; omega

def forkU (i j : K) (b : Bool) := scan i fun _ => C.push tmp true ++ C.push j b

theorem fork_run {i j : K} (e : i ≠ j) (a : i ≠ tmp) (d : tmp ≠ j)
    (s : S) (b : Bool) (n : ℕ) (h : get s i = U n) :
    Run (forkU i j b) s (put (put (put s i []) tmp (U n ++ get s tmp))
      j (List.replicate n b ++ get s j)) (4*n+1) := by
  induction n generalizing s with
  | zero =>
    change get s i = [] at h
    rw [show put s i [] = s by rw [← h,same]]
    simp only [U,List.replicate_zero,List.nil_append,same]
    exact .nil h
  | succ n ih =>
    rw [us] at h
    let t := put (put (put s i (U n)) tmp (true :: get s tmp)) j (b :: get s j)
    have r := ih t (by simp [t,e.symm,a.symm])
    have sn (v : Bool) : List.replicate n v ++ [v] = List.replicate (n+1) v :=
      (List.replicate_add n 1 v).symm
    have ap (v : Bool) (l : W) : List.replicate (n+1) v ++ l =
        List.replicate n v ++ v :: l := by rw [← sn]; simp
    refine Run.le (.cons (m := 4*n+1) h (.seq .push .push) ?_) (by omega)
    simpa only [t,e,d,a,miss e,miss a,miss d,miss d.symm,hit,swap e.symm,swap a.symm,
      swap d.symm,overwrite,U,ap] using! r

def copyU (i j : K) (b : Bool) := forkU i j b ++ move tmp i

theorem cp {i j : K} (e : i ≠ j) (a : i ≠ tmp) (d : tmp ≠ j)
    (s : S) (b : Bool) (n : ℕ) (h : get s i = U n) (z : get s tmp = []) :
    Run (copyU i j b) s (put s j (List.replicate n b ++ get s j)) (7*n+2) := by
  have r := (fork_run e a d s b n h).seq (mv a.symm _)
  rw [show 7*n+2 = 4*n+1+(3*n+1) by omega]
  have p : put s tmp [] = s := by rw [← z,same]
  have q : put s i (U n) = s := by rw [← h,same]
  simpa only [miss e.symm,miss a.symm,miss d.symm,hit,swap e.symm,swap a.symm,
    swap d.symm,overwrite,z,List.append_nil,ul,ur,p,q] using! r

-- Conversions between binary and unary

-- Read the most significant bit first, doubling the accumulator at each bit.
def twice (b : Bool) := copyU post aux true ++ move aux post ++
  (if b then C.push post true else C.skip)

theorem twice_run (s : S) (n : ℕ) (b : Bool) :
    Run (twice b) {s with post := U n, aux := [], tmp := []}
      {s with post := U (n+n+b.toNat), aux := [], tmp := []} (10*n+4) := by
  have a := cp (i := post) (j := aux) (by decide) (by decide) (by decide)
    {s with post := U n, aux := [], tmp := []} true n rfl rfl
  change Run _ _ {s with post := U n, aux := U n ++ [], tmp := []} _ at a
  rw [List.append_nil] at a
  have g := mv (i := aux) (j := post) (by decide) {s with post := U n, aux := U n, tmp := []}
  change Run _ _ {s with post := (U n).reverse ++ U n, aux := [], tmp := []}
    (3*(U n).length+1) at g
  rw [ur,ua,ul] at g
  rw [show 10*n+4 = 7*n+2+(3*n+1)+1 by omega]
  unfold twice
  refine Run.seq (a.seq g) ?_
  cases b
  · exact .skip
  · rw [show Bool.toNat true = 1 from rfl,us]
    exact .push

def decode := scan bits twice

def decSt (s : S) (w : W) (n : ℕ) :=
  {s with bits := w, post := U n, aux := [], tmp := []}

theorem dec_bit (s t : S) (w : W) (n m : ℕ) (b : Bool)
    (h : Run decode (decSt s w (n+n+b.toNat)) t m) :
    Run decode (decSt s (b::w) n) t (10*n+6+m) := by
  rw [show 10*n+6 = 1+(1+(10*n+4)) by omega]
  exact .cons (b := b) (w := w) rfl (twice_run {s with bits := w} n b) h

theorem dec_pos (s t : S) (p : PosNum) (w : W) (m : ℕ)
    (h : Run decode (decSt s w p) t m) :
    Run decode (decSt s ((encodePosNum p).reverse ++ w) 0) t (16*(p : ℕ)+m) := by
  induction p generalizing w m with
  | one => change Run _ _ _ (16*1+m); exact (dec_bit s t w 0 m true h).le (by omega)
  | bit0 p ih =>
    simp only [encodePosNum,List.reverse_cons,List.append_assoc,List.singleton_append,
      PosNum.cast_bit0] at h ⊢
    have a := PosNum.to_nat_pos p
    exact (ih _ _ (dec_bit s t w p m false h)).le (by omega)
  | bit1 p ih =>
    simp only [encodePosNum,List.reverse_cons,List.append_assoc,List.singleton_append,
      PosNum.cast_bit1] at h ⊢
    exact (ih _ _ (dec_bit s t w p m true h)).le (by omega)

theorem dec_run (s : S) (n : ℕ) :
    Run decode (decSt s (encodeNat n).reverse 0) (decSt s [] n) (16*n+1) := by
  unfold encodeNat
  generalize h : (n : Num) = p
  have e := Num.to_of_nat n
  rw [h] at e
  rw [← e]
  cases p with
  | zero => exact .nil rfl
  | pos p =>
    have g := dec_pos s (decSt s [] p) p [] 1 (.nil rfl)
    rw [List.append_nil] at g
    exact g

-- Pop pairs. A final unmatched token sets the low bit.
def half := scan num fun _ => .read num fun o =>
  if o.isSome then .push tmp true else .push aux true

def halfSt (s : S) (n k : ℕ) (w : W) :=
  {s with num := U n, tmp := U k, aux := w}

theorem half_run (s : S) (n k : ℕ) (b : Bool) :
    Run half (halfSt s (n+n+b.toNat) k []) (halfSt s 0 (n+k) (U b.toNat))
      (4*n+5) := by
  induction n generalizing k with
  | zero =>
    rw [zero_add k]
    cases b
    · refine Run.le (n := 1) ?_ (by decide)
      exact .nil rfl
    · refine Run.cons (b := true) (w := []) (n := 2) (m := 1) rfl (Run.read (n := 1) .push) ?_
      exact .nil rfl
  | succ n ih =>
    rw [show n+1+(n+1)+b.toNat = n+n+b.toNat+1+1 by omega,
        show n+1+k = n+(k+1) by omega]
    have a : get (halfSt s (n+n+b.toNat+1+1) k []) num = true :: true :: U (n+n+b.toNat) := by
      change U _ = _
      rw [us,us]
    rw [show 4*(n+1)+5 = 1+(1+(1+1))+(4*n+5) by omega]
    refine Run.cons (t := halfSt s (n+n+b.toNat) (k+1) []) a ?_ (ih (k+1))
    · apply Run.read
      change Run (C.push tmp true) (halfSt s (n+n+b.toNat) k []) (halfSt s (n+n+b.toNat) (k+1) []) 1
      unfold halfSt
      rw [us]
      exact .push


def encode := C.loop num Option.isSome
  (half ++ move tmp num ++ C.read aux (fun o => .push bits o.isSome))

def encSt (s : S) (w : W) (n : ℕ) :=
  {s with bits := w, num := U n, tmp := [], aux := []}

theorem enc_bit (s t : S) (w : W) (n m : ℕ) (b : Bool) (e : 0 < n+n+b.toNat)
    (h : Run encode (encSt s (b::w) n) t m) :
    Run encode (encSt s w (n+n+b.toNat)) t (7*n+9+m) := by
  have g := half_run {s with bits := w} n 0 b
  have r := mv (i := tmp) (j := num) (by decide) (halfSt {s with bits := w} 0 n (U b.toNat))
  change Run _ _ {s with bits := w, num := (U n).reverse ++ [], tmp := [], aux := U b.toNat}
    (3*(U n).length+1) at r
  rw [ur,List.append_nil,ul] at r
  rw [show 7*n+9 = 1+(4*n+5+(3*n+1)+(1+1)) by omega]
  refine Run.more ?_ (Run.seq (g.seq r) (Run.read ?_)) h
  · change (U (n+n+b.toNat)).head?.isSome = true
    generalize n+n+b.toNat = l at *
    cases l with
    | zero => omega
    | succ l => rw [us]; rfl
  · cases b <;> exact .push

theorem enc_pos (s : S) (p : PosNum) (w : W) :
    Run encode (encSt s w p) (encSt s ((encodePosNum p).reverse ++ w) 0)
      (16*(p : ℕ)+1) := by
  induction p generalizing w with
  | one =>
    change Run _ _ _ (16*1+1)
    refine Run.le (enc_bit s _ w 0 1 true (by decide) ?_) (by omega)
    exact .stop rfl
  | bit0 p ih =>
    simp only [encodePosNum,List.reverse_cons,List.append_assoc,List.singleton_append,
      PosNum.cast_bit0]
    have a := PosNum.to_nat_pos p
    exact (enc_bit s _ w p _ false (by omega) (ih _)).le (by omega)
  | bit1 p ih =>
    simp only [encodePosNum,List.reverse_cons,List.append_assoc,List.singleton_append,
      PosNum.cast_bit1]
    exact (enc_bit s _ w p _ true (by simp) (ih _)).le (by omega)

theorem enc_run (s : S) (n : ℕ) :
    Run encode (encSt s [] n) (encSt s (encodeNat n).reverse 0) (16*n+1) := by
  unfold encodeNat
  generalize h : (n : Num) = p
  have e := Num.to_of_nat n
  rw [h] at e
  rw [← e]
  cases p with
  | zero => exact .stop rfl
  | pos p =>
    have g := enc_pos s p []
    rw [List.append_nil] at g
    exact g

theorem enc_len (n : ℕ) : (encodeNat n).length ≤ n := by
  unfold encodeNat
  generalize h : (n : Num) = p
  have e := Num.to_of_nat n
  rw [h] at e
  rw [← e]
  cases p with
  | zero => exact le_rfl
  | pos p =>
    change (encodePosNum p).length ≤ (p : ℕ)
    clear h e
    induction p with
    | one => exact le_rfl
    | bit0 p ih =>
      have a := PosNum.to_nat_pos p
      rw [encodePosNum,List.length_cons,PosNum.cast_bit0]
      omega
    | bit1 p ih =>
      rw [encodePosNum,List.length_cons,PosNum.cast_bit1]
      omega

-- The exponent is fixed when the program is built. Each multiplication adds a finite block.

theorem addU {i j : K} (e : i ≠ j) (a : i ≠ tmp) (d : tmp ≠ j)
    (s : S) (n k : ℕ) (h : get s i = U n) (z : get s tmp = []) (g : get s j = U k) :
    Run (copyU i j true) s (put s j (U (n+k))) (7*n+2) := by
  have r := cp e a d s true n h z
  rw [g] at r
  rw [← ua]
  exact r

theorem transfer {i j : K} (e : i ≠ j) (s : S) (n k : ℕ)
    (h : get s i = U n) (g : get s j = U k) :
    Run (move i j) s (put (put s i []) j (U (n+k))) (3*n+1) := by
  have r := mv e s
  rw [h,g,ul,ur,ua] at r
  exact r

def mulStep := scan rep fun _ => copyU post aux true ++ C.push aux true

def ar (s : S) (n r a : ℕ) :=
  {s with tmp := [], post := U n, rep := U r, aux := U a}

theorem mul_run (s : S) (n r a : ℕ) :
    Run mulStep (ar s n r a) (ar s n 0 (r*(n+1)+a)) (r*(7*n+5)+1) := by
  induction r generalizing a with
  | zero =>
    rw [zero_mul,zero_add,zero_mul]
    exact .nil rfl
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,show r*(n+1)+(n+1)+a = r*(n+1)+(n+a+1) by omega,
      show r*(7*n+5)+(7*n+5)+1 = 1+(1+(7*n+2+1))+(r*(7*n+5)+1) by omega]
    have g := addU (i := post) (j := aux) (by decide) (by decide) (by decide)
      (ar s n r a) n a rfl rfl rfl
    refine Run.cons (b := true) (w := U r) rfl (Run.seq g ?_) (ih _)
    exact .push

def power : ℕ → C
  | 0 => .push rep true
  | d+1 => power d ++ mulStep ++ move aux rep

def powTime {R : Type} [Semiring R] (n : R) : ℕ → R
  | 0 => 1
  | d+1 => powTime n d + ((n+1)^d*(7*n+5)+1) + (3*(n+1)^(d+1)+1)

theorem pow_run (s : S) (n d : ℕ) :
    Run (power d) (ar s n 0 0) (ar s n ((n+1)^d) 0) (powTime n d) := by
  induction d with
  | zero => rw [pow_zero]; exact .push
  | succ d ih =>
    have g := mul_run s n ((n+1)^d) 0
    rw [← pow_succ,add_zero] at g
    exact (ih.seq g).seq (transfer (i := aux) (j := rep) (by decide) _ ((n+1)^(d+1)) 0 rfl rfl)

def factor {R : Type} [Semiring R] (n : R) (d : ℕ) := 2*(n+1)^d+5
def width {R : Type} [Semiring R] (n r : R) := n*r+n*n*2

def calcR (d : ℕ) := power d ++ copyU rep aux true ++ move aux rep ++
  C.push rep true ++ C.push rep true ++ C.push rep true ++ C.push rep true ++ C.push rep true

theorem factor_run (s : S) (n d : ℕ) :
    Run (calcR d) (ar s n 0 0) (ar s n (factor n d) 0)
      (powTime n d + 10*(n+1)^d+8) := by
  let l := (n+1)^d
  have a := (pow_run s n d).seq
    (addU (i := rep) (j := aux) (by decide) (by decide) (by decide) _ l 0 rfl rfl rfl)
  have g := a.seq (transfer (i := aux) (j := rep) (by decide) _ l l rfl rfl)
  rw [factor,two_mul,show powTime n d+10*(n+1)^d+8 =
    powTime n d+(7*l+2)+(3*l+1)+1+1+1+1+1 by unfold l; omega]
  have step (k : ℕ) : Run (.push rep true) (ar s n k 0) (ar s n (k+1) 0) 1 := .push
  exact ((((g.seq (step (l+l))).seq (step _)).seq (step _)).seq (step _)).seq (step _)

def count := scan col fun _ => copyU rep num true ++ copyU post num true ++ copyU post num true

def cnt (s : S) (n r k m : ℕ) :=
  {s with tmp := [], post := U n, rep := U r, col := U k, num := U m}

theorem count_run (s : S) (n r k m : ℕ) :
    Run count (cnt s n r k m) (cnt s n r 0 (k*r+k*n*2+m)) (k*(7*r+14*n+8)+1) := by
  induction k generalizing m with
  | zero =>
    simp only [zero_mul,zero_add]
    exact .nil rfl
  | succ k ih =>
    have a := addU (i := rep) (j := num) (by decide) (by decide) (by decide)
      (cnt s n r k m) r m rfl rfl rfl
    have g := a.seq (addU (i := post) (j := num) (by decide) (by decide) (by decide)
      _ n (r+m) rfl rfl rfl)
    have z := g.seq (addU (i := post) (j := num) (by decide) (by decide) (by decide)
      _ n (n+(r+m)) rfl rfl rfl)
    rw [show (k+1)*r+(k+1)*n*2+m = k*r+k*n*2+(n+(n+(r+m))) by ring,
        Nat.succ_mul,show k*(7*r+14*n+8)+(7*r+14*n+8)+1 =
          1+(1+(7*r+2+(7*n+2)+(7*n+2)))+(k*(7*r+14*n+8)+1) by omega]
    exact .cons (b := true) (w := U k) rfl z (ih _)

def calcM := copyU post col true ++ count

theorem width_run (s : S) (n r : ℕ) :
    Run calcM (cnt s n r 0 0) (cnt s n r 0 (width n r)) (7*n+2+(n*(7*r+14*n+8)+1)) :=
  .seq (addU (i := post) (j := col) (by decide) (by decide) (by decide)
    _ n 0 rfl rfl rfl) (count_run s n r n 0)

-- Row order under the three finite equivalences

def marker (a b : ℕ) := List.replicate a false ++ true :: List.replicate b false

variable {n : ℕ}

def flag (i j : Fin n) := decide (i = j)

theorem marked {n : ℕ} (i : Fin n) :
    (List.finRange n).map (flag i) = marker i.val (n-1-i.val) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map]
    cases i using Fin.cases with
    | zero => simp [Function.comp_def,flag,marker,Ne.symm (Fin.succ_ne_zero _),List.map_const']
    | succ i =>
      have e : flag i.succ ∘ Fin.succ = flag i := by funext j; simp [flag]
      rw [e,ih]
      simp [flag,marker,List.replicate_succ,Nat.sub_sub, Nat.add_comm 1]

theorem prodRange {m n : ℕ} {α : Type} (f : Fin (m*n) → α) :
    (List.finRange (m*n)).map f = (List.finRange m).flatMap fun i =>
      (List.finRange n).map fun j => f (finProdFinEquiv (i,j)) := by
  rw [← List.ofFn_eq_map,List.ofFn_mul]
  simp only [List.ofFn_eq_map,← List.flatMap_def]
  congr 1
  funext i
  congr 1
  funext j
  apply congrArg f
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem sumRange {m n : ℕ} {α : Type} (f : Fin (m+n) → α) :
    (List.finRange (m+n)).map f = (List.finRange m).map (fun i =>
      f (finSumFinEquiv (.inl i))) ++ (List.finRange n).map (fun i =>
      f (finSumFinEquiv (.inr i))) := by
  rw [← List.ofFn_eq_map,List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
  rfl

def two (x y a : Bool) : W := [xor x (a && y), !a && y]

variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

def flat (A : Mat n) := (List.finRange n).flatMap fun i => (List.finRange n).map (A i)

def front (r : ℕ) (i : Fin n) :=
  (List.finRange n).flatMap fun j => List.replicate r (flag i j)

def back (A : Mat n) (i : Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v => two (flag i u) (flag i v) (A u v)

def rect (A : Mat n) (r : ℕ) :=
  (List.finRange n).flatMap fun i => front r i ++ back A i

def build (n r : ℕ) (A : Mat n) :=
  let ix : Fin (n*r+n*n*2) ≃ ((Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finTwoEquiv)))
  fun (i : Fin n) (j : Fin (n*r+n*n*2)) =>
    Sum.elim (fun p => decide (i = p.1))
      (fun p =>
        if p.2 then !(A p.1.1 p.1.2) && decide (i = p.1.2)
        else xor (decide (i = p.1.1)) (A p.1.1 p.1.2 && decide (i = p.1.2)))
      (ix j)

theorem split (A : Mat n) (r : ℕ) (i : Fin n) :
    (List.finRange (n*r+n*n*2)).map (build n r A i) = front r i ++ back A i := by
  rw [sumRange,prodRange,prodRange]
  congr 1
  · unfold front
    congr 1
    funext j
    simp [build,flag]
    simpa only [List.length_finRange] using!
      (List.map_const' (l := List.finRange r) (b := flag i j))
  · conv_lhs =>
      rw [List.flatMap_def,prodRange,List.flatMap_def,List.flatten_flatten]
    simp only [back,List.flatMap_def, List.map_map, Function.comp_def, build,
      Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,
      Equiv.prodCongr_apply,Prod.map,Sum.elim_inr]
    rfl

theorem flat_len (A : Mat n) : (flat A).length = n*n := by
  simp [flat,List.length_flatMap,List.map_const']

theorem rect_len (A : Mat n) (r : ℕ) : (rect A r).length = n*width n r := by
  unfold rect
  simp_rw [← split]
  simp [List.length_flatMap,List.map_const',width]

-- Stream each row into the reversed buffer and restore the matrix from its backup.

def tag (i : Fin n) := (List.finRange n).map (flag i)

-- Generate one indicator of the current row for each pass over a dimension.
def gen (j : K) := copyU post j false ++ C.push j true ++ copyU pre j false

theorem gen_run (i : Fin n) {j : K} (a : pre ≠ j) (b : post ≠ j) (d : tmp ≠ j)
    (s : S) (h : s.pre = U i.val) (g : s.post = U (n-1-i.val)) (z : s.tmp = [])
    (y : get s j = []) : Run (gen j) s (put s j (tag i)) (7*n+5) := by
  have r := cp b (by decide) d s false _ g z
  rw [y,List.append_nil] at r
  let v := List.replicate (n-1-i.val) false
  have p : Run (.push j true) (put s j v) (put s j (true::v)) 1 := by
    have l := Run.push (k := j) (b := true) (s := put s j v)
    rwa [hit,overwrite] at l
  have q := cp a (by decide) d (put s j (true::v)) false i.val
    (by rw [miss a.symm]; exact h) (by rw [miss d.symm]; exact z)
  rw [hit,overwrite] at q
  rw [tag,marked]
  exact ((r.seq p).seq q).le (by omega)

def privatePart := scan row (copyU rep buf)

def fr (s : S) (r : ℕ) (w o : W) := {s with tmp := [], rep := U r, row := w, buf := o}

theorem front_run (s : S) (r : ℕ) (i : Fin n) (l : List (Fin n)) (o : W) :
    Run privatePart (fr s r (l.map (flag i)) o)
      (fr s r [] ((l.flatMap fun j => List.replicate r (flag i j)).reverse ++ o))
      (l.length*(7*r+4)+1) := by
  induction l generalizing o with
  | nil => simp only [List.length_nil,zero_mul]; exact .nil rfl
  | cons j l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.reverse_replicate,List.length_cons]
    rw [Nat.succ_mul]
    have g := cp (i := rep) (j := buf) (by decide) (by decide) (by decide)
      (fr s r (l.map (flag i)) o) (flag i j) r rfl rfl
    rw [show l.length*(7*r+4)+(7*r+4)+1 =
      1+(1+(7*r+2))+(l.length*(7*r+4)+1) by omega]
    exact .cons (b := flag i j) (w := l.map (flag i)) rfl g (ih _)

def cells (x : Bool) := scan col fun y =>
  .read dat fun o =>
    let a := o.getD false
    C.push bak a ++ C.push buf (xor x (a && y)) ++ C.push buf (!a && y)

def ce (s : S) (w f b o : W) := {s with col := w, dat := f, bak := b, buf := o}

theorem cell_run (s : S) (i : Fin n) (x : Bool) (a : Fin n → Bool)
    (l : List (Fin n)) (f b o : W) :
    Run (cells x) (ce s (l.map (flag i)) (l.map a ++ f) b o)
      (ce s [] f ((l.map a).reverse ++ b)
        ((l.flatMap fun v => two x (flag i v) (a v)).reverse ++ o)) (6*l.length+1) := by
  induction l generalizing b o with
  | nil => exact .nil rfl
  | cons v l ih =>
    simp only [List.map_cons,List.cons_append,List.flatMap_cons,List.reverse_append,
      List.reverse_cons,List.append_assoc,List.length_cons]
    rw [show 6*(l.length+1)+1 = 1+(1+(1+(1+1+1)))+(6*l.length+1) by omega]
    refine Run.cons (b := flag i v) (w := l.map (flag i)) rfl ?_
      (ih (a v :: b) ((two x (flag i v) (a v)).reverse ++ o))
    refine Run.read ?_
    exact .seq (.seq .push .push) .push

def pairs := scan row fun x => gen col ++ cells x

def rs (s : S) (i : Fin n) (w f b o : W) :=
  {s with pre := U i.val, post := U (n-1-i.val), tmp := [], col := [],
          row := w, dat := f, bak := b, buf := o}

theorem pairs_run (s : S) (i : Fin n) (A : Mat n)
    (l : List (Fin n)) (b o : W) :
    Run pairs (rs s i (l.map (flag i)) (l.flatMap fun u => (List.finRange n).map (A u)) b o)
      (rs s i [] [] ((l.flatMap fun u => (List.finRange n).map (A u)).reverse ++ b)
        ((l.flatMap fun u => (List.finRange n).flatMap fun v =>
          two (flag i u) (flag i v) (A u v)).reverse ++ o)) (l.length*(13*n+8)+1) := by
  induction l generalizing b o with
  | nil => simp only [List.length_nil,zero_mul]; exact .nil rfl
  | cons u l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.length_cons]
    rw [Nat.succ_mul]
    let f := l.flatMap fun v => (List.finRange n).map (A v)
    let w := l.map (flag i)
    let t := rs s i w ((List.finRange n).map (A u) ++ f) b o
    have g := gen_run i (j := col) (by decide) (by decide) (by decide) t rfl rfl rfl rfl
    have q := cell_run t i (flag i u) (A u) (List.finRange n) f b o
    rw [List.length_finRange] at q
    rw [show l.length*(13*n+8)+(13*n+8)+1 =
      1+(1+(7*n+5+(6*n+1)))+(l.length*(13*n+8)+1) by omega]
    exact .cons (b := flag i u) (w := w) rfl (g.seq q)
      (ih (((List.finRange n).map (A u)).reverse ++ b)
        (((List.finRange n).flatMap fun v => two (flag i u) (flag i v) (A u v)).reverse ++ o))

def emitRow := gen row ++ privatePart ++ gen row ++ pairs ++ move bak dat

def rowTime {R : Type} [Semiring R] (n r : R) :=
  7*n+5+(n*(7*r+4)+1)+(7*n+5)+(n*(13*n+8)+1)+(3*(n*n)+1)

def active (srcs : W) (A : Mat n) (r a b : ℕ) (o : W) : S :=
  {src := srcs, dat := flat A, buf := o, pre := U a, post := U b, rep := U r}

theorem row_run (x : W) (A : Mat n) (r : ℕ) (i : Fin n) (o : W) :
    Run emitRow (active x A r i (n-1-i.val) o)
      (active x A r i (n-1-i.val) ((front r i ++ back A i).reverse ++ o)) (rowTime n r) := by
  let s := active x A r i (n-1-i.val) o
  let v := (front r i).reverse ++ o
  let t := active x A r i (n-1-i.val) v
  have a := gen_run i (j := row) (by decide) (by decide) (by decide) s rfl rfl rfl rfl
  have b := front_run s r i (List.finRange n) o
  rw [List.length_finRange] at b
  have c := gen_run i (j := row) (by decide) (by decide) (by decide) t rfl rfl rfl rfl
  have d := pairs_run t i A (List.finRange n) [] v
  rw [List.length_finRange,List.append_nil] at d
  let y := (back A i).reverse ++ v
  have e := mv (i := bak) (j := dat) (by decide) (rs t i [] [] (flat A).reverse y)
  change Run _ _ {t with bak := [], dat := (flat A).reverse.reverse ++ [], buf := y}
    (3*(flat A).reverse.length+1) at e
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,flat_len] at e
  rw [List.reverse_append,List.append_assoc]
  exact (((a.seq b).seq c).seq d).seq e

def rows := scan post fun _ => emitRow ++ C.push pre true

theorem rows_aux (x : W) (A : Mat n) (r : ℕ) (l : List (Fin n)) (o : W) (a : ℕ)
    (ha : a + l.length = n) (hl : ∀ j : Fin l.length, (l.get j).val = a + j.val) :
    Run rows (active x A r a l.length o)
      (active x A r n 0 ((l.flatMap fun i => front r i ++ back A i).reverse ++ o))
      (l.length*(rowTime n r+3)+1) := by
  induction l generalizing o a with
  | nil =>
    simp only [List.length_nil,add_zero] at ha
    subst a
    rw [List.length_nil,zero_mul]
    exact .nil rfl
  | cons i l ih =>
    rw [List.length_cons] at ha
    have hi : i.val = a := hl ⟨0,by simp⟩
    have h := row_run x A r i o
    rw [hi,show n-1-a = l.length by omega] at h
    have tail := ih ((front r i ++ back A i).reverse ++ o) (a+1) (by omega) (by
      intro j
      have g := hl ⟨j.val+1,by simp⟩
      change (l.get j).val = a+(j.val+1) at g
      omega)
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,
      Nat.succ_mul,show l.length*(rowTime n r+3)+(rowTime n r+3)+1 =
        1+(1+(rowTime n r+1))+(l.length*(rowTime n r+3)+1) by omega]
    exact .cons (b := true) (w := U l.length) rfl (.seq h .push) tail

theorem rows_run (x : W) (A : Mat n) (r : ℕ) (o : W) :
    Run rows (active x A r 0 n o) (active x A r n 0 ((rect A r).reverse ++ o))
      (n*(rowTime n r+3)+1) := by
  have h := rows_aux x A r (List.finRange n) o 0 (by simp) (by intro j; simp)
  rw [List.length_finRange] at h
  exact h

-- The two levels of delimiters

theorem delim_len (w : W) : (delimit w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [delimit,List.length_cons,ih]; omega

def unpack := C.loop src (fun o => o.getD false)
    (.read src fun _ => .read src fun o => .push bits (o.getD false)) ++
  C.read src (fun _ => .skip)

theorem unpack_run (w x b : W) :
    Run unpack {src := delimit w ++ x, bits := b}
      {src := x, bits := w.reverse ++ b} (4*w.length+1+2) := by
  unfold unpack
  refine Run.seq (t := {src := false::x, bits := w.reverse ++ b}) ?_ (Run.read (n := 1) .skip)
  induction w generalizing b with
  | nil => exact .stop rfl
  | cons a w ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,show 4*(w.length+1)+1 =
      1+(1+(1+1))+(4*w.length+1) by omega]
    exact .more rfl (.read (.read .push)) (ih (a::b))

def frameRev : W → W → W
  | [], o => o
  | a::w, o => frameRev w (a::true::o)

theorem frame_eq (w o : W) : (delimit w).reverse ++ o = false :: frameRev w o := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    simp only [delimit,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact ih _

def parse := C.loop dat (fun o => o.getD false)
    (.read dat fun _ => .read dat fun o =>
      C.push bits (o.getD false) ++ C.push buf true ++ C.push buf (o.getD false)) ++
  C.read dat (fun _ => .push buf false)

theorem parse_run (x w f b o : W) :
    Run parse {src := x, dat := delimit w ++ f, bits := b, buf := o}
      {src := x, dat := f, bits := w.reverse ++ b, buf := (delimit w).reverse ++ o}
      (6*w.length+3) := by
  rw [frame_eq]
  unfold parse
  refine Run.seq (n := 6*w.length+1) (m := 1+1)
    (t := {src := x, dat := false::f, bits := w.reverse ++ b, buf := frameRev w o}) ?_
    (.read .push)
  induction w generalizing b o with
  | nil => exact .stop rfl
  | cons a w ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 6*(w.length+1)+1 = 1+(1+(1+(1+1+1)))+(6*w.length+1) by omega]
    exact .more rfl (.read (.read (.seq (.seq .push .push) .push))) (ih (a::b) (a::true::o))

def emit := scan work (fun b => C.push buf true ++ C.push buf b) ++ C.push buf false

theorem emit_run (s : S) (w o : W) :
    Run emit {s with work := w, buf := o}
      {s with work := [], buf := (delimit w).reverse ++ o} (4*w.length+2) := by
  rw [frame_eq]
  unfold emit
  refine Run.seq (n := 4*w.length+1) (m := 1)
    (t := {s with work := [], buf := frameRev w o}) ?_ .push
  induction w generalizing o with
  | nil => exact .nil rfl
  | cons a w ih =>
    rw [List.length_cons,show 4*(w.length+1)+1 = 1+(1+(1+1))+(4*w.length+1) by omega]
    exact .cons (b := a) (w := w) rfl (.seq .push .push) (ih (a::true::o))

-- Expansion of one square with an arbitrary preceding output buffer

def square (A : Mat n) := delimit (encodeNat n) ++ flat A
def headers (n r : ℕ) := delimit (encodeNat n) ++ delimit (encodeNat (width n r))
def pack (d : ℕ) (A : Mat n) := headers n (factor n d) ++ rect A (factor n d)

theorem unrev {i j : K} (e : i ≠ j) (s : S) (w : W)
    (h : get s i = w.reverse) (z : get s j = []) :
    Run (move i j) s (put (put s i []) j w) (3*w.length+1) := by
  have r := mv e s
  rwa [h,z,List.reverse_reverse,List.append_nil,List.length_reverse] at r

def dims (d : ℕ) := parse ++ decode ++ calcR d ++ calcM

def dimsTime {R : Type} [Semiring R] (n r : R) (d : ℕ) :=
  6*n+3+(16*n+1)+(powTime n d+10*(n+1)^d+8)+(7*n+2+(n*(7*r+14*n+8)+1))

def ready (x : W) (A : Mat n) (r : ℕ) (o : W) : S :=
  {src := x, dat := flat A, buf := (delimit (encodeNat n)).reverse ++ o,
    post := U n, rep := U r, num := U (width n r)}

theorem dims_run (d : ℕ) (x : W) (A : Mat n) (o : W) :
    Run (dims d) {src := x, dat := square A, buf := o} (ready x A (factor n d) o)
      (dimsTime n (factor n d) d) := by
  let s : S := {src := x, dat := flat A, buf := (delimit (encodeNat n)).reverse ++ o}
  have a := parse_run x (encodeNat n) (flat A) [] o
  rw [List.append_nil] at a
  have p := a.le (m := 6*n+3) (by have := enc_len n; omega)
  exact ((p.seq (dec_run s n)).seq (factor_run s n d)).seq (width_run s n (factor n d))

def header := encode ++ move bits work ++ emit

theorem header_run (x : W) (A : Mat n) (r : ℕ) (o : W) :
    Run header (ready x A r o) (active x A r 0 n ((headers n r).reverse ++ o))
      (23*width n r+4) := by
  let m := width n r
  let v := (delimit (encodeNat n)).reverse ++ o
  let s := active x A r 0 n v
  have a := enc_run s m
  have b := unrev (i := bits) (j := work) (by decide) (encSt s (encodeNat m).reverse 0)
    (encodeNat m) rfl rfl
  have c := emit_run s (encodeNat m) v
  rw [headers,List.reverse_append,List.append_assoc]
  exact ((a.seq b).seq c).le (by have := enc_len m; change _ ≤ 23*m+4; omega)

def tidy := erase pre ++ erase rep ++ erase dat

theorem tidy_run (x : W) (A : Mat n) (r : ℕ) (o : W) :
    Run tidy (active x A r n 0 o) {src := x, buf := o}
      (3*n+1+(3*r+1)+(3*(n*n)+1)) := by
  have a := clear pre (active x A r n 0 o)
  have b := clear rep (active x A r 0 0 o)
  have c := clear dat (active x A 0 0 0 o)
  change Run _ _ _ (3*(U n).length+1) at a
  change Run _ _ _ (3*(U r).length+1) at b
  change Run _ _ _ (3*(flat A).length+1) at c
  rw [ul] at a b
  rw [flat_len] at c
  exact (a.seq b).seq c

def expand (d : ℕ) := dims d ++ header ++ rows ++ tidy

def cost {R : Type} [Semiring R] (n : R) (d : ℕ) :=
  let r := factor n d
  dimsTime n r d + (23*width n r+4) + (n*(rowTime n r+3)+1) +
    (3*n+1+(3*r+1)+(3*(n*n)+1))

theorem expand_run (d : ℕ) (x : W) (A : Mat n) (o : W) :
    Run (expand d) {src := x, dat := square A, buf := o}
      {src := x, buf := (pack d A).reverse ++ o} (cost n d) := by
  rw [pack,List.reverse_append,List.append_assoc]
  let r := factor n d
  exact (((dims_run d x A o).seq (header_run x A r o)).seq
    (rows_run x A r ((headers n r).reverse ++ o))).seq (tidy_run x A r _)

-- Composition and the polynomial time bound

variable {k : ℕ}

def first (d : ℕ) := unpack ++ move bits dat ++ expand d

theorem first_run (d : ℕ) (A : Mat n) (x : W) :
    Run (first d) {src := delimit (square A) ++ x} {src := x, buf := (pack d A).reverse}
      (4*(square A).length+1+2+(3*(square A).length+1)+cost n d) := by
  have h := unpack_run (square A) x []
  rw [List.append_nil] at h
  have g := unrev (i := bits) (j := dat) (by decide)
    {src := x, bits := (square A).reverse} (square A) rfl rfl
  have a := expand_run d x A []
  rw [List.append_nil] at a
  exact (h.seq g).seq a

def between := move buf work ++ move src tmp ++ move tmp dat ++ emit

theorem between_run (x y : W) :
    Run between {src := x, buf := y.reverse} {dat := x, buf := (delimit y).reverse}
      (3*y.length+1+(3*x.length+1)+(3*x.length+1)+(4*y.length+2)) := by
  have a := unrev (i := buf) (j := work) (by decide) {src := x, buf := y.reverse} y rfl rfl
  have b := mv (i := src) (j := tmp) (by decide) {src := x, work := y}
  change Run _ _ {work := y, tmp := x.reverse ++ []} (3*x.length+1) at b
  rw [List.append_nil] at b
  have c := unrev (i := tmp) (j := dat) (by decide) {work := y, tmp := x.reverse} x rfl rfl
  have g := emit_run {dat := x} y []
  rw [List.append_nil] at g
  exact ((a.seq b).seq c).seq g

def program (d : ℕ) := first d ++ between ++ expand d ++ move buf dst

def input (A : Mat n) (B : Mat k) := delimit (square A) ++ square B
def output (d : ℕ) (A : Mat n) (B : Mat k) := delimit (pack d A) ++ pack d B

def sizeBound {R : Type} [Semiring R] (n : R) (d : ℕ) :=
  let m := width n (factor n d)
  2*n+1+(2*m+1)+n*m

-- The linear terms cover copying and framing both inputs and both expanded outputs.
def budget {R : Type} [Semiring R] (n : R) (d : ℕ) :=
  20*n+20*sizeBound n d+20+2*cost n d

theorem square_le (A : Mat n) : n ≤ (square A).length := by
  rw [square,List.length_append,flat_len]
  nlinarith

theorem pack_le (A : Mat n) (d : ℕ) : (pack d A).length ≤ sizeBound n d := by
  rw [pack,headers,List.length_append,List.length_append,delim_len,delim_len,rect_len]
  dsimp only [sizeBound]
  have := enc_len n
  have := enc_len (width n (factor n d))
  omega

theorem size_mono (h : n ≤ k) (d : ℕ) : sizeBound n d ≤ sizeBound k d := by
  simp only [sizeBound,width,factor]
  gcongr

theorem pow_mono (h : n ≤ k) (d : ℕ) : powTime n d ≤ powTime k d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [powTime,powTime]
    gcongr

theorem cost_mono (h : n ≤ k) (d : ℕ) : cost n d ≤ cost k d := by
  have a := pow_mono h d
  simp only [cost,dimsTime,rowTime,width,factor]
  gcongr

theorem total (d : ℕ) (A : Mat n) (B : Mat k) :
    Run (program d) {src := input A B} {dst := output d A B}
      (budget (input A B).length d) := by
  have a := first_run d A (square B)
  have b := between_run (square B) (pack d A)
  have c := expand_run d [] B (delimit (pack d A)).reverse
  rw [← List.reverse_append] at c
  have g := unrev (i := buf) (j := dst) (by decide) {buf := (output d A B).reverse}
    (output d A B) rfl rfl
  refine (((a.seq b).seq c).seq g).le ?_
  have e : (input A B).length = 2*(square A).length+1+(square B).length := by
    rw [input,List.length_append,delim_len]
  have u := square_le A
  have v := square_le B
  have l : n ≤ (input A B).length := by omega
  have r : k ≤ (input A B).length := by omega
  have f := (pack_le A d).trans (size_mono l d)
  have t := (pack_le B d).trans (size_mono r d)
  have y := cost_mono l d
  have z := cost_mono r d
  rw [output,List.length_append,delim_len,budget]
  omega

open Polynomial

theorem eval_powTime (x d : ℕ) : (powTime (X : Polynomial ℕ) d).eval x = powTime x d := by
  induction d with
  | zero => simp [powTime]
  | succ d ih => simp only [powTime,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one,ih]

theorem eval_budget (x d : ℕ) :
    (budget (X : Polynomial ℕ) d + 1).eval x = budget x d + 1 := by
  simp only [budget,sizeBound,cost,dimsTime,rowTime,width,factor,eval_add,eval_mul,
    eval_ofNat,eval_pow,eval_X,eval_one,eval_powTime]

theorem packed (d : ℕ) (A : Mat n) :
    pack d A = headers n (factor n d) ++
      (List.finRange n).flatMap fun i => (List.finRange (width n (factor n d))).map
        (build n (factor n d) A i) := by
  unfold width
  simp_rw [split]
  rfl

end MatrixTape

open MatrixTape

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R3.H1 := by
  intro d
  obtain ⟨T,h⟩ := machine (program d)
  refine ⟨T,budget Polynomial.X d + 1,?_⟩
  intro n k A B
  have r := h _ _ _ (total d A B)
  rw [output,packed,packed] at r
  dsimp only
  rw [eval_budget]
  exact r
