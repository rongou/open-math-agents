import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

-- Credit: @mrcoven94
-- SPDX-License-Identifier: Apache-2.0

/-!
# Fleischner's theorem

Following the cycle and trail method of A. Georgakopoulos, "A short proof of
Fleischner's theorem" (2009). We represent the contracted vertex by a predicate
on the remaining vertices. The edges used for the Euler tour carry the lists
of vertices that survive shortcutting.
-/

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

namespace Fleischner
variable {V : Type}

/-! ## Euler tours of collections of labelled edges -/

structure Arc (V : Type) where
  src : Option V
  dst : Option V
  word : List V

abbrev Net (V : Type) := Multiset (Arc V)

def Incident (E : Net V) (a : Option V) : Prop :=
  ∃ e ∈ E, e.src = a ∨ e.dst = a

def Closed (E : Net V) (P : Option V → Prop) : Prop :=
  ∀ e ∈ E, P e.src ↔ P e.dst

def body (E : Net V) : Multiset V := (E.map fun e => (e.word : Multiset V)).sum

variable {E F : Net V} {a b c : Option V}

@[simp] lemma body_add (E F : Net V) : body (E + F) = body E + body F := by
  simp [body]

@[simp] lemma body_one (e : Arc V) : body {e} = e.word := by simp [body]

lemma closed_add {P : Option V → Prop} :
    Closed (E + F) P ↔ Closed E P ∧ Closed F P := by
  simp [Closed, or_imp, forall_and]

lemma inc_add : Incident (E + F) a ↔ Incident E a ∨ Incident F a := by
  simp [Incident, or_and_right, exists_or]

inductive Route : Net V → Option V → Option V → Prop
  | nil (x) : Route 0 x x
  | step (e : Arc V) : Route {e} e.src e.dst
  | rev {E : Net V} {a b : Option V} : Route E a b → Route E b a
  | join {E F : Net V} {a b c : Option V} : Route E a b → Route F b c → Route (E + F) a c

lemma Route.split (r : Route E a b) (hi : Incident E c) :
    ∃ L R, E = L + R ∧ Route L a c ∧ Route R c b := by
  induction r with
  | nil => simp [Incident] at hi
  | step e =>
    simp [Incident] at hi
    rcases hi with h | h
    · subst c
      exact ⟨0, _, (zero_add _).symm, .nil _, .step e⟩
    · subst c
      exact ⟨_, 0, (add_zero _).symm, .step e, .nil _⟩
  | rev _ ih =>
    obtain ⟨L, R, h, l, r⟩ := ih hi
    exact ⟨R, L, h.trans (add_comm _ _), r.rev, l.rev⟩
  | join l r il ir =>
    rcases inc_add.mp hi with h | h
    · obtain ⟨L, R, eq, u, v⟩ := il h
      exact ⟨L, _, by rw [eq, add_assoc], u, v.join r⟩
    · obtain ⟨L, R, eq, u, v⟩ := ir h
      exact ⟨_, R, by rw [eq, add_assoc], l.join u, v⟩

lemma Route.rotate (r : Route E a a) (hi : Incident E b) : Route E b b := by
  obtain ⟨L, R, h, l, t⟩ := r.split hi
  rw [h, add_comm]
  exact t.join l

section Parity
variable [DecidableEq V]

def bit (x y : Option V) : ZMod 2 := if x = y then 1 else 0

def deg (E : Net V) (x : Option V) : ZMod 2 :=
  (E.map fun e => bit x e.src + bit x e.dst).sum

@[simp] lemma deg_add (E F : Net V) (x) : deg (E + F) x = deg E x + deg F x := by
  simp [deg]

@[simp] lemma deg_one (e : Arc V) (x) : deg {e} x = bit x e.src + bit x e.dst := by
  simp [deg]

lemma twice (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

lemma Route.parity (r : Route E a b) (x) : deg E x = bit x a + bit x b := by
  induction r with
  | nil => simp [deg, twice]
  | step => exact deg_one _ _
  | rev _ ih => rw [ih, add_comm]
  | join _ _ il ir =>
    rw [deg_add, il, ir, add_assoc, ← add_assoc (bit x _) (bit x _) (bit x _), twice, zero_add]

lemma absent (h : ¬Incident E a) : deg E a = 0 := by
  apply Multiset.sum_eq_zero
  intro z hz
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hz
  have h₁ : a ≠ e.src := fun heq => h ⟨e, he, .inl heq.symm⟩
  have h₂ : a ≠ e.dst := fun heq => h ⟨e, he, .inr heq.symm⟩
  simp [bit, h₁, h₂]

/-- A longest route must close, since at most one vertex can have odd degree.
Rotating it to any incident vertex shows that no unused edge touches it. -/
lemma euler (root : Incident E none)
    (conn : ∀ P, Closed E P → P none → ∀ z, Incident E z → P z)
    (even : ∀ z, z ≠ a → deg E z = 0) : Route E none none := by
  classical
  let p (n : ℕ) := ∃ (T U : Net V) (s t : Option V), E = T + U ∧ Route T s t ∧ U.card = n
  have ex : ∃ n, p n := ⟨_, 0, E, none, none, (zero_add _).symm, .nil _, rfl⟩
  obtain ⟨T, U, s, t, eq, r, hc⟩ := show p (Nat.find ex) from Nat.find_spec ex
  have stop : ∀ u v, Route T u v → ¬Incident U v := by
    rintro u v path ⟨e, he, hv⟩
    obtain ⟨W, hw⟩ := Multiset.exists_cons_of_mem he
    obtain ⟨w, h⟩ : ∃ w, Route {e} v w := by
      rcases hv with h | h
      · exact ⟨_, h ▸ Route.step e⟩
      · exact ⟨_, h ▸ (Route.step e).rev⟩
    have hm := Nat.find_min' ex (m := W.card)
      ⟨_, W, _, _, by rw [eq, hw, ← Multiset.singleton_add, add_assoc], path.join h, rfl⟩
    rw [hw, Multiset.card_cons] at hc
    omega
  have hs := stop _ _ r.rev
  have ht := stop _ _ r
  have zero : ∀ x, ¬Incident U x → x ≠ a → bit x s + bit x t = 0 := by
    intro x hx ha
    have hu := absent hx
    simpa [eq, r.parity, hu] using even x ha
  have st : s = t := by
    by_contra h
    by_cases ha : s = a
    · have := zero t ht (by rw [← ha]; exact Ne.symm h)
      simp [bit, Ne.symm h] at this
    · have := zero s hs ha
      simp [bit, h] at this
  subst t
  have dis : ∀ z, Incident T z → ¬Incident U z :=
    fun z hz => stop _ _ (r.rotate hz)
  have cl : Closed E (Incident U) := by
    intro e he
    rw [eq, Multiset.mem_add] at he
    rcases he with h | h
    · exact iff_of_false (dis _ ⟨e,h,.inl rfl⟩) (dis _ ⟨e,h,.inr rfl⟩)
    · exact iff_of_true ⟨e,h,.inl rfl⟩ ⟨e,h,.inr rfl⟩
  have hit : ∃ z, Incident T z := by
    by_contra! hn
    have h0 : T = 0 := by
      by_contra h
      obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero h
      exact hn e.src ⟨e, he, .inl rfl⟩
    rw [h0, zero_add] at eq
    obtain ⟨e, he, _⟩ := root
    rw [eq] at he
    obtain ⟨W, hw⟩ := Multiset.exists_cons_of_mem he
    have hm := Nat.find_min' ex (m := W.card)
      ⟨_, W, _, _, by rw [eq, hw, Multiset.singleton_add], .step e, rfl⟩
    rw [hw, Multiset.card_cons] at hc
    omega
  obtain ⟨z, hz⟩ := hit
  have nr : ¬Incident U none := fun h => dis z hz (conn _ cl h _ (by rw [eq, inc_add]; exact .inl hz))
  have ue : U = 0 := by
    by_contra h
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero h
    exact conn (fun z => ¬Incident U z) (fun e he => not_congr (cl e he)) nr e.src
      (by rw [eq, inc_add]; exact .inr ⟨e, he, .inl rfl⟩) ⟨e, he, .inl rfl⟩
  rw [ue, add_zero] at eq
  subst E
  exact r.rotate root

end Parity

/-! ## Reading and splitting trails

The node `none` represents the boundary. At a node `some v`, an endpoint
of a word may be either `v` or a neighbor of `v`. Concatenation therefore
costs at most two steps. At `none` both endpoints must satisfy `B`.
-/

section Words

variable {G : SimpleGraph V} {B : V → Prop} {l k : List V}

def Near (G : SimpleGraph V) (u v : V) := u = v ∨ G.Adj u v

def Touch (G : SimpleGraph V) (B : V → Prop) : Option V → V → Prop
  | none => B
  | some u => Near G u

def Jump (G : SimpleGraph V) (B : V → Prop) (u v : V) :=
  ∃ z, Touch G B z u ∧ Touch G B z v

structure Word (G : SimpleGraph V) (B : V → Prop) (a b : Option V) (l : List V) : Prop where
  ne : l ≠ []
  chain : l.IsChain (Jump G B)
  first : ∀ x ∈ l.head?, Touch G B a x
  last : ∀ x ∈ l.getLast?, Touch G B b x

def Valid (G : SimpleGraph V) (B : V → Prop) (E : Net V) :=
  ∀ e ∈ E, Word G B e.src e.dst e.word

lemma Word.flip (h : Word G B a b l) : Word G B b a l.reverse :=
  ⟨by simpa using h.ne,
    List.isChain_reverse.mpr (h.chain.imp fun _ _ ⟨z,hx,hy⟩ => ⟨z,hy,hx⟩),
    by simpa using h.last, by simpa using h.first⟩

lemma Word.cat (h : Word G B a b l) (g : Word G B b c k) : Word G B a c (l ++ k) :=
  ⟨by simp [h.ne], h.chain.append g.chain fun x hx y hy => ⟨b, h.last x hx, g.first y hy⟩,
    by rw [List.head?_append_of_ne_nil _ h.ne]; exact h.first,
    by rw [List.getLast?_append_of_ne_nil _ g.ne]; exact g.last⟩

lemma valid_add : Valid G B (E + F) ↔ Valid G B E ∧ Valid G B F := by
  simp [Valid, or_imp, forall_and]

lemma Route.read (r : Route E a b) (v : Valid G B E) :
    (a = b ∧ body E = 0) ∨ ∃ l, Word G B a b l ∧ body E = l := by
  induction r with
  | nil => left; simp [body]
  | step e => exact .inr ⟨_, v e (by simp), body_one e⟩
  | rev _ ih =>
    rcases ih v with ⟨eq,h⟩ | ⟨l,w,h⟩
    · exact .inl ⟨eq.symm,h⟩
    · exact .inr ⟨_, w.flip, by simpa using h⟩
  | join _ _ il ir =>
    obtain ⟨vl,vr⟩ := valid_add.mp v
    rw [body_add]
    rcases il vl with ⟨rfl,h⟩ | ⟨l,w,h⟩
    · rw [h, zero_add]; exact ir vr
    rcases ir vr with ⟨rfl,g⟩ | ⟨k,u,g⟩
    · exact .inr ⟨_, w, by rw [g, add_zero, h]⟩
    · exact .inr ⟨_, w.cat u, by rw [h,g,Multiset.coe_add]⟩

def Within (E : Net V) (A : Option V → Prop) := ∀ z, Incident E z → A z

lemma within_add {A : Option V → Prop} :
    Within (E + F) A ↔ Within E A ∧ Within F A := by
  simp [Within, inc_add, or_imp, forall_and]

lemma within_one {A : Option V → Prop} {e : Arc V} (u : A e.src) (v : A e.dst) :
    Within {e} A := by
  intro z hz
  simp [Incident] at hz
  rcases hz with rfl | rfl <;> assumption

lemma valid_one {e : Arc V} (w : Word G B e.src e.dst e.word) : Valid G B {e} := by
  simpa [Valid] using w

def Border (G : SimpleGraph V) (B : V → Prop) (A : Option V → Prop) (x : V) :=
  ∃ z, A z ∧ Touch G B z x

lemma pieces {A : Option V → Prop} {x : V}
    (ha : A a) (hl : l.IsChain (Jump G B)) (hf : ∀ y ∈ l.head?, Touch G B a y)
    (hx : l.getLast? = some x)
    (h : (x :: k).IsChain (fun u v => Jump G B u v ∨ Border G B A u ∧ Border G B A v))
    (ht : ∀ y ∈ (x :: k).getLast?, Border G B A y) :
    ∃ E, Valid G B E ∧ Within E A ∧ body E = (↑(l ++ k) : Multiset V) := by
  induction k generalizing l x a with
  | nil =>
    obtain ⟨b,hb,hxb⟩ := ht x rfl
    refine ⟨{⟨a,b,l⟩}, valid_one ⟨?_,hl,hf,?_⟩, within_one ha hb, by simp⟩
    · intro eq
      change l = [] at eq
      simp [eq] at hx
    · simpa [hx] using hxb
  | cons y k ih =>
    rw [List.getLast?_cons_of_ne_nil (by simp)] at ht
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp h
    rcases step with s | ⟨⟨b,hb,hxb⟩,⟨c,hc,hyc⟩⟩
    · have hn : l ≠ [] := by rintro rfl; simp at hx
      have ch : (l ++ [y]).IsChain (Jump G B) :=
        hl.append (by simp) (by simpa [hx] using s)
      have first : ∀ z ∈ (l ++ [y]).head?, Touch G B a z := by
        rw [List.head?_append_of_ne_nil _ hn]; exact hf
      simpa using ih ha ch first (by simp) rest ht
    · obtain ⟨E,he,wa,eq⟩ := ih (l := [y]) hc (by simp) (by simpa using hyc) rfl rest ht
      refine ⟨{⟨a,b,l⟩} + E, valid_add.mpr ⟨valid_one ⟨?_,hl,hf,?_⟩,he⟩,
        within_add.mpr ⟨within_one ha hb,wa⟩, ?_⟩
      · intro eq'
        change l = [] at eq'
        simp [eq'] at hx
      · simpa [hx] using hxb
      · rw [body_add, body_one, eq, Multiset.coe_add]; rfl

end Words

/-! ## Adding edges along an arm of the cycle -/

variable {G : SimpleGraph V} {B : V → Prop} {l k : List V} {x y : V}

def On (l : List V) (z : Option V) := ∃ v ∈ l, z = some v

lemma on_cons : On (x :: l) a ↔ a = some x ∨ On l a := by
  simp [On, or_and_right, exists_or]

lemma single {u : V} (h : Touch G B a u) (k : Touch G B b u) :
    Valid G B {⟨a,b,[u]⟩} := by
  apply valid_one
  exact ⟨by simp, by simp, by simpa using h, by simpa using k⟩

section Arms
variable [DecidableEq V]

lemma binary (z : ZMod 2) (h : z ≠ 0) : z = 1 := by
  fin_cases z <;> first | rfl | contradiction

/-- Each vertex contributes one singleton word. Its far endpoint is either
the vertex itself or the next vertex, chosen to fix the degree at this vertex. -/
lemma arm (f : Option V → ZMod 2) (hl : l.Nodup) (ha : ¬On l a)
    (hf : ∀ v ∈ l.head?, Touch G B a v) (ch : l.IsChain G.Adj) (ht : y ∈ l.getLast?) :
    ∃ F : Net V, Valid G B F ∧ body F = l ∧ Within F (fun z => z = a ∨ On l z) ∧
      (∀ P, Closed F P → ∀ z, On l z → (P a ↔ P z)) ∧ deg F a = 1 ∧
      ∀ z, On l z → z ≠ some y → deg F z = f z := by
  induction l generalizing a f with
  | nil => simp at ht
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp hl
    rw [on_cons, not_or] at ha
    have av := ha.1
    have first := hf v rfl
    have vv : Touch G B (some v) v := Or.inl rfl
    cases l with
    | nil =>
      simp at ht
      subst y
      refine ⟨{⟨a,some v,[v]⟩}, single first vv, body_one _,
        within_one (.inl rfl) (.inr (on_cons.mpr (.inl rfl))), ?_, ?_, ?_⟩
      · intro P cl z hz
        simp [On] at hz
        subst z
        exact cl _ (Multiset.mem_singleton_self _)
      · simp [bit,av]
      · simp [On]
    | cons w l =>
      have vw := (List.isChain_cons_cons.mp ch).1
      have vn : ¬On (w :: l) (some v) := by simpa [On] using hv
      have wv : some w ≠ some v := fun h => vw.ne (Option.some.inj h.symm)
      obtain ⟨b,mem,tb,par⟩ : ∃ b, On (v :: w :: l) b ∧ Touch G B b v ∧
          bit (some v) b + 1 = f (some v) := by
        by_cases h : f (some v) = 0
        · exact ⟨some v, on_cons.mpr (.inl rfl), vv, by simp [h, bit, twice]⟩
        · exact ⟨some w, on_cons.mpr (.inr (on_cons.mpr (.inl rfl))),
            Or.inr vw.symm, by simp [bit, Ne.symm wv, binary _ h]⟩
      have ab : a ≠ b := by
        rintro rfl
        exact (not_or.mpr ha) (on_cons.mp mem)
      let e : Arc V := ⟨a,b,[v]⟩
      rw [List.getLast?_cons_of_ne_nil (by simp)] at ht
      obtain ⟨F,ok,bd,inside,link,dv,df⟩ := ih (a := some v)
        (fun z => deg {e} z + f z) nd vn (by simpa [Touch, Near] using Or.inr vw :
          ∀ u ∈ (w :: l).head?, Touch G B (some v) u)
        (List.isChain_cons_cons.mp ch).2 ht
      have sub : ∀ z, Incident F z → On (v :: w :: l) z :=
        fun z h => on_cons.mpr (inside z h)
      refine ⟨{e} + F, valid_add.mpr ⟨single first tb,ok⟩, ?_,
        within_add.mpr ⟨within_one (.inl rfl) (.inr mem),fun z h => .inr (sub z h)⟩, ?_, ?_, ?_⟩
      · rw [body_add,body_one,bd,Multiset.coe_add]; rfl
      · intro P cl z hz
        obtain ⟨ce,cf⟩ := closed_add.mp cl
        have all : ∀ u, On (v :: w :: l) u → (P (some v) ↔ P u) := by
          intro u hu
          rcases on_cons.mp hu with rfl | h
          · rfl
          exact link P cf u h
        exact (ce e (by simp)).trans ((all b mem).symm.trans (all z hz))
      · have da : deg F a = 0 := absent fun h => (not_or.mpr ha) (on_cons.mp (sub a h))
        rw [deg_add, da, deg_one]
        simp [e,bit,ab]
      · intro z hz ne
        rw [deg_add]
        rcases on_cons.mp hz with rfl | h
        · rw [dv,deg_one]
          simpa [e, bit, Ne.symm av] using par
        · rw [df z h ne, ← add_assoc, twice, zero_add]

def Zone (l : List V) (z : Option V) := z = none ∨ On l z

structure Leg (G : SimpleGraph V) (B : V → Prop) (E : Net V) (l : List V)
    (F : Net V) (t : Option V) : Prop where
  valid : Valid G B F
  words : body F = l
  within : Within F (Zone l)
  link : ∀ P, Closed F P → P none → ∀ z, Zone l z → P z
  terminal : Zone l t
  start : none ≠ t → deg F none = 1
  fixed : ∀ z, On l z → z ≠ t → deg F z = deg E z

lemma leg (E : Net V) (hl : l.Nodup) (hf : ∀ v ∈ l.head?, B v) (ch : l.IsChain G.Adj) :
    ∃ F, Leg G B E l F l.getLast? := by
  by_cases hn : l = []
  · subst l
    refine ⟨0, ?_, ?_, ?_, ?_, .inl rfl, ?_, ?_⟩
    · simp [Valid]
    · simp [body]
    · simp [Within, Incident]
    · simp [Zone, On]
    · simp
    · simp [On]
  let t := l.getLast hn
  have ht : t ∈ l.getLast? := List.getLast?_eq_some_getLast hn
  obtain ⟨F,ok,bd,ins,link,da,df⟩ := arm (G := G) (B := B) (a := none) (deg E) hl
    (by simp [On]) hf ch ht
  rw [show l.getLast? = some t from ht]
  refine ⟨F, ok, bd, ins, ?_, .inr ⟨t,List.mem_of_mem_getLast? ht,rfl⟩, fun _ => da, df⟩
  rintro P cl hp z (rfl | hz)
  · exact hp
  exact (link P cl z hz).mp hp

lemma read_all {A : Option V → Prop} (v : Valid G B E) (w : Within E A)
    (link : ∀ P, Closed E P → P none → ∀ z, A z → P z)
    (even : ∀ z, A z → z ≠ a → deg E z = 0) (ne : body E ≠ 0) :
    ∃ l, Word G B none none l ∧ body E = l := by
  have root : Incident E none := by
    have h0 : E ≠ 0 := by rintro rfl; simp [body] at ne
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero h0
    by_contra hn
    have cl : Closed E (fun z => ¬Incident E z) := fun d hd =>
      iff_of_false (fun h => h ⟨d,hd,.inl rfl⟩) (fun h => h ⟨d,hd,.inr rfl⟩)
    have h : Incident E e.src := ⟨e,he,.inl rfl⟩
    exact link _ cl hn _ (w _ h) h
  have ev : ∀ z, z ≠ a → deg E z = 0 := by
    intro z hz
    by_cases i : Incident E z
    · exact even z (w z i) hz
    exact absent i
  exact ((euler root (fun P cl h z i => link P cl h z (w z i)) ev).read v).resolve_left
    fun h => ne h.2

lemma join_odd (v : Valid G B E) (we : Within E (Zone l)) (odd : deg E none ≠ 0)
    (hl : l.Nodup) (hf : ∀ x ∈ l.head?, B x) (ch : l.IsChain G.Adj) (hn : l ≠ []) :
    ∃ m, Word G B none none m ∧ body E + ↑l = (↑m : Multiset V) := by
  obtain ⟨F,h⟩ := leg E hl hf ch
  rw [← h.words, ← body_add]
  apply read_all (a := l.getLast?) (valid_add.mpr ⟨v,h.valid⟩) (within_add.mpr ⟨we,h.within⟩)
  · exact fun P cl => h.link P (closed_add.mp cl).2
  · rintro z (rfl | hz) ne
    · rw [deg_add,h.start ne,binary _ odd,twice]
    · rw [deg_add,h.fixed z hz ne,twice]
  · simp [h.words,hn]

lemma connector (d : Option V → ZMod 2) (s t : Option V) :
    ∃ u, (u = s ∨ u = t) ∧ (s ≠ t → d s + (bit s u + bit s t) = 0) := by
  by_cases h : d s = 0
  · exact ⟨t,.inr rfl,fun _ => by rw [h,twice,add_zero]⟩
  exact ⟨s,.inl rfl,fun ne => by simp [bit,ne,binary _ h,twice]⟩

lemma join_even (v : Valid G B E) (we : Within E (fun z => Zone l z ∨ Zone k z))
    (even : deg E none = 0) (dis : ∀ z, On l z → ¬On k z)
    (hl : Leg G B E l F a) {H : Net V} (hk : Leg G B E k H b)
    (ay : Touch G B a y) (by' : Touch G B b y) :
    ∃ m, Word G B none none m ∧ body E + ↑l + ↑k + {y} = (↑m : Multiset V) := by
  let T := E + F + H
  obtain ⟨u,hu,fix⟩ := connector (deg T) a b
  have uy : Touch G B u y := hu.elim (fun h => h.symm ▸ ay) (fun h => h.symm ▸ by')
  let e : Arc V := ⟨u,b,[y]⟩
  let A := fun z => Zone l z ∨ Zone k z
  have au : A u := hu.elim (fun h => .inl (h.symm ▸ hl.terminal)) (fun h => .inr (h.symm ▸ hk.terminal))
  have val : Valid G B (T + {e}) :=
    valid_add.mpr ⟨valid_add.mpr ⟨valid_add.mpr ⟨v,hl.valid⟩,hk.valid⟩,single uy by'⟩
  have wi : Within (T + {e}) A := within_add.mpr ⟨within_add.mpr ⟨within_add.mpr
    ⟨we,fun z h => .inl (hl.within z h)⟩,fun z h => .inr (hk.within z h)⟩,
    within_one au (.inr hk.terminal)⟩
  have eq : body (T + {e}) = body E + (↑l : Multiset V) + (↑k : Multiset V) + {y} := by
    simp only [T,body_add,hl.words,hk.words,body_one]; rfl
  rw [← eq]
  apply read_all (a := b) val wi
  · intro P cl hp z hz
    obtain ⟨ct,_⟩ := closed_add.mp cl
    obtain ⟨cef,ck⟩ := closed_add.mp ct
    exact hz.elim (hl.link P (closed_add.mp cef).2 hp z) (hk.link P ck hp z)
  · intro z hz nb
    rw [deg_add, deg_one]
    by_cases na : z = a
    · subst z; exact fix nb
    have nu : z ≠ u := by rcases hu with rfl | rfl <;> assumption
    change deg T z + (bit z u + bit z b) = 0
    rw [show bit z u = 0 by simp [bit,nu], show bit z b = 0 by simp [bit,nb], add_zero,add_zero]
    unfold T
    rw [deg_add,deg_add]
    by_cases nz : z = none
    · subst z
      rw [even,hl.start na,hk.start nb,zero_add,twice]
    rcases hz with lz | kz
    · have onl := lz.resolve_left nz
      have zero : deg H z = 0 := absent fun i => dis z onl ((hk.within z i).resolve_left nz)
      rw [zero,hl.fixed z onl na,add_zero,twice]
    · have onk := kz.resolve_left nz
      have zero : deg F z = 0 := absent fun i => dis z ((hl.within z i).resolve_left nz) onk
      rw [zero,hk.fixed z onk nb,add_zero,twice]
  · rw [eq]; simp

end Arms

structure Road (G : SimpleGraph V) (B : V → Prop) (l : List V) : Prop where
  nd : l.Nodup
  chain : l.IsChain G.Adj
  first : ∀ v ∈ l.head?, B v
  last : ∀ v ∈ l.getLast?, B v

lemma Road.flip (h : Road G B l) : Road G B l.reverse :=
  ⟨by simpa using h.nd, List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm),
    by simpa using h.last, by simpa using h.first⟩

lemma left_leg [DecidableEq V] (E : Net V) (h : Road G B (l ++ y :: k)) :
    (∃ F, Leg G B E l F l.getLast?) ∧ Touch G B l.getLast? y := by
  obtain ⟨cl,_,bridge⟩ := List.isChain_append.mp h.chain
  have hf := h.first
  refine ⟨leg E (List.nodup_append.mp h.nd).1 ?_ cl, ?_⟩
  · by_cases hn : l = []
    · simp [hn]
    rw [List.head?_append_of_ne_nil _ hn] at hf
    exact hf
  · by_cases hn : l = []
    · subst l; exact hf y rfl
    rw [List.getLast?_eq_some_getLast hn]
    exact Or.inr (bridge _ (List.getLast?_eq_some_getLast hn) y rfl)

/-- An odd degree at the boundary calls for one arm around the whole cycle.
For even degree we split at the bound vertex and use it to connect the two
ends or to form a loop at one of them. -/
lemma join_paths [DecidableEq V] (h : Road G B l) (hy : y ∈ l)
    (v : Valid G B E) (we : Within E (fun z => Zone l z ∧ z ≠ some y)) :
    ∃ m, Word G B none none m ∧ body E + ↑l = (↑m : Multiset V) := by
  by_cases odd : deg E none ≠ 0
  · exact join_odd v (fun z hz => (we z hz).1) odd h.nd h.first h.chain (List.ne_nil_of_mem hy)
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hy
  obtain ⟨⟨F,hl⟩,ay⟩ := left_leg E h
  have rev : Road G B (q.reverse ++ y :: p.reverse) := by simpa using h.flip
  obtain ⟨⟨H,hk⟩,by'⟩ := left_leg E rev
  have wi : Within E (fun z => Zone p z ∨ Zone q.reverse z) := by
    intro z hz
    obtain ⟨rfl | ⟨x,hx,rfl⟩, ne⟩ := we z hz
    · exact .inl (.inl rfl)
    rcases List.mem_append.mp hx with u | u
    · exact .inl (.inr ⟨x,u,rfl⟩)
    have hm := (List.mem_cons.mp u).resolve_left (fun e => ne (congrArg some e))
    exact .inr (.inr ⟨x,List.mem_reverse.mpr hm,rfl⟩)
  have dis : ∀ z, On p z → ¬On q.reverse z := by
    rintro _ ⟨x,hx,rfl⟩ ⟨u,hu,eq⟩
    exact (List.nodup_append.mp h.nd).2.2 x hx u
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hu)) (Option.some.inj eq)
  obtain ⟨m,hm,eq⟩ := join_even v wi (not_not.mp odd) dis hl hk ay by'
  refine ⟨m,hm,?_⟩
  rw [← eq, Multiset.coe_reverse, ← Multiset.coe_add,
    show (↑(y :: q) : Multiset V) = {y} + (↑q : Multiset V) from (Multiset.singleton_add y (↑q : Multiset V)).symm]
  ac_rfl

/-! ## Finding a cycle with a bound vertex -/

variable {S D : Finset V}

/-- Every nonempty set missing the boundary has an exit even if any
one outside vertex is forbidden. -/
def Robust (G : SimpleGraph V) (B : V → Prop) (S : Finset V) : Prop :=
  ∀ D : Finset V, D.Nonempty → D ⊆ S → (∀ x ∈ D, ¬B x) →
    ∀ z : Option V, (∀ u ∈ D, some u ≠ z) → ∃ u ∈ D, ∃ v ∈ S, v ∉ D ∧ some v ≠ z ∧ G.Adj u v

def Hook (G : SimpleGraph V) (B : V → Prop) : Option V → V → Prop
  | none => B
  | some u => G.Adj u

def Sealed (G : SimpleGraph V) (S D : Finset V) (l : List V) :=
  ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ D ∨ v ∈ l

structure Gap (G : SimpleGraph V) (B : V → Prop) (S D : Finset V) (l : List V) : Prop where
  road : Road G B l
  sub : ∀ x ∈ l, x ∈ S
  ne : D.Nonempty
  inside : D ⊆ S
  out : ∀ x ∈ D, x ∉ l
  sealedGap : Sealed G S D l

lemma split_first {P : V → Prop} (l : List V) :
    ∃ p q, l = p ++ q ∧ (∀ x ∈ p, ¬P x) ∧ (∀ x ∈ q.head?, P x) := by
  classical
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons x l ih =>
    by_cases h : P x
    · exact ⟨[],x :: l,by simp [h]⟩
    obtain ⟨p,q,rfl,hp,hq⟩ := ih
    exact ⟨x :: p,q,rfl,by simpa [h] using hp,hq⟩

lemma cut (rob : Robust G B S) (g : Gap G B S D l) :
    ∃ p m q, l = p ++ m ++ q ∧ (∀ x ∈ m, ∀ u ∈ D, ¬G.Adj x u) ∧
      (∃ u ∈ D, Hook G B p.getLast? u) ∧ (∃ v ∈ D, Hook G B q.head? v) := by
  classical
  let P := fun x => ∃ u ∈ D, G.Adj x u
  obtain ⟨m,q,eq,hm,hq⟩ := split_first (P := P) l
  by_cases hb : ∃ u ∈ D, B u
  · refine ⟨[],m,q,by simpa using eq,fun x hx u hu h => hm x hx ⟨u,hu,h⟩,hb,?_⟩
    cases q with
    | nil => exact hb
    | cons v q => exact hq v rfl
  push Not at hb
  have hit : ∀ z, (∀ u ∈ D, some u ≠ z) → ∃ v ∈ l, some v ≠ z ∧ P v := by
    intro z hz
    obtain ⟨u,hu,v,hv,vo,ne,e⟩ := rob D g.ne g.inside hb z hz
    exact ⟨v,(g.sealedGap u hu v hv e).resolve_left vo,ne,u,hu,e.symm⟩
  cases q with
  | nil =>
    obtain ⟨v,hv,_,hp⟩ := hit none (by simp)
    exact (hm v (by simpa [eq] using hv) hp).elim
  | cons x q =>
    obtain ⟨n,r,eq',hn,hr⟩ := split_first (P := P) q
    refine ⟨m ++ [x],n,r,by simp [eq,eq'],fun v hv u hu h => hn v hv ⟨u,hu,h⟩,?_,?_⟩
    · simpa [Hook] using (show ∃ u ∈ D, G.Adj x u from hq x rfl)
    cases r with
    | cons y r => exact hr y rfl
    | nil =>
      have xl : x ∈ l := by simp [eq]
      obtain ⟨v,hv,ne,hp⟩ := hit (some x) fun u hu e =>
        g.out u hu ((Option.some.inj e).symm ▸ xl)
      simp [eq,eq'] at hv
      rcases hv with h | rfl | h
      · exact (hm v h hp).elim
      · exact (ne rfl).elim
      · exact (hn v h hp).elim

def Access (G : SimpleGraph V) (D : Finset V) (x y : V) :=
  ∃ l : List V, l.Nodup ∧ (∀ z ∈ l, z ∈ D) ∧ l.IsChain G.Adj ∧
    l.head? = some x ∧ l.getLast? = some y

lemma Access.extend (h : Access G D x y) {z} (hz : z ∈ D) (e : G.Adj y z) :
    Access G D x z := by
  classical
  obtain ⟨l,nd,sub,ch,hf,ht⟩ := h
  by_cases mem : z ∈ l
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
    rw [show p ++ z :: q = (p ++ [z]) ++ q by simp] at nd sub ch hf
    exact ⟨p ++ [z], (List.nodup_append.mp nd).1,
      fun v hv => sub v (List.mem_append_left _ hv), (List.isChain_append.mp ch).1,
      by rwa [List.head?_append_of_ne_nil _ (by simp)] at hf, by simp⟩
  · have hn : l ≠ [] := by rintro rfl; simp at hf
    refine ⟨l ++ [z], ?_, ?_, ch.append (by simp) (by simpa [ht] using e),
      by rw [List.head?_append_of_ne_nil _ hn]; exact hf,by simp⟩
    · rw [List.nodup_append]
      refine ⟨nd,by simp,?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact fun eq => mem (eq ▸ ha)
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact sub a h
      simpa [List.mem_singleton.mp h] using hz

def LeastGap (G : SimpleGraph V) (B : V → Prop) (S D : Finset V) :=
  ∀ (T : Finset V) (p : List V), Gap G B S T p → D.card ≤ T.card

lemma inside_path (g : Gap G B S D l) (least : LeastGap G B S D)
    (hx : x ∈ D) (hy : y ∈ D) : Access G D x y := by
  classical
  let T := D.filter (Access G D x)
  have sub : T ⊆ D := Finset.filter_subset _ _
  have xx : Access G D x x := ⟨[x],by simp [hx]⟩
  have gt : Gap G B S T l := by
    refine ⟨g.road,g.sub,⟨x,Finset.mem_filter.mpr ⟨hx,xx⟩⟩,sub.trans g.inside,
      fun u hu => g.out u (sub hu),?_⟩
    intro u hu v hv e
    rcases g.sealedGap u (sub hu) v hv e with h | h
    · exact .inl (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hu).2.extend h e⟩)
    exact .inr h
  have eq := Finset.eq_of_subset_of_card_le sub (least T l gt)
  exact (Finset.mem_filter.mp (show y ∈ T by rw [eq]; exact hy)).2

lemma hook_edge (h : Hook G B a x) (hy : y ∈ a) : G.Adj y x := by
  change a = some y at hy
  subst a
  exact h

lemma splice {p m q r : List V} (g : Gap G B S D (p ++ m ++ q))
    (nd : r.Nodup) (sub : ∀ z ∈ r, z ∈ D) (ch : r.IsChain G.Adj)
    (hf : r.head? = some x) (ht : r.getLast? = some y)
    (hx : Hook G B p.getLast? x) (hy : Hook G B q.head? y) :
    Road G B (p ++ r ++ q) := by
  have ne : r ≠ [] := by rintro rfl; simp at hf
  obtain ⟨npm,nq,pq⟩ := List.nodup_append.mp g.road.nd
  obtain ⟨cp,_,_⟩ := List.isChain_append.mp (List.isChain_append.mp g.road.chain).1
  have cq := (List.isChain_append.mp g.road.chain).2.1
  have old : ∀ z ∈ r, z ∉ p ++ m ++ q := fun z hz => g.out z (sub z hz)
  constructor
  · rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨(List.nodup_append.mp npm).1,nd,?_⟩,nq,?_⟩
    · rintro v hv u hu rfl
      exact old v hu (by simp [hv])
    · intro v hv u hu eq
      rcases List.mem_append.mp hv with h | h
      · exact pq v (by simp [h]) u hu eq
      exact old v h (by simp [eq,hu])
  · refine List.IsChain.append ?_ cq ?_
    · exact cp.append ch (by
        intro v hv u hu
        have eq : u = x := by symm; simpa [hf] using hu
        rw [eq]
        exact hook_edge hx hv)
    · rw [List.getLast?_append_of_ne_nil _ ne]
      intro v hv u hu
      have eq : v = y := by symm; simpa [ht] using hv
      rw [eq]
      exact (hook_edge hy hu).symm
  · by_cases hp : p = []
    · subst p
      simpa [List.head?_append_of_ne_nil _ ne,hf] using (show B x from hx)
    rw [List.append_assoc,List.head?_append_of_ne_nil _ hp]
    have first := g.road.first
    rwa [List.append_assoc,List.head?_append_of_ne_nil _ hp] at first
  · by_cases hq : q = []
    · subst q
      simpa [List.getLast?_append_of_ne_nil _ ne,ht] using (show B y from hy)
    rw [List.getLast?_append_of_ne_nil _ hq]
    have last := g.road.last
    rwa [List.getLast?_append_of_ne_nil _ hq] at last

/-- Choose a smallest nonempty region sealed off by a boundary-to-boundary
path. Reroute between consecutive attachments through that region. Any
vertices left in the region would contradict minimality. -/
lemma bound_path (rob : Robust G B S) (s : S.Nonempty) :
    ∃ l, Road G B l ∧ (∀ z ∈ l, z ∈ S) ∧ ∃ x ∈ l, ∀ z ∈ S, G.Adj x z → z ∈ l := by
  classical
  let P (n : ℕ) := ∃ (D : Finset V) (l : List V), Gap G B S D l ∧ D.card = n
  have ex : ∃ n, P n := ⟨_,S,[],⟨⟨by simp,by simp,by simp,by simp⟩,by simp,s,
    Finset.Subset.refl _,by simp,fun _ _ _ hz _ => .inl hz⟩,rfl⟩
  obtain ⟨D,l,g,hd⟩ := show P (Nat.find ex) from Nat.find_spec ex
  have least : LeastGap G B S D := by
    intro T p h
    rw [hd]
    exact Nat.find_min' ex ⟨T,p,h,rfl⟩
  obtain ⟨p,m,q,rfl,skip,⟨x,hx,ax⟩,⟨y,hy,ay⟩⟩ := cut rob g
  obtain ⟨r,nd,sub,ch,hf,ht⟩ := inside_path g least hx hy
  have road := splice g nd sub ch hf ht ax ay
  have ins : ∀ z ∈ p ++ r ++ q, z ∈ S := by
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (h | h) | h
    · exact g.sub z (by simp [h])
    · exact g.inside (sub z h)
    exact g.sub z (by simp [h])
  have xr : x ∈ r := List.mem_of_mem_head? hf
  have xl : x ∈ p ++ r ++ q := by simp [xr]
  have cover : ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ D ∨ v ∈ p ++ r ++ q := by
    intro u hu v hv e
    rcases g.sealedGap u hu v hv e with h | h
    · exact .inl h
    right
    simp only [List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · exact (skip v h u hu e.symm).elim
    exact .inr h
  refine ⟨_,road,ins,x,xl,?_⟩
  intro z hz e
  by_contra zn
  let T := D.filter (fun u => u ∉ p ++ r ++ q)
  have subT : T ⊆ D := Finset.filter_subset _ _
  have gt : Gap G B S T (p ++ r ++ q) := by
    refine ⟨road,ins,⟨z,Finset.mem_filter.mpr ⟨(cover x hx z hz e).resolve_right zn,zn⟩⟩,
      subT.trans g.inside,fun u hu => (Finset.mem_filter.mp hu).2,?_⟩
    intro u hu v hv uv
    by_cases h : v ∈ p ++ r ++ q
    · exact .inr h
    exact .inl (Finset.mem_filter.mpr ⟨(cover u (subT hu) v hv uv).resolve_right h,h⟩)
  have eq := Finset.eq_of_subset_of_card_le subT (least _ _ gt)
  exact (Finset.mem_filter.mp (show x ∈ T by rw [eq]; exact hx)).2 xl

/-! ## The induction with a contracted boundary -/

lemma to_net {A : Option V → Prop} (h : Word G (Border G B A) none none l) :
    ∃ E, Valid G B E ∧ Within E A ∧ body E = (↑l : Multiset V) := by
  cases l with
  | nil => exact (h.ne rfl).elim
  | cons v l =>
    obtain ⟨a,ha,hv⟩ := show Border G B A v from h.first v rfl
    refine pieces (l := [v]) (x := v) (k := l) ha (by simp) (by simpa using hv) rfl
      (h.chain.imp ?_) h.last
    rintro x y ⟨z,hx,hy⟩
    cases z with
    | none => exact .inr ⟨hx,hy⟩
    | some z => exact .inl ⟨some z,hx,hy⟩

section Reduction
variable [DecidableEq V]

lemma reduce_boundary (rob : Robust G B S)
    (bound : ∀ z ∈ S, G.Adj y z → z ∈ l) :
    Robust G (Border G B (fun z => Zone l z ∧ z ≠ some y)) (S \ l.toFinset) := by
  intro D nd sub miss a outside
  have ds : D ⊆ S := sub.trans Finset.sdiff_subset
  have noB : ∀ u ∈ D, ¬B u := fun u hu h => miss u hu ⟨none,⟨.inl rfl,by simp⟩,h⟩
  obtain ⟨u,hu,v,hv,hvd,ne,uv⟩ := rob D nd ds noB a outside
  refine ⟨u,hu,v,Finset.mem_sdiff.mpr ⟨hv,?_⟩,hvd,ne,uv⟩
  intro mem
  have vy : v ≠ y := by
    rintro rfl
    exact (Finset.mem_sdiff.mp (sub hu)).2 (List.mem_toFinset.mpr (bound u (ds hu) uv.symm))
  exact miss u hu ⟨some v,⟨.inr ⟨v,List.mem_toFinset.mp mem,rfl⟩,by simpa using vy⟩,Or.inr uv.symm⟩

/-- A spanning list with both ends on the boundary. Internal jumps may use
the boundary as a single intermediate vertex. Splitting at those jumps
gives the trails needed by the previous induction level. -/
lemma spanning (rob : Robust G B S) (sn : S.Nonempty) :
    ∃ l, Word G B none none l ∧ S.val = l := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    obtain ⟨p,hp,sub,y,hy,bound⟩ := bound_path rob sn
    have ps : p.toFinset ⊆ S := fun u hu => sub u (List.mem_toFinset.mp hu)
    let T := S \ p.toFinset
    let A := fun z => Zone p z ∧ z ≠ some y
    obtain ⟨E,v,w,eq⟩ : ∃ E, Valid G B E ∧ Within E A ∧ body E = T.val := by
      by_cases hn : T.Nonempty
      · have lt : T ⊂ S := Finset.sdiff_ssubset ps ⟨y,List.mem_toFinset.mpr hy⟩
        obtain ⟨l,h,el⟩ := ih T lt (reduce_boundary rob bound) hn
        rw [el]
        exact to_net h
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        exact ⟨0,by simp [Valid],by simp [Within,Incident],by simp [body]⟩
    obtain ⟨m,hm,em⟩ := join_paths hp hy v w
    refine ⟨m,hm,?_⟩
    have pv : p.toFinset.val = ↑p := by
      exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hp.nd)
    rw [← em, eq, ← pv]
    exact (Multiset.sub_add_cancel (Finset.val_le_iff.mpr ps)).symm

end Reduction

/-! ## Applying the induction to a finite graph -/

section Graph

lemma exit_walk {W : Type} {H : SimpleGraph W} {u v : W} (p : H.Walk u v)
    (P : W → Prop) (hu : P u) (hv : ¬P v) : ∃ a b, P a ∧ ¬P b ∧ H.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v e _ ih =>
    by_cases h : P w
    · exact ih h hv
    exact ⟨u,w,hu,h,e⟩

lemma exit_graph (conn : IsTwoConnected G) (r : V)
    (nd : D.Nonempty) (nr : r ∉ D) (no : ∀ x ∈ D, ¬G.Adj r x)
    (z : Option V) (outside : ∀ u ∈ D, some u ≠ z) :
    ∃ u ∈ D, ∃ v, v ≠ r ∧ v ∉ D ∧ some v ≠ z ∧ G.Adj u v := by
  obtain ⟨x,hx⟩ := nd
  by_cases h : ∃ w, z = some w ∧ w ≠ r
  · obtain ⟨w,rfl,ne⟩ := h
    let W := ({w} : Set V)ᶜ
    have xw : x ∈ W := fun he => outside x hx (congrArg some (show x = w from he))
    have rw' : r ∈ W := ne.symm
    obtain ⟨p⟩ := (conn.2 w).preconnected ⟨x,xw⟩ ⟨r,rw'⟩
    obtain ⟨a,b,ha,hb,e⟩ := exit_walk p (fun v => v.val ∈ D) hx nr
    have edge := SimpleGraph.induce_adj.mp e
    exact ⟨a.val,ha,b.val,fun eq => no _ ha (eq ▸ edge.symm),hb,
      fun eq => b.property (Option.some.inj eq),edge⟩
  · obtain ⟨p⟩ := conn.1.preconnected x r
    obtain ⟨a,b,ha,hb,e⟩ := exit_walk p (· ∈ D) hx nr
    have ne : b ≠ r := fun eq => no _ ha (eq ▸ e.symm)
    exact ⟨a,ha,b,ne,hb,fun eq => h ⟨b,eq.symm,ne⟩,e⟩

lemma short_iff (ne : x ≠ y) :
    G.edist x y ≤ 2 ↔ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y := by
  constructor
  · intro h
    have reach := SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt h (by exact_mod_cast ENat.natCast_lt_top 2)).ne
    obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_edist
    have len : p.length ≤ 2 := ENat.natCast_le_natCast.mp (by rw [hp]; exact h)
    cases p with
    | nil => exact (ne rfl).elim
    | cons e q =>
      cases q with
      | nil => exact .inl e
      | cons f t =>
        cases t with
        | nil => exact .inr ⟨_,e,f⟩
        | cons => simp only [SimpleGraph.Walk.length_cons] at len; omega
  · rintro (e | ⟨w,e,f⟩)
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr e]; norm_num
    · apply le_trans (SimpleGraph.edist_triangle (v := w))
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr e,SimpleGraph.edist_eq_one_iff_adj.mpr f]
      norm_num

lemma square [LinearOrder V] :
    (graphPower G 2).Adj x y ↔ x ≠ y ∧ (G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y) := by
  rw [graphPower,SimpleGraph.fromRel_adj,SimpleGraph.edist_comm (u := y) (v := x),or_self]
  simp only [Nat.cast_ofNat]
  exact and_congr_right fun h => short_iff h

lemma square_mono [LinearOrder V] {H : SimpleGraph V} (le : H ≤ G) :
    graphPower H 2 ≤ graphPower G 2 := by
  intro x y e
  rw [square] at e ⊢
  refine ⟨e.1,?_⟩
  rcases e.2 with h | ⟨w,h,k⟩
  · exact .inl (le h)
  exact .inr ⟨w,le h,le k⟩

lemma jump_adj [LinearOrder V] {r : V} (ne : x ≠ y) (h : Jump G (G.Adj r) x y) :
    (graphPower G 2).Adj x y := by
  refine square.mpr ⟨ne,?_⟩
  obtain ⟨z,hx,hy⟩ := h
  cases z with
  | none => exact .inr ⟨r,(show G.Adj r x from hx).symm,hy⟩
  | some u =>
    change Near G u x at hx
    change Near G u y at hy
    rcases hx with rfl | e <;> rcases hy with rfl | f
    · exact (ne rfl).elim
    · exact .inl f
    · exact .inl e.symm
    · exact .inr ⟨u,e.symm,f⟩

end Graph

section Indexing

variable [Fintype V] [LinearOrder V]

lemma cyclic_order {r : V} (hn : 3 ≤ l.length) (card : l.length = Fintype.card V)
    (nd : l.Nodup) (ch : l.IsChain (Jump G (G.Adj r)))
    (wrap : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, Jump G (G.Adj r) x y) :
    ∃ (e : ZMod l.length ≃ V), ∀ i, (graphPower G 2).Adj (e i) (e (i + 1)) := by
  have : NeZero l.length := ⟨by omega⟩
  have : Fact (1 < l.length) := ⟨by omega⟩
  let f := fun i : ZMod l.length => l.get ⟨i.val,i.val_lt⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact ZMod.val_injective _ (congrArg Fin.val (nd.get_inj_iff.mp eq))
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,(ZMod.card _).trans card⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro i
  change (graphPower G 2).Adj (f i) (f (i+1))
  have hi := i.val_lt
  have one := ZMod.val_one l.length
  have next : (i+1).val = if i.val + 1 < l.length then i.val + 1 else 0 := by
    split
    · rw [ZMod.val_add_of_lt (by omega),one]
    · rw [ZMod.val_add_of_le (by omega),one]
      omega
  apply jump_adj (r := r)
  · intro eq
    have val := congrArg ZMod.val (inj eq)
    split at next <;> omega
  have hi' := (i+1).val_lt
  change Jump G (G.Adj r) l[i.val] l[(i+1).val]
  split at next
  · rename_i h
    simp only [next]
    exact ch.getElem _ h
  · have last : i.val = l.length - 1 := by omega
    apply wrap
    · simp only [last,List.getElem_length_sub_one_eq_getLast]
      exact List.getLast?_eq_some_getLast _
    · simp only [next,List.getElem_zero_eq_head]
      exact List.head?_eq_some_head _

lemma root_word (conn : IsTwoConnected G) (r : V) (hn : 3 ≤ Fintype.card V) :
    ∃ l, Word G (G.Adj r) none none l ∧ (Finset.univ.erase r).val = l := by
  apply spanning
  · intro D nd sub no z outside
    have nr : r ∉ D := fun h => Finset.notMem_erase r _ (sub h)
    obtain ⟨u,hu,v,ne,hv,nz,e⟩ := exit_graph conn r nd nr no z outside
    exact ⟨u,hu,v,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,hv,nz,e⟩
  · rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega

end Indexing

end Fleischner

open Fleischner in
theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H3 := by
  intro V _ _ G hn conn
  obtain ⟨r⟩ := conn.1.nonempty
  obtain ⟨l,w,eq⟩ := root_word conn r hn
  have full : (↑(r :: l) : Multiset V) = Finset.univ.val := by
    change r ::ₘ (↑l : Multiset V) = _
    rw [← eq]
    rw [← Finset.cons_val (Finset.notMem_erase r _), Finset.cons_eq_insert,
      Finset.insert_erase (Finset.mem_univ r)]
  have nd : (r :: l).Nodup := Multiset.coe_nodup.mp (full.symm ▸ Finset.univ.nodup)
  have card : (r :: l).length = Fintype.card V := by
    simpa using congrArg Multiset.card full
  have h3 : 3 ≤ (r :: l).length := by rwa [card]
  have ch : (r :: l).IsChain (Jump G (G.Adj r)) :=
    List.isChain_cons.mpr ⟨fun v hv => ⟨some r,Or.inl rfl,Or.inr (w.first v hv)⟩,w.chain⟩
  refine ⟨_,h3,cyclic_order h3 card nd ch ?_⟩
  rw [List.getLast?_cons_of_ne_nil w.ne]
  intro x hx y hy
  have yr : r = y := by simpa using hy
  subst y
  exact ⟨some r,Or.inr (w.last x hx),Or.inl rfl⟩
