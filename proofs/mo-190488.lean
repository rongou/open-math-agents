import OMAStatements.S_mo_190488

/- Crux. Agreement and extension of attempts (https://mathoverflow.net/a/188230).

For every n ≥ 1 and k ∈ ℕ, every Σₙ formula G with k+3 variables,
every Σₙ formula C with two variables, every model (M,E) of Σₙ-KP,
and every parameter valuation a : Fin k → M, assume
* for all x,h ∈ M there exists a unique v ∈ M with G(a,x,h,v);
* for all x ∈ M there exists a unique c ∈ M with C(x,c);
* for all x,c,t ∈ M, if C(x,c) and t is the least transitive superset
  of x, then c ⊆ t.

An attempt (d,f) has transitive domain d. For each x ∈ d there exist
c,h,v ∈ M with C(x,c), h the restriction of f to c, (x,v) in f,
every w with (x,w) in f equal to v, and G(a,x,h,v). Here h is the set
of all Kuratowski pairs (z,w) in f with z ∈ c.

For every x ∈ M:
* for all d,f,e,g,v,w ∈ M, if (d,f) and (e,g) are attempts with
  x ∈ d, x ∈ e, (x,v) in f and (x,w) in g, then w = v;
* there exist d,f,v ∈ M such that (d,f) is an attempt with x ∈ d
  and (x,v) in f.

Both induction invariants assert the corresponding property at x
and at every member of the least transitive superset of x. -/

namespace OMA.S_mo_190488
universe u
namespace Worker

-- Syntactic operations on the pinned formulas and their realizations.
def neg : Formula k → Formula k
  | .eq i j => .ne i j
  | .ne i j => .eq i j
  | .mem i j => .notMem i j
  | .notMem i j => .mem i j
  | .and p q => .or (neg p) (neg q)
  | .or p q => .and (neg p) (neg q)
  | .ball i p => .bex i (neg p)
  | .bex i p => .ball i (neg p)
  | .all p => .ex (neg p)
  | .ex p => .all (neg p)

@[simp] theorem realize_neg {M : Type u} {E : M → M → Prop} (p : Formula k)
    (a : Fin k → M) : (neg p).Realize E a ↔ ¬ p.Realize E a := by
  classical
  induction p with
  | eq | ne | mem | notMem => simp [neg, Formula.Realize]
  | and p q hp hq => simp only [neg, Formula.Realize, hp, hq, not_and_or]
  | or p q hp hq => simp [neg, Formula.Realize, hp, hq]
  | ball i p hp => simp [neg, Formula.Realize, hp, not_forall]
  | bex i p hp => simp [neg, Formula.Realize, hp]
  | all p hp => simp [neg, Formula.Realize, hp, not_forall]
  | ex p hp => simp [neg, Formula.Realize, hp]

def rename (r : Fin k → Fin l) : Formula k → Formula l
  | .eq i j => .eq (r i) (r j)
  | .ne i j => .ne (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .notMem i j => .notMem (r i) (r j)
  | .and p q => .and (rename r p) (rename r q)
  | .or p q => .or (rename r p) (rename r q)
  | .ball i p => .ball (r i) (rename (Fin.cons 0 (Fin.succ ∘ r)) p)
  | .bex i p => .bex (r i) (rename (Fin.cons 0 (Fin.succ ∘ r)) p)
  | .all p => .all (rename (Fin.cons 0 (Fin.succ ∘ r)) p)
  | .ex p => .ex (rename (Fin.cons 0 (Fin.succ ∘ r)) p)

@[simp] theorem realize_rename {M : Type u} {E : M → M → Prop} (p : Formula k)
    (r : Fin k → Fin l) (a : Fin l → M) :
    (rename r p).Realize E a ↔ p.Realize E (a ∘ r) := by
  have env {k l : ℕ} (r : Fin k → Fin l) (a : Fin l → M) (x : M) :
      Fin.cons x a ∘ Fin.cons 0 (Fin.succ ∘ r) = Fin.cons x (a ∘ r) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  induction p generalizing l with
  | eq | ne | mem | notMem => rfl
  | and p q hp hq => simp [rename, Formula.Realize, hp, hq]
  | or p q hp hq => simp [rename, Formula.Realize, hp, hq]
  | ball i p hp => simp [rename, Formula.Realize, hp, env]
  | bex i p hp => simp [rename, Formula.Realize, hp, env]
  | all p hp => simp [rename, Formula.Realize, hp, env]
  | ex p hp => simp [rename, Formula.Realize, hp, env]

theorem complex_rename {p : Formula k} (hp : HasComplexity n s p) (r : Fin k → Fin l) : HasComplexity n s (rename r p) := by
  induction hp generalizing l with
  | eq => exact .eq _ _
  | ne => exact .ne _ _
  | mem => exact .mem _ _
  | notMem => exact .notMem _ _
  | and _ _ hp hq => exact .and (hp _) (hq _)
  | or _ _ hp hq => exact .or (hp _) (hq _)
  | ball _ _ hp => exact .ball _ (hp _)
  | bex _ _ hp => exact .bex _ (hp _)
  | all _ hp => exact .all (hp _)
  | ex _ hp => exact .ex (hp _)
  | lift _ hp => exact .lift (hp _)

theorem bounded_neg (p : Formula k) (hp : HasComplexity n s p) (hz : n = 0) :
    IsSigma 0 (neg p) := by
  induction hp with
  | eq => exact .ne _ _
  | ne => exact .eq _ _
  | mem => exact .notMem _ _
  | notMem => exact .mem _ _
  | and _ _ hp hq => exact .or (hp hz) (hq hz)
  | or _ _ hp hq => exact .and (hp hz) (hq hz)
  | ball _ _ hp => exact .bex _ (hp hz)
  | bex _ _ hp => exact .ball _ (hp hz)
  | all | ex | lift => omega

theorem bounded_up (p : Formula k) (hp : IsSigma 0 p) (n : ℕ) : IsSigma n p := by
  induction n with
  | zero => exact hp
  | succ n ih => exact .lift ih

-- Keep the complexity certificate alongside each formula constructor.
structure Code (n k : ℕ) where
  f : Formula k
  cert : IsSigma n f

namespace Code
def eq (i j : Fin k) : Code n k := ⟨.eq i j, .eq i j⟩
def mem (i j : Fin k) : Code n k := ⟨.mem i j, .mem i j⟩
def conj (p q : Code n k) : Code n k := ⟨.and p.f q.f, .and p.cert q.cert⟩
def disj (p q : Code n k) : Code n k := ⟨.or p.f q.f, .or p.cert q.cert⟩
def ball (i : Fin k) (p : Code n (k+1)) : Code n k := ⟨.ball i p.f, .ball i p.cert⟩
def bex (i : Fin k) (p : Code n (k+1)) : Code n k := ⟨.bex i p.f, .bex i p.cert⟩
def ex (hn : 1 ≤ n) (p : Code n (k+1)) : Code n k := ⟨.ex p.f, by
  cases n with
  | zero => omega
  | succ _ => exact .ex p.cert⟩
def neg0 (p : Code 0 k) : Code 0 k := ⟨neg p.f, bounded_neg p.f p.cert rfl⟩
def up (n : ℕ) (p : Code 0 k) : Code n k := ⟨p.f, bounded_up p.f p.cert n⟩
def map (p : Code n k) (r : Fin k → Fin l) : Code n l :=
  ⟨rename r p.f, complex_rename p.cert r⟩

variable {M : Type u} {E : M → M → Prop} {a : Fin k → M}
@[simp] theorem re_eq (i j : Fin k) : (eq (n:=n) i j).f.Realize E a ↔ a i = a j := Iff.rfl
@[simp] theorem re_mem (i j : Fin k) : (mem (n:=n) i j).f.Realize E a ↔ E (a i) (a j) := Iff.rfl
@[simp] theorem re_conj (p q : Code n k) :
    (conj p q).f.Realize E a ↔ p.f.Realize E a ∧ q.f.Realize E a := Iff.rfl
@[simp] theorem re_disj (p q : Code n k) :
    (disj p q).f.Realize E a ↔ p.f.Realize E a ∨ q.f.Realize E a := Iff.rfl
@[simp] theorem re_ball (i : Fin k) (p : Code n (k+1)) :
    (ball i p).f.Realize E a ↔ ∀ x, E x (a i) → p.f.Realize E (Fin.cons x a) := Iff.rfl
@[simp] theorem re_bex (i : Fin k) (p : Code n (k+1)) :
    (bex i p).f.Realize E a ↔ ∃ x, E x (a i) ∧ p.f.Realize E (Fin.cons x a) := Iff.rfl
@[simp] theorem re_ex (hn : 1 ≤ n) (p : Code n (k+1)) :
    (ex hn p).f.Realize E a ↔ ∃ x, p.f.Realize E (Fin.cons x a) := Iff.rfl
@[simp] theorem re_neg0 (p : Code 0 k) :
    (neg0 p).f.Realize E a ↔ ¬ p.f.Realize E a := realize_neg _ _
@[simp] theorem re_up (p : Code 0 k) :
    (up n p).f.Realize E a ↔ p.f.Realize E a := Iff.rfl
@[simp] theorem re_map (p : Code n l) (r : Fin l → Fin k) :
    (map p r).f.Realize E a ↔ p.f.Realize E (a ∘ r) := realize_rename _ _ _
end Code


def Code.imp0 (p q : Code 0 k) : Code 0 k := (p.neg0).disj q

@[simp] theorem Code.re_imp0 {M : Type u} {E : M → M → Prop} {a : Fin k → M}
    (p q : Code 0 k) :
    (p.imp0 q).f.Realize E a ↔ (p.f.Realize E a → q.f.Realize E a) := by
  simp only [Code.imp0, Code.re_disj, Code.re_neg0]
  tauto

def sub (a b : Fin k) : Code 0 k :=
  .ball a (.mem 0 b.succ)

def trans (a : Fin k) : Code 0 k :=
  .ball a (.ball 0 (.mem 0 a.succ.succ))

def ord (a : Fin k) : Code 0 k :=
  (trans a).conj (.ball a (trans 0))

-- The components of a Kuratowski pair can be quantified over its members.
def pair (p x y : Fin k) : Code 0 k :=
  (Code.mem x p).conj ((Code.mem y p).conj
    (.ball p ((Code.eq 0 x.succ).disj (.eq 0 y.succ))))

def opair (p x y : Fin k) : Code 0 k :=
  .bex p (.bex p.succ
    ((pair (0 : Fin (k+1)).succ x.succ.succ x.succ.succ).conj
      ((pair 0 x.succ.succ y.succ.succ).conj
        (pair p.succ.succ (0 : Fin (k+1)).succ 0))))

def entry (f x v : Fin k) : Code 0 k :=
  .bex f (opair 0 x.succ v.succ)

def key (p x : Fin k) : Code 0 k :=
  .bex p (.bex 0 (opair p.succ.succ x.succ.succ 0))

def keyIn (p d : Fin k) : Code 0 k :=
  .bex d (key p.succ 0)

def restriction (f d h : Fin k) : Code 0 k :=
  (Code.ball h ((Code.mem 0 f.succ).conj (keyIn 0 d.succ))).conj
    (.ball f ((keyIn 0 d.succ).imp0 (.mem 0 h.succ)))

def uniqueEntry (f x v : Fin k) : Code 0 k :=
  .ball f (.ball 0 (.ball 0
    ((opair (0 : Fin (k+1)).succ.succ x.succ.succ.succ 0).imp0
      (.eq 0 v.succ.succ.succ))))

section Semantics
variable {M : Type u} {E : M → M → Prop} {a : Fin k → M}

@[simp] theorem re_sub (i j : Fin k) : (sub i j).f.Realize E a ↔ IsSubset E (a i) (a j) := by
  simp [sub, IsSubset]

@[simp] theorem re_trans (i : Fin k) : (trans i).f.Realize E a ↔ IsTransitiveSet E (a i) := by
  simp [trans, IsTransitiveSet]

@[simp] theorem re_ord (i : Fin k) : (ord i).f.Realize E a ↔ IsOrdinal E (a i) := by
  simp [ord, IsOrdinal]

@[simp] theorem re_pair (p x y : Fin k) :
    (pair p x y).f.Realize E a ↔ IsUnorderedPair E (a p) (a x) (a y) := by
  simp only [pair, Code.re_conj, Code.re_mem, Code.re_ball, Code.re_disj, Code.re_eq,
    Fin.cons_zero, Fin.cons_succ, IsUnorderedPair]
  constructor
  · rintro ⟨hx, hy, h⟩ z
    exact ⟨h z, fun hz => hz.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩
  · intro h
    exact ⟨(h _).2 (Or.inl rfl), (h _).2 (Or.inr rfl), fun z => (h z).1⟩

@[simp] theorem re_opair (p x y : Fin k) :
    (opair p x y).f.Realize E a ↔ IsOrderedPair E (a p) (a x) (a y) := by
  simp only [opair, Code.re_bex, Code.re_conj, re_pair, Fin.cons_zero, Fin.cons_succ, IsOrderedPair]
  constructor
  · rintro ⟨b, -, c, -, h⟩
    exact ⟨b, c, h⟩
  · rintro ⟨b, c, hb, hc, hp⟩
    exact ⟨b, (hp _).2 (.inl rfl), c, (hp _).2 (.inr rfl), hb, hc, hp⟩

theorem opair_value {p x v : M} (h : IsOrderedPair E p x v) :
    ∃ b, E b p ∧ E v b := by
  obtain ⟨b, c, hb, hc, hp⟩ := h
  exact ⟨c, (hp _).2 (.inr rfl), (hc _).2 (.inr rfl)⟩

def Entry (E : M → M → Prop) (f x v : M) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p x v

def Restr (E : M → M → Prop) (f d h : M) : Prop :=
  ∀ p, E p h ↔ E p f ∧ ∃ x v, E x d ∧ IsOrderedPair E p x v

@[simp] theorem re_entry (f x v : Fin k) :
    (entry f x v).f.Realize E a ↔ Entry E (a f) (a x) (a v) := by
  simp [entry, Entry]

@[simp] theorem re_key (p x : Fin k) :
    (key p x).f.Realize E a ↔ ∃ v, IsOrderedPair E (a p) (a x) v := by
  simp only [key, Code.re_bex, re_opair, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨b, -, v, -, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb, h⟩ := opair_value hv
    exact ⟨b, hb, v, h, hv⟩

@[simp] theorem re_keyIn (p d : Fin k) :
    (keyIn p d).f.Realize E a ↔ ∃ x v, E x (a d) ∧ IsOrderedPair E (a p) x v := by
  simp only [keyIn, Code.re_bex, re_key, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨x, hx, v, hv⟩
    exact ⟨x, v, hx, hv⟩
  · rintro ⟨x, v, hx, hv⟩
    exact ⟨x, hx, v, hv⟩

@[simp] theorem re_restriction (f d h : Fin k) :
    (restriction f d h).f.Realize E a ↔ Restr E (a f) (a d) (a h) := by
  simp only [restriction, Code.re_conj, Code.re_ball, Code.re_mem, re_keyIn,
    Code.re_imp0, Fin.cons_zero, Fin.cons_succ, Restr]
  constructor
  · rintro ⟨hf, hh⟩ p
    exact ⟨hf p, fun hp => hh p hp.1 hp.2⟩
  · intro hh
    exact ⟨fun p => (hh p).1, fun p hp hd => (hh p).2 ⟨hp, hd⟩⟩

@[simp] theorem re_uniqueEntry (f x v : Fin k) :
    (uniqueEntry f x v).f.Realize E a ↔ ∀ w, Entry E (a f) (a x) w → w = a v := by
  simp only [uniqueEntry, Code.re_ball, Code.re_imp0, re_opair, Code.re_eq,
    Fin.cons_zero, Fin.cons_succ, Entry]
  constructor
  · rintro h w ⟨p, hp, hw⟩
    obtain ⟨b, hb, hwb⟩ := opair_value hw
    exact h p hp b hb w hwb hw
  · exact fun h p hp b hb w hw hop => h w ⟨p, hp, hop⟩

end Semantics


section SetOperations
variable {M : Type u} {E : M → M → Prop} {n : ℕ}

theorem pair_unique (kp : IsSigmaKP E n) {p q x y : M}
    (hp : IsUnorderedPair E p x y) (hq : IsUnorderedPair E q x y) : p = q :=
  kp.extensionality p q fun z => (hp z).trans (hq z).symm

theorem opair_exists (kp : IsSigmaKP E n) (x y : M) : ∃ p, IsOrderedPair E p x y := by
  obtain ⟨a, ha⟩ := kp.pairing x x
  obtain ⟨b, hb⟩ := kp.pairing x y
  obtain ⟨p, hp⟩ := kp.pairing a b
  exact ⟨p, a, b, ha, hb, hp⟩

theorem opair_unique (kp : IsSigmaKP E n) {p q x y : M}
    (hp : IsOrderedPair E p x y) (hq : IsOrderedPair E q x y) : p = q := by
  obtain ⟨a, b, ha, hb, hp⟩ := hp
  obtain ⟨c, d, hc, hd, hq⟩ := hq
  have e₁ := pair_unique kp ha hc
  have e₂ := pair_unique kp hb hd
  subst c
  subst d
  exact pair_unique kp hp hq

theorem opair_key {p x y : M} (hp : IsOrderedPair E p x y) :
    ∀ b, E b p → E x b := by
  obtain ⟨a, b, ha, hb, h⟩ := hp
  intro c hc
  rcases (h c).1 hc with rfl | rfl
  · exact (ha _).2 (.inl rfl)
  · exact (hb _).2 (.inl rfl)

theorem opair_components {p x y z : M} (hp : IsOrderedPair E p x y) :
    (∃ b, E b p ∧ E z b) ↔ z = x ∨ z = y := by
  obtain ⟨a, b, ha, hb, h⟩ := hp
  constructor
  · rintro ⟨c, hc, hz⟩
    rcases (h c).1 hc with rfl | rfl
    · exact .inl (((ha _).1 hz).elim id id)
    · exact (hb _).1 hz
  · intro hz
    exact ⟨b, (h _).2 (.inr rfl), (hb _).2 hz⟩

theorem opair_injective {p x y z w : M}
    (hp : IsOrderedPair E p x y) (hq : IsOrderedPair E p z w) : x = z ∧ y = w := by
  have hx : x = z := by
    obtain ⟨a, b, ha, hb, h⟩ := hq
    exact ((ha _).1 (opair_key hp a ((h _).2 (.inl rfl)))).elim id id
  subst z
  have h₁ := (opair_components hq).1 ((opair_components hp).2 (Or.inr rfl))
  have h₂ := (opair_components hp).1 ((opair_components hq).2 (Or.inr rfl))
  exact ⟨rfl, h₁.elim (fun e => h₂.elim (fun e' => e.trans e'.symm) Eq.symm) id⟩

theorem join (kp : IsSigmaKP E n) (a b : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∨ E x b := by
  obtain ⟨p, hp⟩ := kp.pairing a b
  obtain ⟨c, hc⟩ := kp.unionSet p
  refine ⟨c, fun x => (hc x).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases (hp y).1 hy with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (hx | hx)
    · exact ⟨a, (hp _).2 (.inl rfl), hx⟩
    · exact ⟨b, (hp _).2 (.inr rfl), hx⟩

theorem insert (kp : IsSigmaKP E n) (a b : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∨ x = b := by
  obtain ⟨s, hs⟩ := kp.pairing b b
  obtain ⟨c, hc⟩ := join kp a s
  exact ⟨c, fun x => by rw [hc x, hs x, or_self]⟩

theorem sep (kp : IsSigmaKP E n) (p : Code n (k+1)) (a : Fin k → M) (b : M) :
    ∃ c, ∀ x, E x c ↔ E x b ∧ p.f.Realize E (Fin.cons x a) :=
  kp.separationSchema k p.f p.cert a b

theorem collect (kp : IsSigmaKP E n) (p : Code n (k+2)) (a : Fin k → M) (b : M)
    (h : ∀ x, E x b → ∃ y, p.f.Realize E (Fin.cons y (Fin.cons x a))) :
    ∃ c, ∀ x, E x b → ∃ y, E y c ∧ p.f.Realize E (Fin.cons y (Fin.cons x a)) :=
  kp.collectionSchema k p.f p.cert a b h

theorem sepComplement (kp : IsSigmaKP E n) (p : Code n (k+1)) (a : Fin k → M) (b : M) :
    ∃ c, ∀ x, E x c ↔ E x b ∧ ¬ p.f.Realize E (Fin.cons x a) := by
  obtain ⟨s, hs⟩ := sep kp p a b
  obtain ⟨c, hc⟩ := sep kp ((Code.mem (k:=2) 0 ((0 : Fin 1).succ)).neg0.up n)
    (Fin.cons s Fin.elim0) b
  refine ⟨c, fun x => ?_⟩
  simp only [Code.re_up, Code.re_neg0, Code.re_mem, Fin.cons_zero, Fin.cons_succ] at hc
  rw [hc, hs]
  tauto

end SetOperations

def Cover (E : M → M → Prop) (x d : M) : Prop :=
  IsSubset E x d ∧ IsTransitiveSet E d

def coverCode (x d : Fin k) : Code 0 k :=
  (sub x d).conj (trans d)

def badCode (hn : 1 ≤ n) (z x : Fin k) : Code n k :=
  .ex hn (((coverCode x.succ 0).conj ((Code.mem z.succ 0).neg0)).up n)

section Closure
variable {M : Type u} {E : M → M → Prop} {n : ℕ} {a : Fin k → M}

@[simp] theorem re_cover (x d : Fin k) :
    (coverCode x d).f.Realize E a ↔ Cover E (a x) (a d) := by
  simp [coverCode, Cover]

@[simp] theorem re_bad (hn : 1 ≤ n) (z x : Fin k) :
    (badCode hn z x).f.Realize E a ↔ ∃ d, Cover E (a x) d ∧ ¬ E (a z) d := by
  simp [badCode]

theorem cover_exists (kp : IsSigmaKP E n) (hn : 1 ≤ n) (x : M) :
    ∃ d, Cover E x d := by
  let c : Code n 1 := .ex hn ((coverCode (0 : Fin 1).succ 0).up n)
  have hc (x : M) : c.f.Realize E (Fin.cons x Fin.elim0) ↔ ∃ d, Cover E x d := by
    simp [c]
  apply (hc x).1
  apply kp.inductionSchema 0 c.f Fin.elim0 _ x
  intro y ih
  apply (hc y).2
  let cc : Code n 2 := (coverCode (0 : Fin 1).succ 0).up n
  have hcc (z d : M) : cc.f.Realize E (Fin.cons d (Fin.cons z Fin.elim0)) ↔
      Cover E z d := by simp [cc]
  obtain ⟨a, ha⟩ := collect kp cc Fin.elim0 y
    (fun z hz => ((hc z).1 (ih z hz)).imp fun d hd => (hcc z d).2 hd)
  obtain ⟨b, hb⟩ := sep kp ((trans (0 : Fin 1)).up n) Fin.elim0 a
  simp only [Code.re_up, re_trans, Fin.cons_zero] at hb
  obtain ⟨w, hw⟩ := kp.unionSet b
  obtain ⟨d, hd⟩ := join kp y w
  refine ⟨d, fun z hz => (hd z).2 (.inl hz), ?_⟩
  intro z hz t ht
  apply (hd t).2
  right
  apply (hw t).2
  rcases (hd z).1 hz with hz | hz
  · obtain ⟨s, hs, h⟩ := ha z hz
    have hcover := (hcc z s).1 h
    exact ⟨s, (hb s).2 ⟨hs, hcover.2⟩, hcover.1 t ht⟩
  · obtain ⟨s, hs, hzs⟩ := (hw z).1 hz
    exact ⟨s, hs, ((hb s).1 hs).2 z hzs t ht⟩

-- Inside a transitive cover, separate the elements that have no counterexample cover.
theorem closure_exists (kp : IsSigmaKP E n) (hn : 1 ≤ n) (x : M) :
    ∃ d, IsTransitiveClosure E x d := by
  classical
  obtain ⟨t, ht⟩ := cover_exists kp hn x
  obtain ⟨d, hd⟩ := sepComplement kp (badCode hn (0 : Fin 2) (0 : Fin 1).succ)
    (Fin.cons x Fin.elim0) t
  simp only [re_bad, Fin.cons_zero, Fin.cons_succ, not_exists, not_and, not_not] at hd
  exact ⟨d,
    fun z hz => (hd z).2 ⟨ht.1 z hz, fun b hb => hb.1 z hz⟩,
    fun z hz w hw => (hd w).2 ⟨ht.2 z ((hd z).1 hz).1 w hw,
      fun b hb => hb.2 z (((hd z).1 hz).2 b hb) w hw⟩,
    fun b hs htr z hz => ((hd z).1 hz).2 b ⟨hs, htr⟩⟩

theorem closure_unique (kp : IsSigmaKP E n) {x d t : M}
    (hd : IsTransitiveClosure E x d) (ht : IsTransitiveClosure E x t) : d = t :=
  kp.extensionality d t fun z => ⟨hd.2.2 t ht.1 ht.2.1 z, ht.2.2 d hd.1 hd.2.1 z⟩

theorem bad_iff {x t z : M} (ht : IsTransitiveClosure E x t) :
    (∃ b, Cover E x b ∧ ¬ E z b) ↔ ¬ E z t := by
  constructor
  · rintro ⟨b, hb, hzb⟩ hzt
    exact hzb (ht.2.2 b hb.1 hb.2 z hzt)
  · intro hzt
    exact ⟨t, ⟨ht.1, ht.2.1⟩, hzt⟩

def belowCode (hn : 1 ≤ n) (z x : Fin k) : Code n k :=
  (((Code.mem z x).neg0).up n).conj (.ball x (badCode hn z.succ 0))

theorem closure_decompose (kp : IsSigmaKP E n) (hn : 1 ≤ n) {x t z : M}
    (ht : IsTransitiveClosure E x t) :
    E z t ↔ E z x ∨ ∃ y d, E y x ∧ IsTransitiveClosure E y d ∧ E z d := by
  classical
  let RHS (z : M) := E z x ∨ ∃ y d, E y x ∧ IsTransitiveClosure E y d ∧ E z d
  have hsub (z : M) : RHS z → E z t := by
    rintro (hz | ⟨y, d, hy, hd, hz⟩)
    · exact ht.1 z hz
    · exact hd.2.2 t (ht.2.1 y (ht.1 y hy)) ht.2.1 z hz
  obtain ⟨c, hc⟩ := sepComplement kp (belowCode hn (0 : Fin 2) (0 : Fin 1).succ)
    (Fin.cons x Fin.elim0) t
  simp only [belowCode, Code.re_up, Code.re_conj, Code.re_neg0, Code.re_mem, Code.re_ball,
    re_bad, Fin.cons_zero, Fin.cons_succ] at hc
  have H (z : M) : E z c ↔ RHS z := by
    rw [hc]
    refine ⟨?_, fun h => ⟨hsub z h, ?_⟩⟩
    · rintro ⟨-, h⟩
      by_cases hz : E z x
      · exact .inl hz
      · right
        obtain ⟨y, hy⟩ := not_forall.mp (fun hall => h ⟨hz, hall⟩)
        obtain ⟨d, hd⟩ := closure_exists kp hn y
        have p : E y x ∧ ¬ (∃ b, Cover E y b ∧ ¬ E z b) := by
          exact Classical.not_imp.mp hy
        exact ⟨y, d, p.1, hd, not_not.mp (fun h => p.2 ((bad_iff hd).2 h))⟩
    · rintro ⟨hnx, hb⟩
      rcases h with h | ⟨y, d, hy, hd, hz⟩
      · exact hnx h
      · exact (bad_iff hd).1 (hb y hy) hz
  have htr : IsTransitiveSet E c := by
    intro y hy w hw
    apply (H w).2
    rcases (H y).1 hy with hy | ⟨v, d, hv, hd, hy⟩
    · obtain ⟨d, hd⟩ := closure_exists kp hn y
      exact .inr ⟨y, d, hy, hd, hd.1 w hw⟩
    · exact .inr ⟨v, d, hv, hd, hd.2.1 y hy w hw⟩
  exact ⟨fun hz => (H z).1 (ht.2.2 c (fun y hy => (H y).2 (.inl hy)) htr z hz), hsub z⟩

-- Strengthen the induction formula to include every element of the closure.
theorem strongInduct (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    (p : Formula (k+1)) (a : Fin k → M)
    (step : ∀ x t, IsTransitiveClosure E x t →
      (∀ z, E z t → p.Realize E (Fin.cons z a)) → p.Realize E (Fin.cons x a)) :
    ∀ x, p.Realize E (Fin.cons x a) := by
  classical
  let q : Formula (k+1) :=
    .and p (.all (.or (badCode hn 0 (0 : Fin (k+1)).succ).f
      (rename (Fin.cons 0 (fun i => i.succ.succ)) p)))
  have sem (x t : M) (ht : IsTransitiveClosure E x t) :
      q.Realize E (Fin.cons x a) ↔
        p.Realize E (Fin.cons x a) ∧ ∀ z, E z t → p.Realize E (Fin.cons z a) := by
    have env (z : M) : Fin.cons z (Fin.cons x a) ∘ Fin.cons 0
        (fun i : Fin k => i.succ.succ) = Fin.cons z a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp only [q, Formula.Realize, re_bad, Fin.cons_zero, Fin.cons_succ, realize_rename,
      env, bad_iff ht, or_iff_not_imp_left, not_not]
  have hq : ∀ x, q.Realize E (Fin.cons x a) := by
    apply kp.inductionSchema k q a
    intro x ih
    obtain ⟨t, ht⟩ := closure_exists kp hn x
    have hall (z : M) (hz : E z t) : p.Realize E (Fin.cons z a) := by
      rcases (closure_decompose kp hn ht).1 hz with hz | ⟨y, d, hy, hd, hz⟩
      · obtain ⟨d, hd⟩ := closure_exists kp hn z
        exact ((sem z d hd).1 (ih z hz)).1
      · exact ((sem y d hd).1 (ih y hy)).2 z hz
    exact (sem x t ht).2 ⟨step x t ht hall, hall⟩
  intro x
  obtain ⟨t, ht⟩ := closure_exists kp hn x
  exact ((sem x t ht).1 (hq x)).1

end Closure


section Graphs
variable {M : Type u} {E : M → M → Prop} {n : ℕ}

theorem restrict_exists (kp : IsSigmaKP E n) (f d : M) : ∃ h, Restr E f d h := by
  obtain ⟨h, hh⟩ := sep kp ((keyIn (0 : Fin 2) (0 : Fin 1).succ).up n)
    (Fin.cons d Fin.elim0) f
  exact ⟨h, fun p => by simpa only [Code.re_up, re_keyIn, Fin.cons_zero, Fin.cons_succ] using hh p⟩

theorem restrict_iff (kp : IsSigmaKP E n) {f d h : M} :
    Restr E f d h ↔ IsHistory E (Entry E f) d h := by
  constructor
  · intro hh p
    rw [hh p]
    constructor
    · rintro ⟨hp, x, v, hx, hv⟩
      exact ⟨x, v, hx, ⟨p, hp, hv⟩, hv⟩
    · rintro ⟨x, v, hx, ⟨q, hq, hqv⟩, hpv⟩
      have e := opair_unique kp hqv hpv
      exact ⟨e ▸ hq, x, v, hx, hpv⟩
  · intro hh p
    rw [hh p]
    constructor
    · rintro ⟨x, v, hx, ⟨q, hq, hqv⟩, hpv⟩
      have e := opair_unique kp hqv hpv
      exact ⟨e ▸ hq, x, v, hx, hpv⟩
    · rintro ⟨hp, x, v, hx, hv⟩
      exact ⟨x, v, hx, ⟨p, hp, hv⟩, hv⟩

theorem history_congr {P Q : M → M → Prop} {d h : M}
    (hh : IsHistory E P d h) (he : ∀ x, E x d → ∀ v, P x v ↔ Q x v) :
    IsHistory E Q d h := by
  intro p
  rw [hh p]
  constructor
  · rintro ⟨x, v, hx, hv, hp⟩
    exact ⟨x, v, hx, (he x hx v).1 hv, hp⟩
  · rintro ⟨x, v, hx, hv, hp⟩
    exact ⟨x, v, hx, (he x hx v).2 hv, hp⟩

theorem restrict_congr (kp : IsSigmaKP E n) {f g d h : M} (hh : Restr E f d h)
    (he : ∀ x, E x d → ∀ v, Entry E f x v ↔ Entry E g x v) : Restr E g d h :=
  (restrict_iff kp).2 (history_congr ((restrict_iff kp).1 hh) he)

theorem entry_of_history {F : M → M → Prop} {d h x v : M} (hh : IsHistory E F d h) :
    Entry E h x v → E x d ∧ F x v := by
  rintro ⟨p, hp, hv⟩
  obtain ⟨z, w, hz, hw, hpw⟩ := (hh p).1 hp
  obtain ⟨rfl, rfl⟩ := opair_injective hpw hv
  exact ⟨hz, hw⟩

theorem entry_history (kp : IsSigmaKP E n) {F : M → M → Prop} {d h x v : M}
    (hh : IsHistory E F d h) (hx : E x d) : Entry E h x v ↔ F x v := by
  refine ⟨fun hv => (entry_of_history hh hv).2, fun hv => ?_⟩
  obtain ⟨p, hp⟩ := opair_exists kp x v
  exact ⟨p, (hh p).2 ⟨x, v, hx, hv, hp⟩, hp⟩

theorem entry_insert {g f p x v : M} (hi : ∀ q, E q g ↔ E q f ∨ q = p)
    (hp : IsOrderedPair E p x v) (z w : M) :
    Entry E g z w ↔ Entry E f z w ∨ (z = x ∧ w = v) := by
  constructor
  · rintro ⟨q, hq, hzw⟩
    rcases (hi q).1 hq with hf | rfl
    · exact .inl ⟨q, hf, hzw⟩
    · exact .inr (opair_injective hzw hp)
  · rintro (⟨q, hq, hzw⟩ | ⟨rfl, rfl⟩)
    · exact ⟨q, (hi q).2 (.inl hq), hzw⟩
    · exact ⟨p, (hi p).2 (.inr rfl), hp⟩

theorem comp_cons {α : Type*} (a : Fin l → α) (i : Fin l) (r : Fin k → Fin l) :
    a ∘ Fin.cons i r = Fin.cons (a i) (a ∘ r) := by
  funext j
  refine Fin.cases ?_ (fun x => ?_) j <;> simp [Function.comp_def]

def val (P : Code n (k+2)) (r : Fin k → Fin l) (x v : Fin l) : Code n l :=
  P.map (Fin.cons v (Fin.cons x r))

@[simp] theorem re_val (P : Code n (k+2)) (r : Fin k → Fin l) (x v : Fin l)
    (a : Fin l → M) :
    (val P r x v).f.Realize E a ↔ P.f.Realize E (Fin.cons (a v) (Fin.cons (a x) (a ∘ r))) := by
  simp only [val, Code.re_map, comp_cons]

def rowCode (hn : 1 ≤ n) (P : Code n (k+2)) (r : Fin k → Fin l)
    (p x : Fin l) : Code n l :=
  .ex hn (((opair p.succ x.succ 0).up n).conj (val P (fun i => (r i).succ) x.succ 0))

@[simp] theorem re_rowCode (hn : 1 ≤ n) (P : Code n (k+2)) (r : Fin k → Fin l)
    (p x : Fin l) (a : Fin l → M) :
    (rowCode hn P r p x).f.Realize E a ↔
      ∃ v, IsOrderedPair E (a p) (a x) v ∧
        P.f.Realize E (Fin.cons v (Fin.cons (a x) (a ∘ r))) := by
  simp [rowCode, Function.comp_def]

-- Collection bounds the rows and separation retains those satisfying the formula.
theorem graphOn (kp : IsSigmaKP E n) (hn : 1 ≤ n) (P : Code n (k+2))
    (a : Fin k → M) (d : M)
    (ha : ∀ x, E x d → ∃! v, P.f.Realize E (Fin.cons v (Fin.cons x a))) :
    ∃ h, IsHistory E (fun x v => P.f.Realize E (Fin.cons v (Fin.cons x a))) d h := by
  let rr : Fin k → Fin (k+2) := fun i => i.succ.succ
  let pc := rowCode hn P rr 0 (0 : Fin (k+1)).succ
  have hpc (p x : M) : pc.f.Realize E (Fin.cons p (Fin.cons x a)) ↔
      ∃ v, IsOrderedPair E p x v ∧ P.f.Realize E (Fin.cons v (Fin.cons x a)) := by
    simp [pc, rr, Function.comp_def]
  obtain ⟨c, hc⟩ := collect kp pc a d (by
    intro x hx
    obtain ⟨v, hv, -⟩ := ha x hx
    obtain ⟨p, hp⟩ := opair_exists kp x v
    exact ⟨p, (hpc p x).2 ⟨v, hp, hv⟩⟩)
  let r₁ : Fin k → Fin (k+3) := fun i => i.succ.succ.succ
  let ps : Code n (k+2) :=
    .bex (0 : Fin (k+1)).succ (rowCode hn P r₁ (0 : Fin (k+2)).succ 0)
  obtain ⟨h, hh⟩ := sep kp ps (Fin.cons d a) c
  have hs (p : M) :
      ps.f.Realize E (Fin.cons p (Fin.cons d a)) ↔
        ∃ x v, E x d ∧ P.f.Realize E (Fin.cons v (Fin.cons x a)) ∧ IsOrderedPair E p x v := by
    simp only [ps, Code.re_bex, re_rowCode, Fin.cons_zero, Fin.cons_succ,
      r₁, Function.comp_def]
    constructor
    · rintro ⟨x, hx, v, hp, hv⟩
      exact ⟨x, v, hx, hv, hp⟩
    · rintro ⟨x, v, hx, hv, hp⟩
      exact ⟨x, hx, v, hp, hv⟩
  refine ⟨h, fun p => ?_⟩
  rw [hh p, hs p]
  constructor
  · exact And.right
  · rintro ⟨x, v, hx, hv, hp⟩
    obtain ⟨q, hq, hqc⟩ := hc x hx
    obtain ⟨w, hqw, hw⟩ := (hpc q x).1 hqc
    obtain ⟨u, hu, huni⟩ := ha x hx
    have e : w = v := (huni w hw).trans (huni v hv).symm
    subst w
    have e := opair_unique kp hqw hp
    exact ⟨e ▸ hq, x, v, hx, hv, hp⟩

end Graphs


section Attempt
variable {M : Type u} {E : M → M → Prop} {n k : ℕ}

def Rel (C : Code n 2) (E : M → M → Prop) (x c : M) : Prop :=
  C.f.Realize E (Fin.cons c (Fin.cons x Fin.elim0))

def Eval (G : Code n (k+3)) (E : M → M → Prop) (a : Fin k → M) (x h v : M) : Prop :=
  G.f.Realize E (Fin.cons v (Fin.cons h (Fin.cons x a)))

def Attempt (G : Code n (k+3)) (C : Code n 2) (E : M → M → Prop)
    (a : Fin k → M) (d f : M) : Prop :=
  IsTransitiveSet E d ∧ ∀ x, E x d → ∃ c h v,
    Rel C E x c ∧ Restr E f c h ∧ Entry E f x v ∧
    (∀ w, Entry E f x w → w = v) ∧ Eval G E a x h v

def value (G : Code n (k+3)) (C : Code n 2) (E : M → M → Prop)
    (a : Fin k → M) (x v : M) : Prop :=
  ∃ d f, E x d ∧ Attempt G C E a d f ∧ Entry E f x v

def clos (C : Code n 2) (x c : Fin l) : Code n l := val C Fin.elim0 x c

@[simp] theorem re_clos (C : Code n 2) (x c : Fin l) (e : Fin l → M) :
    (clos C x c).f.Realize E e ↔ Rel C E (e x) (e c) := by
  have ht : e ∘ (Fin.elim0 : Fin 0 → Fin l) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp only [clos, re_val, ht, Rel]

def stepCode (G : Code n (k+3)) (r : Fin k → Fin l) (x h v : Fin l) : Code n l :=
  G.map (Fin.cons v (Fin.cons h (Fin.cons x r)))

@[simp] theorem re_stepCode (G : Code n (k+3)) (r : Fin k → Fin l)
    (x h v : Fin l) (e : Fin l → M) :
    (stepCode G r x h v).f.Realize E e ↔ Eval G E (e ∘ r) (e x) (e h) (e v) := by
  simp only [stepCode, Code.re_map, comp_cons, Eval]

def attemptCode (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2)
    (r : Fin k → Fin l) (d f : Fin l) : Code n l :=
  ((trans d).up n).conj (.ball d (.ex hn (.ex hn (.ex hn (
    let h := (0 : Fin (l+3)).succ
    let c := (0 : Fin (l+2)).succ.succ
    let x := (0 : Fin (l+1)).succ.succ.succ
    let f' := f.succ.succ.succ.succ
    (clos C x c).conj (((restriction f' c h).up n).conj (((entry f' x 0).up n).conj
      (((uniqueEntry f' x 0).up n).conj
        (stepCode G (fun i => (r i).succ.succ.succ.succ) x h 0)))))))))

@[simp] theorem re_attempt (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2)
    (r : Fin k → Fin l) (d f : Fin l) (e : Fin l → M) :
    (attemptCode hn G C r d f).f.Realize E e ↔ Attempt G C E (e ∘ r) (e d) (e f) := by
  simp only [attemptCode, Attempt, Code.re_up, Code.re_conj, Code.re_ball,
    Code.re_ex, re_trans, re_clos, re_restriction, re_entry, re_uniqueEntry,
    re_stepCode, Fin.cons_zero, Fin.cons_succ, Function.comp_def]

def valueCode (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2)
    (r : Fin k → Fin l) (x v : Fin l) : Code n l :=
  .ex hn (.ex hn ((Code.mem x.succ.succ (0 : Fin (l+1)).succ).conj
    ((attemptCode hn G C (fun i => (r i).succ.succ) (0 : Fin (l+1)).succ 0).conj
      ((entry 0 x.succ.succ v.succ.succ).up n))))

@[simp] theorem re_value (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2)
    (r : Fin k → Fin l) (x v : Fin l) (e : Fin l → M) :
    (valueCode hn G C r x v).f.Realize E e ↔ value G C E (e ∘ r) (e x) (e v) := by
  simp [valueCode, value, Function.comp_def]

def solutionCode (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2) : Code n (k+2) :=
  valueCode hn G C (fun i => i.succ.succ) (0 : Fin (k+1)).succ 0

@[simp] theorem re_solution (hn : 1 ≤ n) (G : Code n (k+3)) (C : Code n 2)
    (a : Fin k → M) (x v : M) :
    (solutionCode hn G C).f.Realize E (Fin.cons v (Fin.cons x a)) ↔ value G C E a x v := by
  simp [solutionCode, Function.comp_def]

def agreement (x d f e g : Fin l) : Formula l :=
  .or (.notMem x d) (.or (.notMem x e) (.all
    (.or (neg (entry f.succ x.succ 0).f) (uniqueEntry g.succ x.succ 0).f)))

@[simp] theorem re_agreement (x d f e g : Fin l) (a : Fin l → M) :
    (agreement x d f e g).Realize E a ↔ E (a x) (a d) → E (a x) (a e) →
      ∀ v w, Entry E (a f) (a x) v → Entry E (a g) (a x) w → w = v := by
  classical
  simp only [agreement, Formula.Realize, realize_neg, re_entry, re_uniqueEntry,
    Fin.cons_zero, Fin.cons_succ, or_iff_not_imp_left, not_not]
  constructor
  · exact fun h hd he v w hv hw => h hd he v hv w hw
  · exact fun h hd he v hv w hw => h hd he v w hv hw

theorem attempt_agree (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    (G : Code n (k+3)) (C : Code n 2) (a : Fin k → M)
    (hG : ∀ x h, ∃! v, Eval G E a x h v)
    (hC : ∀ x, ∃! c, Rel C E x c)
    (hcsub : ∀ x c t, Rel C E x c → IsTransitiveClosure E x t → IsSubset E c t)
    {d f e g : M} (hf : Attempt G C E a d f) (hg : Attempt G C E a e g) :
    ∀ x, E x d → E x e → ∀ v w, Entry E f x v → Entry E g x w → w = v := by
  let i₁ : Fin 5 := 0
  let i₂ : Fin 5 := (0 : Fin 4).succ
  let i₃ : Fin 5 := (0 : Fin 3).succ.succ
  let i₄ : Fin 5 := (0 : Fin 2).succ.succ.succ
  let i₅ : Fin 5 := (0 : Fin 1).succ.succ.succ.succ
  let env : Fin 4 → M := Fin.cons d (Fin.cons f (Fin.cons e (Fin.cons g Fin.elim0)))
  let p := agreement i₁ i₂ i₃ i₄ i₅
  have sem (x : M) : p.Realize E (Fin.cons x env) ↔
      E x d → E x e → ∀ v w, Entry E f x v → Entry E g x w → w = v := by
    simp only [p, env, i₁, i₂, i₃, i₄, i₅, re_agreement, Fin.cons_zero, Fin.cons_succ]
  have h : ∀ x, p.Realize E (Fin.cons x env) := by
    apply strongInduct kp hn p env
    intro x t ht ih
    apply (sem x).2
    intro hxd hxe v w hv hw
    obtain ⟨c, h, v₀, hc, hh, hv₀, hvu, hStep⟩ := hf.2 x hxd
    obtain ⟨c', h', w₀, hc', hh', hw₀, hwu, hStep'⟩ := hg.2 x hxe
    obtain ⟨c₀, -, hu⟩ := hC x
    have ec : c' = c := (hu c' hc').trans (hu c hc).symm
    subst c'
    have ht₁ := ht.2.2 d (hf.1 x hxd) hf.1
    have ht₂ := ht.2.2 e (hg.1 x hxe) hg.1
    have hc₀ := hcsub x c t hc ht
    have eqRestr : ∀ z, E z c → ∀ u, Entry E f z u ↔ Entry E g z u := by
      intro z hz u
      have hzt := hc₀ z hz
      have hzd := ht₁ z hzt
      have hze := ht₂ z hzt
      have agree := (sem z).1 (ih z hzt) hzd hze
      obtain ⟨-, -, u₁, -, -, hu₁, -, -⟩ := hf.2 z hzd
      obtain ⟨-, -, u₂, -, -, hu₂, -, -⟩ := hg.2 z hze
      exact ⟨fun h => agree u u₂ h hu₂ ▸ hu₂, fun h => (agree u₁ u hu₁ h).symm ▸ hu₁⟩
    have hhg := restrict_congr kp hh eqRestr
    have eh : h' = h := kp.extensionality h' h fun z => (hh' z).trans (hhg z).symm
    subst h'
    obtain ⟨u, -, hgu⟩ := hG x h
    exact (hwu w hw).trans ((hgu w₀ hStep').trans ((hgu v₀ hStep).symm.trans (hvu v hv).symm))
  exact fun x => (sem x).1 (h x)

theorem value_agree (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    (G : Code n (k+3)) (C : Code n 2) (a : Fin k → M)
    (hG : ∀ x h, ∃! v, Eval G E a x h v)
    (hC : ∀ x, ∃! c, Rel C E x c)
    (hcsub : ∀ x c t, Rel C E x c → IsTransitiveClosure E x t → IsSubset E c t)
    {x v w : M} (hv : value G C E a x v) (hw : value G C E a x w) : w = v := by
  obtain ⟨d, f, hd, ha, hv⟩ := hv
  obtain ⟨e, g, he, hb, hw⟩ := hw
  exact attempt_agree kp hn G C a hG hC hcsub ha hb x hd he v w hv hw

end Attempt


section Recursion
variable {M : Type u} {E : M → M → Prop} {n k : ℕ}

theorem attempt_entry (G : Code n (k+3)) (C : Code n 2) (a : Fin k → M)
    (unique : ∀ {x v w}, value G C E a x v → value G C E a x w → w = v)
    {d f x : M} (hf : Attempt G C E a d f) (hx : E x d) (v : M) :
    Entry E f x v ↔ value G C E a x v := by
  refine ⟨fun hv => ⟨d, f, hx, hf, hv⟩, fun hv => ?_⟩
  obtain ⟨-, -, w, -, -, hw, -, -⟩ := hf.2 x hx
  have e := unique hv ⟨d, f, hx, hf, hw⟩
  exact e ▸ hw

theorem value_exists (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    (G : Code n (k+3)) (C : Code n 2) (a : Fin k → M)
    (hG : ∀ x h, ∃! v, Eval G E a x h v)
    (hC : ∀ x, ∃! c, Rel C E x c)
    (hcsub : ∀ x c t, Rel C E x c → IsTransitiveClosure E x t → IsSubset E c t) :
    ∀ x, ∃ v, value G C E a x v := by
  classical
  let F := solutionCode hn G C
  let p : Formula (k+1) := .ex F.f
  have sem (x : M) : p.Realize E (Fin.cons x a) ↔ ∃ v, value G C E a x v := by
    simp only [p, F, Formula.Realize, re_solution]
  have uniq : ∀ {x v w}, value G C E a x v → value G C E a x w → w = v :=
    fun {_ _ _} => value_agree kp hn G C a hG hC hcsub
  have ind : ∀ x, p.Realize E (Fin.cons x a) := by
    apply strongInduct kp hn p a
    intro x t ht ih
    apply (sem x).2
    by_cases hxt : E x t
    · exact (sem x).1 (ih x hxt)
    have prior (z : M) (hz : E z t) : ∃! v, F.f.Realize E (Fin.cons v (Fin.cons z a)) := by
      obtain ⟨w, hw⟩ := (sem z).1 (ih z hz)
      exact ⟨w, (re_solution hn G C a z w).2 hw, fun v hv =>
        uniq hw ((re_solution hn G C a z v).1 hv)⟩
    -- Agreement gives a graph on the entire closure, to which we add the new row.
    obtain ⟨g, hg⟩ := graphOn kp hn F a t prior
    have hist : IsHistory E (value G C E a) t g :=
      history_congr hg (fun z _ v => re_solution hn G C a z v)
    obtain ⟨c, hc, -⟩ := hC x
    obtain ⟨h, hh⟩ := restrict_exists kp g c
    obtain ⟨v, hv, -⟩ := hG x h
    obtain ⟨q, hq⟩ := opair_exists kp x v
    obtain ⟨f, hf⟩ := insert kp g q
    obtain ⟨d, hd⟩ := insert kp t x
    have old {z : M} (hz : E z t) (w : M) : Entry E f z w ↔ Entry E g z w := by
      rw [entry_insert hf hq]
      have hne : z ≠ x := fun e => hxt (e ▸ hz)
      simp [hne]
    have fresh (w : M) : Entry E f x w ↔ w = v := by
      rw [entry_insert hf hq]
      have hn : ¬ Entry E g x w := fun h => hxt (entry_of_history hist h).1
      simp [hn]
    have htr : IsTransitiveSet E d := by
      intro z hz w hw
      apply (hd w).2
      left
      rcases (hd z).1 hz with hz | rfl
      · exact ht.2.1 z hz w hw
      · exact ht.1 w hw
    have ha : Attempt G C E a d f := by
      refine ⟨htr, fun z hz => ?_⟩
      rcases (hd z).1 hz with hz | hzx
      · obtain ⟨u, d₀, f₀, hzd, ha₀, hu⟩ := (sem z).1 (ih z hz)
        obtain ⟨c₀, h₀, w, hc₀, hh₀, hw, hwu, hs⟩ := ha₀.2 z hzd
        obtain ⟨tz, htz⟩ := closure_exists kp hn z
        have hs₀ := hcsub z c₀ tz hc₀ htz
        have hst := htz.2.2 t (ht.2.1 z hz) ht.2.1
        have hsd := htz.2.2 d₀ (ha₀.1 z hzd) ha₀.1
        have cmp : ∀ b, E b c₀ → ∀ v, Entry E f₀ b v ↔ Entry E f b v := by
          intro b hb v
          have hbt := hst b (hs₀ b hb)
          have hbd := hsd b (hs₀ b hb)
          exact (attempt_entry G C a uniq ha₀ hbd v).trans
            ((entry_history kp hist hbt).symm.trans (old hbt v).symm)
        have hwv : value G C E a z w := ⟨d₀, f₀, hzd, ha₀, hw⟩
        have he (v : M) := (old hz v).trans (entry_history kp hist hz)
        exact ⟨c₀, h₀, w, hc₀, restrict_congr kp hh₀ cmp, (he w).2 hwv,
          fun v hv => uniq hwv ((he v).1 hv), hs⟩
      · subst z
        have hhf := restrict_congr kp hh
          (fun z hz w => (old (hcsub x c t hc ht z hz) w).symm)
        exact ⟨c, h, v, hc, hhf, (fresh v).2 rfl, fun w => (fresh w).1, hv⟩
    exact ⟨v, d, f, (hd x).2 (.inr rfl), ha, (fresh v).2 rfl⟩
  exact fun x => (sem x).1 (ind x)

theorem recursion (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    (G : Code n (k+3)) (C : Code n 2) (a : Fin k → M)
    (hG : ∀ x h, ∃! v, Eval G E a x h v)
    (hC : ∀ x, ∃! c, Rel C E x c)
    (hcsub : ∀ x c t, Rel C E x c → IsTransitiveClosure E x t → IsSubset E c t)
    (x : M) :
    (∃! v, value G C E a x v) ∧
      ∃ c h, Rel C E x c ∧ IsHistory E (value G C E a) c h ∧
        ∀ v, value G C E a x v ↔ Eval G E a x h v := by
  have uniq : ∀ {x v w}, value G C E a x v → value G C E a x w → w = v :=
    fun {_ _ _} => value_agree kp hn G C a hG hC hcsub
  obtain ⟨v, d, f, hxd, ha, hv⟩ := value_exists kp hn G C a hG hC hcsub x
  obtain ⟨c, h, w, hc, hh, hw, -, hs⟩ := ha.2 x hxd
  obtain ⟨t, ht⟩ := closure_exists kp hn x
  have hsub := ht.2.2 d (ha.1 x hxd) ha.1
  have hcs := hcsub x c t hc ht
  have hhist := history_congr ((restrict_iff kp).1 hh)
    (fun z hz u => attempt_entry G C a uniq ha (hsub z (hcs z hz)) u)
  have hwv : value G C E a x w := ⟨d, f, hxd, ha, hw⟩
  obtain ⟨w₀, -, hwu⟩ := hG x h
  refine ⟨⟨w, hwv, fun u => uniq hwv⟩, c, h, hc, hhist, fun u => ?_⟩
  exact ⟨fun hu => (uniq hwv hu).symm ▸ hs, fun hu =>
    ((hwu u hu).trans (hwu w hs).symm).symm ▸ hwv⟩

end Recursion


def directCode (n : ℕ) : Code n 2 := .eq 0 (0 : Fin 1).succ

@[simp] theorem re_direct {M : Type u} {E : M → M → Prop} (x c : M) :
    Rel (directCode n) E x c ↔ c = x := by
  simp [Rel, directCode]

def spanCode (x h z : Fin k) : Code 0 k :=
  (Code.mem z x).disj (.bex h (.bex 0 (.bex 0 (.mem z.succ.succ.succ 0))))

def closureStep (x h v : Fin k) : Code 0 k :=
  (Code.ball v (spanCode x.succ h.succ 0)).conj
    ((Code.ball x (.mem 0 v.succ)).conj
      (.ball h (.ball 0 (.ball 0 (.ball 0 (.mem 0 v.succ.succ.succ.succ))))))

-- For an immediate-member history, three unions expose the members of the
-- keys and values. The members of the keys already lie in the closure.
def closureG (n : ℕ) : Code n 3 :=
  (closureStep (0 : Fin 1).succ.succ (0 : Fin 2).succ 0).up n

section DefineClosure
variable {M : Type u} {E : M → M → Prop} {n : ℕ}

@[simp] theorem re_closureStep (x h v : Fin k) (a : Fin k → M) :
    (closureStep x h v).f.Realize E a ↔
      ∀ z, E z (a v) ↔ E z (a x) ∨
        ∃ p q b, E p (a h) ∧ E q p ∧ E b q ∧ E z b := by
  simp only [closureStep, spanCode, Code.re_conj, Code.re_ball, Code.re_disj, Code.re_mem,
    Code.re_bex, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ z
    constructor
    · intro hz
      rcases h₁ z hz with hx | ⟨p, hp, q, hq, b, hb, hzb⟩
      · exact .inl hx
      · exact .inr ⟨p, q, b, hp, hq, hb, hzb⟩
    · rintro (hx | ⟨p, q, b, hp, hq, hb, hzb⟩)
      · exact h₂ z hx
      · exact h₃ p hp q hq b hb z hzb
  · intro H
    refine ⟨?_, fun z hz => (H z).2 (.inl hz), fun p hp q hq b hb z hz =>
      (H z).2 (.inr ⟨p, q, b, hp, hq, hb, hz⟩)⟩
    intro z hz
    rcases (H z).1 hz with hx | ⟨p, q, b, hp, hq, hb, hzb⟩
    · exact .inl hx
    · exact .inr ⟨p, hp, q, hq, b, hb, hzb⟩

theorem closureG_sem (x h v : M) :
    Eval (closureG n) E Fin.elim0 x h v ↔ ∀ z, E z v ↔ E z x ∨
      ∃ p q b, E p h ∧ E q p ∧ E b q ∧ E z b := by
  simp only [Eval, closureG, Code.re_up, re_closureStep, Fin.cons_zero, Fin.cons_succ]

theorem closureG_total (kp : IsSigmaKP E n) (x h : M) :
    ∃! v, Eval (closureG n) E Fin.elim0 x h v := by
  obtain ⟨s₁, h₁⟩ := kp.unionSet h
  obtain ⟨s₂, h₂⟩ := kp.unionSet s₁
  obtain ⟨s₃, h₃⟩ := kp.unionSet s₂
  obtain ⟨v, hv⟩ := join kp x s₃
  have sem : ∀ z, E z v ↔ E z x ∨ ∃ p q b, E p h ∧ E q p ∧ E b q ∧ E z b := by
    intro z
    simp only [hv, h₃, h₂, h₁]
    constructor
    · rintro (hx | ⟨b, ⟨q, ⟨p, hp, hq⟩, hb⟩, hz⟩)
      · exact .inl hx
      · exact .inr ⟨p, q, b, hp, hq, hb, hz⟩
    · rintro (hx | ⟨p, q, b, hp, hq, hb, hz⟩)
      · exact .inl hx
      · exact .inr ⟨b, ⟨q, ⟨p, hp, hq⟩, hb⟩, hz⟩
  exact ⟨v, (closureG_sem x h v).2 sem, fun w hw =>
    kp.extensionality w v fun z => ((closureG_sem x h w).1 hw z).trans (sem z).symm⟩

theorem directC_total (x : M) : ∃! c, Rel (directCode n) E x c :=
  ⟨x, (re_direct x x).2 rfl, fun c hc => (re_direct x c).1 hc⟩

theorem directC_sub (x c t : M) (hc : Rel (directCode n) E x c)
    (ht : IsTransitiveClosure E x t) : IsSubset E c t := (re_direct x c).1 hc ▸ ht.1

theorem closure_step_correct (kp : IsSigmaKP E n) (hn : 1 ≤ n)
    {F : M → M → Prop} {x h out : M} (hh : IsHistory E F x h)
    (haveF : ∀ y, E y x → ∃ v, F y v)
    (prior : ∀ y, E y x → ∀ d, F y d → IsTransitiveClosure E y d)
    (hout : Eval (closureG n) E Fin.elim0 x h out) : IsTransitiveClosure E x out := by
  obtain ⟨t, ht⟩ := closure_exists kp hn x
  have eq : out = t := by
    apply kp.extensionality out t
    intro z
    rw [(closureG_sem x h out).1 hout z]
    constructor
    · rintro (hz | ⟨p, q, b, hp, hq, hb, hz⟩)
      · exact ht.1 z hz
      · obtain ⟨y, d, hy, hd, hop⟩ := (hh p).1 hp
        rcases (opair_components hop).1 ⟨q, hq, hb⟩ with eq | eq
        · exact ht.2.1 y (ht.1 y hy) z (eq ▸ hz)
        · exact (prior y hy d hd).2.2 t (ht.2.1 y (ht.1 y hy)) ht.2.1 z (eq ▸ hz)
    · intro hz
      rcases (closure_decompose kp hn ht).1 hz with hz | ⟨y, d, hy, hd, hz⟩
      · exact .inl hz
      · obtain ⟨w, hw⟩ := haveF y hy
        have ew := closure_unique kp (prior y hy w hw) hd
        subst w
        obtain ⟨p, hp⟩ := opair_exists kp y d
        obtain ⟨q, hq, hdq⟩ := opair_value hp
        exact .inr ⟨p, q, d, (hh p).2 ⟨y, d, hy, hw, hp⟩, hq, hdq, hz⟩
  exact eq.symm ▸ ht

def notClosure (hn : 1 ≤ n) (x d : Fin k) : Code n k :=
  (((coverCode x d).neg0).up n).disj
    (.ex hn (((coverCode x.succ 0).conj ((sub d.succ 0).neg0)).up n))

@[simp] theorem re_notClosure (hn : 1 ≤ n) (x d : Fin k) (a : Fin k → M) :
    (notClosure hn x d).f.Realize E a ↔ ¬ IsTransitiveClosure E (a x) (a d) := by
  classical
  simp only [notClosure, Code.re_up, Code.re_disj, Code.re_neg0, Code.re_ex, Code.re_conj,
    re_cover, re_sub, Fin.cons_zero, Fin.cons_succ, Cover, IsTransitiveClosure,
    not_and_or, not_forall]
  tauto

def closureCode (hn : 1 ≤ n) : Code n 2 :=
  solutionCode hn (closureG n) (directCode n)

theorem closureCode_iff (kp : IsSigmaKP E n) (hn : 1 ≤ n) (x d : M) :
    Rel (closureCode hn) E x d ↔ IsTransitiveClosure E x d := by
  let F := value (closureG n) (directCode n) E Fin.elim0
  have HR (x : M) := recursion kp hn (closureG n) (directCode n) Fin.elim0
    (closureG_total kp) directC_total directC_sub x
  have hval (x d : M) : Rel (closureCode hn) E x d ↔ F x d :=
    re_solution hn _ _ _ _ _
  let p : Formula 1 := .all (.or (neg (clos (closureCode hn) (0 : Fin 1).succ 0).f)
    (neg (notClosure hn (0 : Fin 1).succ 0).f))
  have sem (x : M) : p.Realize E (Fin.cons x Fin.elim0) ↔
      ∀ d, F x d → IsTransitiveClosure E x d := by
    classical
    simp only [p, Formula.Realize, realize_neg, re_clos, re_notClosure,
      Fin.cons_zero, Fin.cons_succ, not_not, or_iff_not_imp_left, hval]
  have Hall : ∀ x d, F x d → IsTransitiveClosure E x d := by
    suffices H : ∀ x, p.Realize E (Fin.cons x Fin.elim0) from
      fun x => (sem x).1 (H x)
    apply kp.inductionSchema 0 p Fin.elim0
    intro x ih
    apply (sem x).2
    intro d hd
    obtain ⟨-, c, h, hc, hh, he⟩ := HR x
    have eq := (re_direct x c).1 hc
    subst c
    exact closure_step_correct kp hn hh
      (fun y hy => (HR y).1.exists) (fun y hy => (sem y).1 (ih y hy)) ((he d).1 hd)
  rw [hval]
  refine ⟨Hall x d, fun hd => ?_⟩
  obtain ⟨w, hw, -⟩ := (HR x).1
  have e := closure_unique kp (Hall x w hw) hd
  exact e ▸ hw

end DefineClosure


theorem setsSupported {n : ℕ} (hn : 1 ≤ n) : SupportsRecursion.{u} n .sets := by
  intro k g hg
  let G : Code n (k+3) := ⟨g, hg⟩
  let C := closureCode hn
  let F := solutionCode hn G C
  refine ⟨F.f, F.cert, ?_⟩
  intro M E kp hG a x _
  have stepTotal (z h : M) : ∃! v, Eval G E a z h v := hG a z trivial h
  have closureTotal (z : M) : ∃! c, Rel C E z c := by
    obtain ⟨t, ht⟩ := closure_exists kp hn z
    exact ⟨t, (closureCode_iff kp hn z t).2 ht, fun c hc =>
      closure_unique kp ((closureCode_iff kp hn z c).1 hc) ht⟩
  have closureSub (z c t : M) (hc : Rel C E z c) (ht : IsTransitiveClosure E z t) :
      IsSubset E c t := by
    have e := closure_unique kp ((closureCode_iff kp hn z c).1 hc) ht
    exact e.symm ▸ fun _ h => h
  obtain ⟨hu, d, h, hd, hh, he⟩ := recursion kp hn G C a stepTotal closureTotal closureSub x
  refine ⟨?_, d, h, (closureCode_iff kp hn x d).1 hd, ?_, ?_⟩
  · simpa only [F, re_solution] using hu
  · exact history_congr hh (fun z _ v => (re_solution hn G C a z v).symm)
  · intro v
    exact (re_solution hn G C a x v).trans (he v)

-- Extend an ordinal step by returning the stage at each nonordinal input.
def extendStep (G : Code n (k+3)) : Code n (k+3) :=
  let stage := (0 : Fin (k+1)).succ.succ
  (((ord stage).up n).conj G).disj
    ((((ord stage).neg0).up n).conj (.eq 0 stage))

theorem extendStep_sem {M : Type u} {E : M → M → Prop} (G : Code n (k+3))
    (a : Fin k → M) (x h v : M) :
    Eval (extendStep G) E a x h v ↔
      (IsOrdinal E x ∧ Eval G E a x h v) ∨ (¬ IsOrdinal E x ∧ v = x) := by
  simp only [Eval, extendStep, Code.re_disj, Code.re_conj, Code.re_up,
    Code.re_neg0, re_ord, Code.re_eq, Fin.cons_zero, Fin.cons_succ]

theorem ordinalsSupported {n : ℕ} (hn : 1 ≤ n) : SupportsRecursion.{u} n .ordinals := by
  classical
  intro k g hg
  let G : Code n (k+3) := ⟨g, hg⟩
  let G' := extendStep G
  obtain ⟨F, hF, hrec⟩ := setsSupported hn k G'.f G'.cert
  refine ⟨F, hF, ?_⟩
  intro M E kp hG a x hx
  change IsOrdinal E x at hx
  have total (b : Fin k → M) (z : M) (_ : IsStage E .sets z) (h : M) :
      ∃! v, Eval G' E b z h v := by
    by_cases hz : IsOrdinal E z
    · obtain ⟨v, hv, hu⟩ := hG b z hz h
      refine ⟨v, (extendStep_sem G b z h v).2 (.inl ⟨hz, hv⟩), ?_⟩
      intro w hw
      rcases (extendStep_sem G b z h w).1 hw with hw | hw
      · exact hu w hw.2
      · exact (hw.1 hz).elim
    · refine ⟨z, (extendStep_sem G b z h z).2 (.inr ⟨hz, rfl⟩), ?_⟩
      intro w hw
      rcases (extendStep_sem G b z h w).1 hw with hw | hw
      · exact (hz hw.1).elim
      · exact hw.2
  obtain ⟨hu, d, h, hd, hh, he⟩ := hrec M E kp total a x trivial
  have ht : IsTransitiveClosure E x x := ⟨fun _ h => h, hx.1, fun _ hs _ => hs⟩
  have e := closure_unique kp hd ht
  subst d
  refine ⟨hu, x, h, rfl, hh, fun v => (he v).trans ?_⟩
  change Eval G' E a x h v ↔ Eval G E a x h v
  rw [extendStep_sem]
  simp [hx]

end Worker
end OMA.S_mo_190488

theorem OMA.solution : type_of% @OMA.S_mo_190488.main := by
  intro n hn
  exact ⟨OMA.S_mo_190488.Worker.setsSupported hn, OMA.S_mo_190488.Worker.ordinalsSupported hn⟩
