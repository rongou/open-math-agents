import OMAStatements.S_mo_242644

/- Crux. For every S : Sets satisfying ZF and ACC, every K : Iteration S
satisfying kanoveiShelah, every n,l ∈ S.omega, every T : S.V with
∀ i ∈ S.succ l, K.formulaStep n T i, every α ∈ K.last, every i ∈ S.succ l,
every t ∈ K.tuples (S.succ α) n and every p : S.V with K.represents α n t p,
Iteration.records T i (S.succ α) t ↔
  S.large (S.indices K.A) K.D (fun x => Iteration.records T i α (S.app p x)).
The invariant concerns all assignments and all representatives at once. -/

open OMA.S_mo_242644 OMA.S_mo_242644.Iteration
namespace Transfer

variable {S : Sets}

/- Index free variables by naturals. Reindexing by any finite environment gives
a term or a definable formula in the language used by the two ZF schemes. -/
def DT (t : (ℕ → S.V) → S.V) : Prop :=
  ∀ (n : ℕ) (w : ℕ → Fin n), S.Term n fun v => t (v ∘ w)
def DP (p : (ℕ → S.V) → Prop) : Prop :=
  ∀ (n : ℕ) (w : ℕ → Fin n), S.Definable fun v => p (v ∘ w)

theorem dv (i : ℕ) : DT (S := S) fun v => v i :=
  fun _ w => .var (w i)

theorem dc (x : S.V) : DT (S := S) fun _ => x :=
  fun _ _ => .param x

variable {a b : (ℕ → S.V) → S.V} {p q : (ℕ → S.V) → Prop}

theorem da (h : DT a) (k : DT b) : DT fun v => S.app (a v) (b v) :=
  fun _ w => .app (h _ w) (k _ w)
theorem dpa (h : DT a) (k : DT b) : DT fun v => S.pair (a v) (b v) :=
  fun _ w => .pair (h _ w) (k _ w)
theorem dma (h : DT a) (k : DT b) : DT fun v => S.maps (a v) (b v) :=
  fun _ w => .maps (h _ w) (k _ w)
theorem ds (h : DT a) : DT fun v => S.succ (a v) :=
  fun _ w => .succ (h _ w)
theorem dpow (h : DT a) : DT fun v => S.power (a v) :=
  fun _ w => .power (h _ w)
theorem dm (h : DT a) (k : DT b) : DP fun v => a v ∈ b v :=
  fun _ w => .mem (h _ w) (k _ w)
theorem de (h : DT a) (k : DT b) : DP fun v => a v = b v :=
  fun _ w => .eq (h _ w) (k _ w)
theorem dn (h : DP p) : DP fun v => ¬p v :=
  fun _ w => .neg (h _ w)
theorem dand (h : DP p) (k : DP q) : DP fun v => p v ∧ q v :=
  fun _ w => .conj (h _ w) (k _ w)
theorem dimp (h : DP p) (k : DP q) : DP fun v => p v → q v := by
  simpa only [not_and, not_not] using dn (dand h (dn k))
theorem dor (h : DP p) (k : DP q) : DP fun v => p v ∨ q v := by
  simpa only [imp_iff_not_or, not_not] using dimp (dn h) k
theorem diff (h : DP p) (k : DP q) : DP fun v => p v ↔ q v := by
  simpa only [← iff_iff_implies_and_implies] using dand (dimp h k) (dimp k h)

def tl (v : ℕ → S.V) := fun i : ℕ => v (i+1)
theorem dex {r : (ℕ → S.V) → S.V → Prop}
    (h : DP fun v => r (tl v) (v 0)) : DP fun v => ∃ x, r v x := by
  intro n w
  have H := Sets.Definable.ex (n := n) (h _ (fun i => Nat.casesOn i (0 : Fin (n+1)) (fun j => (w j).succ)))
  convert H using 1
  funext v
  apply propext
  apply exists_congr
  intro x
  change r (v ∘ w) x ↔ r _ x
  suffices v ∘ w = tl (Matrix.vecCons x v ∘ (fun i => Nat.casesOn i (0 : Fin (n+1)) (fun j => (w j).succ))) by rw [this]
  funext i
  change v (w i) = Matrix.vecCons x v (w i).succ
  simp
theorem dall {r : (ℕ → S.V) → S.V → Prop}
    (h : DP fun v => r (tl v) (v 0)) : DP fun v => ∀ x, r v x := by
  simpa only [not_exists, not_not] using dn (dex (r := fun v x => ¬ r v x) (dn h))

theorem shift (h : DT a) : DT fun v => a (tl v) :=
  fun n w => h n (fun i => w (i+1))

def D1 (R : S.V → Prop) := ∀ {t}, DT t → DP fun v => R (t v)
def D2 (R : S.V → S.V → Prop) := ∀ {s t}, DT s → DT t → DP fun v => R (s v) (t v)

variable {x y z u v f g A B C : S.V} (Z : S.ZF)
include Z

/- Internal separation, replacement, and construction of function graphs. -/
theorem sep (A : S.V) (P : S.V → Prop)
    (h : DP fun v => P (v 0)) : ∃ B : S.V, ∀ x, x ∈ B ↔ x ∈ A ∧ P x :=
  Z.separation A (fun v => P (v 0)) (h _ (fun _ => (0 : Fin 1)))

theorem repl (A : S.V) (P : S.V → S.V → Prop)
    (h : DP fun v => P (v 0) (v 1)) (e : ∀ x ∈ A, ∃! y, P x y) :
    ∃ B : S.V, ∀ y, y ∈ B ↔ ∃ x ∈ A, P x y :=
  Z.replacement A (fun v => P (v 0) (v 1)) (h _ (fun i => if i = 0 then (0 : Fin 2) else 1)) e

theorem pairEq (h : S.pair x y = S.pair u v) : x = u ∧ y = v := by
  unfold Sets.pair at h
  have e : ∀ a b c d : S.V, S.upair a b = S.upair c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d eq
    have t : ∀ j, j = a ∨ j = b ↔ j = c ∨ j = d := fun j => by
      rw [← Z.pairing, ← Z.pairing, eq]
    have := t a
    have := t b
    have := t c
    have := t d
    grind
  rcases e _ _ _ _ h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    have h₃ := e _ _ _ _ h₁ <;> have h₄ := e _ _ _ _ h₂ <;> grind

theorem evalOf (h : S.value f x y) : S.app f x = y := by
  rcases Z.evaluation f x with e|e
  · exact (h _).mp ((e _).mpr rfl)
  · exact (e.1 ⟨_,h⟩).elim

theorem val (hf : f ∈ S.maps A B) (hx : x ∈ A) : S.app f x ∈ B :=
  ((Z.functions _ _ _).mp hf).2 x hx

theorem graph (hf : f ∈ S.maps A B) :
    S.pair x y ∈ f ↔ x ∈ A ∧ y = S.app f x := by
  rw [((Z.functions _ _ _).mp hf).1]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨rfl,rfl⟩ := pairEq Z e
    exact ⟨hz,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨_,hx,rfl⟩

theorem mapExt (hf : f ∈ S.maps A B) (hg : g ∈ S.maps A C)
    (h : ∀ x ∈ A, S.app f x = S.app g x) : f = g := by
  apply Z.ext
  intro p
  rw [((Z.functions _ _ _).mp hf).1, ((Z.functions _ _ _).mp hg).1]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

theorem build (A B : S.V) (P : S.V → S.V → Prop) (d : D2 P)
    (h : ∀ x ∈ A, ∃! y, y ∈ B ∧ P x y) :
    ∃ f ∈ S.maps A B, ∀ x ∈ A, P x (S.app f x) := by
  obtain ⟨f,hf⟩ := repl Z A (fun x p => ∃ y ∈ B, P x y ∧ p = S.pair x y)
    (dex (dand (dm (dv 0) (dc B)) (dand (d (dv 1) (dv 0)) (de (dv 2) (dpa (dv 1) (dv 0)))))) (by
      intro x hx
      obtain ⟨y,⟨hy,py⟩,ey⟩ := h x hx
      refine ⟨_, ⟨y,hy,py,rfl⟩, ?_⟩
      rintro p ⟨z,hz,pz,rfl⟩
      rw [ey z ⟨hz,pz⟩])
  have e : ∀ x ∈ A, S.app f x ∈ B ∧ P x (S.app f x) := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := h x hx
    suffices S.app f x = y by rw [this]; exact hy
    apply evalOf Z
    intro z
    rw [hf]
    constructor
    · rintro ⟨x',_,z',hz',pz',eq⟩
      obtain ⟨rfl,rfl⟩ := pairEq Z eq
      exact ey _ ⟨hz',pz'⟩
    · rintro rfl
      exact ⟨_,hx,_,hy.1,hy.2,rfl⟩
  refine ⟨f, (Z.functions _ _ _).mpr ⟨?_, fun x hx => (e x hx).1⟩, fun x hx => (e x hx).2⟩
  intro p
  rw [hf]
  refine exists_congr fun x => and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨y,hy,py,rfl⟩
    rw [(h x hx).unique ⟨hy,py⟩ (e x hx)]
  · exact fun eq => ⟨_,(e x hx).1,(e x hx).2,eq⟩

theorem subPower (h : x ∈ S.power A) : S.sub x A := (Z.powers _ _).mp h
theorem reflPow (x : S.V) : x ∈ S.power x := (Z.powers _ _).mpr fun _ h => h
theorem emptySub (x : S.V) : S.sub S.zero x := fun a h => (Z.empty a h).elim
theorem selfSucc (x : S.V) : x ∈ S.succ x := (Z.successor _ _).mpr (.inr rfl)
theorem intoSucc (h : x ∈ y) : x ∈ S.succ y := (Z.successor _ _).mpr (.inl h)

theorem noSelf (x : S.V) : x ∉ x := by
  intro h
  obtain ⟨b,hb,hb'⟩ := Z.foundation (S.upair x x) (by
    intro e
    exact Z.empty x (e ▸ (Z.pairing x x x).mpr (.inl rfl)))
  have : b = x := ((Z.pairing _ _ _).mp hb).elim id id
  subst b
  exact hb' x h hb

/- A counterexample set has a membership-minimal element by foundation.
All inductions below use this or the minimality clause for omega. -/
theorem inductionOn (A : S.V) (tr : ∀ a ∈ A, S.sub a A) (P : S.V → Prop)
    (d : DP fun v => P (v 0)) (step : ∀ a ∈ A, (∀ b ∈ a, P b) → P a) :
    ∀ a ∈ A, P a := by
  obtain ⟨B,hB⟩ := sep Z A (fun a => ¬P a) (dn d)
  intro a ha
  by_contra h
  obtain ⟨b,hb,e⟩ := Z.foundation B (by
    intro eq
    exact Z.empty a (eq ▸ (hB a).mpr ⟨ha,h⟩))
  obtain ⟨hb',hn⟩ := (hB b).mp hb
  apply hn (step b hb' ?_)
  intro c hc
  by_contra h'
  exact e c hc ((hB _).mpr ⟨tr b hb' c hc,h'⟩)

theorem natInd (P : S.V → Prop) (d : DP fun v => P (v 0)) (hz : P S.zero)
    (hs : ∀ n ∈ S.omega, P n → P (S.succ n)) : ∀ n ∈ S.omega, P n := by
  obtain ⟨A,hA⟩ := sep Z S.omega P d
  have ha : S.inductiveSet A := by
    refine ⟨(hA _).mpr ⟨Z.infinity.1.1,hz⟩,fun a h => ?_⟩
    obtain ⟨ha,hp⟩ := (hA _).mp h
    exact (hA _).mpr ⟨Z.infinity.1.2 _ ha, hs a ha hp⟩
  exact fun n hn => ((hA _).mp (Z.infinity.2 A ha n hn)).2

theorem natSub : ∀ n ∈ S.omega, S.sub n S.omega := by
  apply natInd Z (fun n => S.sub n S.omega) _ (emptySub Z _)
  · intro n hn ih x hx
    exact ((Z.successor _ _).mp hx).elim (ih x) (fun e => e.symm ▸ hn)
  · unfold Sets.sub
    repeat' first | apply dall | apply dimp | apply dm | apply dv | apply dc

theorem natTrans : ∀ n ∈ S.omega, ∀ m ∈ n, S.sub m n := by
  apply natInd Z (fun n => ∀ m ∈ n, S.sub m n)
  · unfold Sets.sub
    repeat' first | apply dall | apply dimp | apply dm | apply dv | apply dc
  · exact fun m h => (Z.empty m h).elim
  · intro n hn ih m hm x hx
    apply intoSucc Z
    rcases (Z.successor _ _).mp hm with h|rfl
    · exact ih m h x hx
    · exact hx

theorem idMap (A : S.V) : ∃ f ∈ S.maps A A, ∀ x ∈ A, S.app f x = x := by
  apply build Z A A (fun x y => y = x) (fun hx hy => de hy hx)
  exact fun x hx => ⟨x,⟨hx,rfl⟩,fun y h => h.2⟩

theorem constMap (A : S.V) (hx : x ∈ B) :
    ∃ f ∈ S.maps A B, ∀ i ∈ A, S.app f i = x := by
  apply build Z A B (fun _ y => y = x) (fun _ hy => de hy (dc x))
  exact fun _ _ => ⟨x,⟨hx,rfl⟩,fun y h => h.2⟩

theorem restrictMap (hf : f ∈ S.maps A B) (h : S.sub C A) :
    ∃ g ∈ S.maps C B, ∀ i ∈ C, S.app g i = S.app f i := by
  apply build Z C B (fun i y => y = S.app f i) (fun hi hy => de hy (da (dc f) hi))
  exact fun i hi => ⟨_,⟨val Z hf (h i hi),rfl⟩,fun _ e => e.2⟩

theorem countSub (h : S.sub A S.omega) : S.countable A := by
  obtain ⟨f,hf,ef⟩ := idMap Z S.omega
  obtain ⟨g,hg,eg⟩ := restrictMap Z hf h
  refine ⟨g,hg,fun x hx y hy e => ?_⟩
  rwa [eg x hx, eg y hy, ef _ (h x hx), ef _ (h y hy)] at e

theorem relation (A B : S.V) (P : S.V → S.V → Prop) (d : D2 P) :
    ∃ R : S.V, ∀ x ∈ A, ∀ y ∈ B, S.pair x y ∈ R ↔ P x y := by
  let M := S.unions (S.upair A B)
  obtain ⟨R,hR⟩ := sep Z (S.power (S.power M))
    (fun p => ∃ x y, p = S.pair x y ∧ P x y)
    (by repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | apply d)
  refine ⟨R,fun x hx y hy => ?_⟩
  rw [hR]
  constructor
  · rintro ⟨_,u,v,e,h⟩
    obtain ⟨rfl,rfl⟩ := pairEq Z e
    exact h
  · intro h
    refine ⟨(Z.powers _ _).mpr ?_,x,y,rfl,h⟩
    have h₁ : x ∈ M := (Z.union _ _).mpr ⟨A,(Z.pairing _ _ _).mpr (.inl rfl),hx⟩
    have h₂ : y ∈ M := (Z.union _ _).mpr ⟨B,(Z.pairing _ _ _).mpr (.inr rfl),hy⟩
    intro t ht
    apply (Z.powers _ _).mpr
    intro a ha
    rcases (Z.pairing _ _ _).mp ht with rfl|rfl <;>
      rcases (Z.pairing _ _ _).mp ha with rfl|rfl <;> assumption

theorem chooseMap (H : S.ACC) (A B : S.V) (ha : S.sub A S.omega)
    (P : S.V → S.V → Prop) (d : D2 P) (h : ∀ x ∈ A, ∃ y ∈ B, P x y) :
    ∃ f ∈ S.maps A B, ∀ x ∈ A, P x (S.app f x) := by
  obtain ⟨R,hR⟩ := relation Z A B P d
  obtain ⟨f,hf,ef⟩ := H A B R (countSub Z ha) (by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact ⟨y,hy,(hR x hx y hy).mpr hxy⟩)
  exact ⟨f,hf,fun x hx => (hR x hx _ (val Z hf hx)).mp (ef x hx)⟩

theorem overwrite (hf : f ∈ S.maps A B) (a : S.V) (hy : y ∈ B) :
    ∃ g ∈ S.maps A B, ∀ i ∈ A, (i = a → S.app g i = y) ∧
      (i ≠ a → S.app g i = S.app f i) := by
  apply build Z A B (fun i z => (i = a → z = y) ∧ (i ≠ a → z = S.app f i))
  · intro i z hi hz
    repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact hi | exact (shift hi) | exact (shift (shift hi)) | exact (shift (shift (shift hi))) | exact (shift (shift (shift (shift hi)))) | exact hz | exact (shift hz) | exact (shift (shift hz)) | exact (shift (shift (shift hz))) | exact (shift (shift (shift (shift hz))))
  · intro i hi
    by_cases e : i = a
    · exact ⟨y, ⟨hy,fun _ => rfl,fun h => (h e).elim⟩,fun _ h => h.2.1 e⟩
    · exact ⟨_,⟨val Z hf hi,fun h => (e h).elim,fun _ => rfl⟩,fun _ h => h.2.2 e⟩

theorem ranMem (hf : f ∈ S.maps A B) :
    y ∈ S.ran f ↔ ∃ x ∈ A, y = S.app f x := by
  rw [Z.range]
  exact exists_congr fun _ => graph Z hf

theorem dRan (ha : DT a) (hb : DT b) : DP fun v => S.ran (a v) = b v := by
  have e : (fun v => S.ran (a v) = b v) =
      (fun v => ∀ y, y ∈ b v ↔ ∃ x, S.pair x y ∈ a v) := by
    funext v
    apply propext
    constructor
    · intro h y
      rw [← h, Z.range]
    · intro h
      exact Z.ext _ _ fun y => (Z.range _ _).trans (h y).symm
  rw [e]
  repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha))) | exact (shift (shift (shift (shift ha)))) | exact hb | exact (shift hb) | exact (shift (shift hb)) | exact (shift (shift (shift hb))) | exact (shift (shift (shift (shift hb))))

theorem dFin (ha : DT a) : DP fun v => S.finite (a v) := by
  unfold Sets.finite Sets.equipotent Sets.injOn
  repeat' first | apply dv | apply dc | apply dm | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | apply (dRan Z) | apply de | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha))) | exact (shift (shift (shift (shift ha))))

def Added (A x B : S.V) : Prop := ∀ y, y ∈ B ↔ y ∈ A ∨ y = x

/- Induct on the length of an enumeration. The induction predicate ranges
over every map of that length so that restriction gives the previous case. -/
theorem finInd (A : S.V) (P : S.V → Prop) (d : D1 P) (hz : P S.zero)
    (hs : ∀ u, S.sub u A → P u → ∀ x ∈ A, ∀ v, Added u x v → P v)
    (hu : S.sub u A) (fin : S.finite u) : P u := by
  obtain ⟨n,hn,f,hf,_,rfl⟩ := fin
  have hf' : f ∈ S.maps n A := (Z.functions _ _ _).mpr
    ⟨((Z.functions _ _ _).mp hf).1,fun i hi => hu _ (val Z hf hi)⟩
  suffices ∀ m ∈ S.omega, ∀ g ∈ S.maps m A, ∀ v, S.ran g = v → P v from
    this n hn f hf' _ rfl
  apply natInd Z (fun m => ∀ g ∈ S.maps m A, ∀ v, S.ran g = v → P v)
  · repeat' first | apply dall | apply dimp | apply (dRan Z) | apply d | apply dm | apply dma | apply dc | apply dv
  · rintro g hg _ rfl
    have eg : S.ran g = S.zero := by
      apply Z.ext
      intro y
      rw [ranMem Z hg]
      exact ⟨fun ⟨x,h,_⟩ => (Z.empty _ h).elim,fun h => (Z.empty _ h).elim⟩
    rwa [eg]
  · intro m hm ih g hg w hw
    subst w
    obtain ⟨k,hk,ek⟩ := restrictMap Z hg (C := m) (fun _ h => intoSucc Z h)
    have sub : S.sub (S.ran k) A := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := (ranMem Z hk).mp hy
      exact val Z hk hi
    apply hs _ sub (ih k hk _ rfl) _ (val Z hg (selfSucc Z m))
    intro y
    rw [ranMem Z hk, ranMem Z hg]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases (Z.successor _ _).mp hi with h|rfl
      · exact .inl ⟨_,h,(ek _ h).symm⟩
      · exact .inr rfl
    · rintro (⟨i,hi,rfl⟩|rfl)
      · exact ⟨_,intoSucc Z hi,ek i hi⟩
      · exact ⟨_,selfSucc Z _,rfl⟩

theorem finEmpty : S.finite S.zero := by
  obtain ⟨f,hf,ef⟩ := idMap Z S.zero
  refine ⟨_,Z.infinity.1.1,f,hf,fun i hi => (Z.empty i hi).elim,Z.ext _ _ ?_⟩
  intro y
  rw [ranMem Z hf]
  exact ⟨fun ⟨_,h,_⟩ => (Z.empty _ h).elim, fun h => (Z.empty _ h).elim⟩

theorem finAdd (hu : S.finite u) (e : Added u x v) : S.finite v := by
  by_cases h : x ∈ u
  · have eq : v = u := Z.ext _ _ fun i =>
      (e i).trans ⟨fun h' => h'.elim id (fun r => r.symm ▸ h), Or.inl⟩
    rwa [eq]
  obtain ⟨n,hn,f,hf,inj,ran⟩ := hu
  have hx : x ∈ v := (e _).mpr (.inr rfl)
  obtain ⟨g,hg,eg⟩ := build Z (S.succ n) v
    (fun i y => (i = n → y = x) ∧ (i ∈ n → y = S.app f i))
    (by
      intro a b ha hb
      repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha))) | exact (shift (shift (shift (shift ha)))) | exact hb | exact (shift hb) | exact (shift (shift hb)) | exact (shift (shift (shift hb))) | exact (shift (shift (shift (shift hb))))) (by
      intro i hi
      rcases (Z.successor _ _).mp hi with m|rfl
      · have ne : i ≠ n := fun eq => noSelf Z n (eq ▸ m)
        exact ⟨_,⟨(e _).mpr (.inl (val Z hf m)),fun eq => (ne eq).elim,
          fun _ => rfl⟩,fun _ r => r.2.2 m⟩
      · exact ⟨x,⟨hx,fun _ => rfl,fun m => (noSelf Z _ m).elim⟩,fun _ r => r.2.1 rfl⟩)
  have en := (eg n (selfSucc Z n)).1 rfl
  have ei : ∀ i ∈ n, S.app g i = S.app f i := fun i m => (eg _ (intoSucc Z m)).2 m
  refine ⟨_,Z.infinity.1.2 _ hn,g,hg,?_,Z.ext _ _ ?_⟩
  · intro i hi j hj eq
    rcases (Z.successor _ _).mp hi with m|rfl <;> rcases (Z.successor _ _).mp hj with k|rfl
    · rw [ei _ m,ei _ k] at eq
      exact inj _ m _ k eq
    · rw [ei _ m,en] at eq
      exact (h (eq ▸ val Z hf m)).elim
    · rw [en,ei _ k] at eq
      exact (h (eq.symm ▸ val Z hf k)).elim
    · rfl
  · intro y
    rw [ranMem Z hg]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact val Z hg hi
    · intro hy
      rcases (e y).mp hy with m|rfl
      · rw [← ran,ranMem Z hf] at m
        obtain ⟨i,hi,rfl⟩ := m
        exact ⟨_,intoSucc Z hi,(ei _ hi).symm⟩
      · exact ⟨_,selfSucc Z _,en.symm⟩

theorem finJoin (ha : S.sub u A) (hb : S.sub v A) (fu : S.finite u) (fv : S.finite v) :
    ∃ w ∈ S.power A, S.finite w ∧ S.sub u w ∧ S.sub v w := by
  apply finInd Z A (fun z => ∃ w ∈ S.power A, S.finite w ∧ S.sub u w ∧ S.sub z w)
    _ ⟨u,(Z.powers _ _).mpr ha,fu,fun _ h => h,emptySub Z _⟩ _ hb fv
  · intro t ht
    unfold Sets.sub
    repeat' first | apply (dFin Z) | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ht | exact (shift ht) | exact (shift (shift ht)) | exact (shift (shift (shift ht))) | exact (shift (shift (shift (shift ht))))
  · rintro z _ ⟨w,hw,fw,hu,hz⟩ x hx y ey
    obtain ⟨r,hr⟩ := sep Z A (fun i => i ∈ w ∨ i = x)
      (dor (dm (dv 0) (dc w)) (de (dv 0) (dc x)))
    have er : Added w x r := by
      intro i
      rw [hr]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      exact h.elim (subPower Z hw i) (fun eq => eq.symm ▸ hx)
    refine ⟨r,(Z.powers _ _).mpr (fun _ h => ((hr _).mp h).1),finAdd Z fw er,
      fun i hi => (er _).mpr (.inl (hu i hi)),fun i hi => (er _).mpr ?_⟩
    exact ((ey _).mp hi).imp (hz i) id

def Stable (S : Sets) (A u f : S.V) : Prop :=
  ∀ x ∈ S.indices A, ∀ y ∈ S.indices A, S.agrees u x y → S.app f x = S.app f y

/- Uniformity means a total relation unchanged by agreement on u admits
a selector whose value also depends only on u. -/
def Uniform (S : Sets) (A B u : S.V) : Prop :=
  ∀ R : S.V, (∀ x ∈ S.indices A, ∃ y ∈ B, S.pair x y ∈ R) →
    (∀ x ∈ S.indices A, ∀ y ∈ S.indices A, S.agrees u x y →
      ∀ b ∈ B, S.pair x b ∈ R → S.pair y b ∈ R) →
    ∃ f ∈ S.maps (S.indices A) B, Stable S A u f ∧
      ∀ x ∈ S.indices A, S.pair x (S.app f x) ∈ R

omit Z in
theorem dAgree {c : (ℕ → S.V) → S.V} (ha : DT a) (hb : DT b) (hc : DT c) :
    DP fun v => S.agrees (a v) (b v) (c v) := by
  unfold Sets.agrees
  repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha))) | exact (shift (shift (shift (shift ha)))) | exact hb | exact (shift hb) | exact (shift (shift hb)) | exact (shift (shift (shift hb))) | exact (shift (shift (shift (shift hb)))) | exact hc | exact (shift hc) | exact (shift (shift hc)) | exact (shift (shift (shift hc))) | exact (shift (shift (shift (shift hc))))

omit Z in
theorem dStable (A : S.V) (ha : DT a) (hb : DT b) :
    DP fun v => Stable S A (a v) (b v) := by
  unfold Stable
  repeat' first | apply dAgree | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha))) | exact (shift (shift (shift (shift ha)))) | exact hb | exact (shift hb) | exact (shift (shift hb)) | exact (shift (shift (shift hb))) | exact (shift (shift (shift (shift hb))))

omit Z in
theorem dChange {c e : (ℕ → S.V) → S.V}
    (ha : DT a) (hb : DT b) (hc : DT c) (he : DT e) :
    DP fun v => S.change (a v) (b v) (c v) (e v) := by
  unfold Sets.change
  repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact hb | exact (shift hb) | exact hc | exact (shift hc) | exact he | exact (shift he)

/- For an added coordinate a, freeze its value at k and use the induction
hypothesis. Countable choice selects one such function for every k in
omega. Evaluate the selected function at the original index. -/
theorem uniform (H : S.ACC) (B : S.V) (hu : u ∈ S.power A) (fu : S.finite u) :
    Uniform S A B u := by
  apply finInd Z A (Uniform S A B) _ _ _ (subPower Z hu) fu
  · intro a ha
    unfold Uniform
    repeat' first | apply dAgree | apply (dStable A) | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact (shift (shift (shift ha)))
  · intro R total keep
    obtain ⟨x,hx,_⟩ := constMap Z A Z.infinity.1.1
    obtain ⟨b,hb,rb⟩ := total x hx
    obtain ⟨f,hf,ef⟩ := constMap Z (S.indices A) hb
    refine ⟨f,hf,fun i hi j hj _ => (ef i hi).trans (ef j hj).symm,fun i hi => ?_⟩
    rw [ef i hi]
    exact keep x hx i hi (fun k h => (Z.empty _ h).elim) b hb rb
  · intro w hw ih a ha v ev R total keep
    let I := S.indices A
    let P := fun k f => Stable S A w f ∧ ∀ x ∈ I, ∀ z ∈ I, S.change A x z a →
      S.app z a = k → S.pair z (S.app f x) ∈ R
    have dp : D2 P := by
      intro s t hs ht
      unfold P
      repeat' first | apply dChange | apply (dStable A) | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact hs | exact (shift hs) | exact (shift (shift hs)) | exact ht | exact (shift ht) | exact (shift (shift ht))
    have hp : ∀ k ∈ S.omega, ∃ f ∈ S.maps I B, P k f := by
      intro k hk
      obtain ⟨Q,hQ⟩ := relation Z I B
        (fun x b => ∀ z ∈ I, S.change A x z a → S.app z a = k → S.pair z b ∈ R)
        (by
          intro s t hs ht
          repeat' first | apply dChange | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact hs | exact (shift hs) | exact ht | exact (shift ht))
      have qt : ∀ x ∈ I, ∃ y ∈ B, S.pair x y ∈ Q := by
        intro x hx
        obtain ⟨z,hz,ez⟩ := overwrite Z (show x ∈ S.maps A S.omega from hx) a hk
        obtain ⟨b,hb,rb⟩ := total z hz
        refine ⟨b,hb,(hQ _ hx _ hb).mpr ?_⟩
        intro z' hz' ch eq
        apply keep _ hz _ hz' _ _ hb rb
        intro j hj
        have evA : S.sub v A := by
          intro l hl
          rcases (ev _).mp hl with h|rfl
          · exact hw _ h
          · exact ha
        by_cases e : j = a
        · subst j
          exact ((ez _ ha).1 rfl).trans eq.symm
        · exact ((ez j (evA j hj)).2 e).trans (ch _ (evA j hj) e)
      obtain ⟨f,hf,sf,ef⟩ := ih Q qt (by
        intro x hx y hy agr b hb rb
        refine (hQ y hy b hb).mpr ?_
        intro z hz ch eq
        obtain ⟨z',hz',ez⟩ := overwrite Z (show x ∈ S.maps A S.omega from hx) a hk
        have rz := (hQ x hx b hb).mp rb z' hz' (fun j hj h => ((ez _ hj).2 h).symm)
          ((ez _ ha).1 rfl)
        apply keep z' hz' z hz _ b hb rz
        intro j hj
        by_cases e : j = a
        · subst j
          exact ((ez _ ha).1 rfl).trans eq.symm
        · have jw := ((ev _).mp hj).resolve_right e
          have ja := hw j jw
          exact ((ez j ja).2 e).trans ((agr j jw).trans (ch j ja e)))
      exact ⟨f,hf,sf,fun x hx => (hQ x hx _ (val Z hf hx)).mp (ef x hx)⟩
    obtain ⟨F,hF,eF⟩ := chooseMap Z H S.omega (S.maps I B) (fun _ h => h) P dp hp
    have hxa : ∀ x ∈ I, S.app x a ∈ S.omega := fun _ hx => val Z hx ha
    obtain ⟨g,hg,eg⟩ := build Z I B
      (fun x b => b = S.app (S.app F (S.app x a)) x)
      (fun hx hb => de hb (da (da (dc F) (da hx (dc a))) hx))
      (fun x hx => ⟨_,⟨val Z (val Z hF (hxa x hx)) hx,rfl⟩,fun _ e => e.2⟩)
    refine ⟨g,hg,?_,?_⟩
    · intro x hx y hy agr
      rw [eg x hx,eg y hy,← agr a ((ev _).mpr (.inr rfl))]
      exact (eF _ (hxa x hx)).1 x hx y hy fun j hj => agr j ((ev _).mpr (.inl hj))
    · intro x hx
      rw [eg x hx]
      exact (eF _ (hxa x hx)).2 x hx x hx (fun _ _ _ => rfl) rfl

/- Combine finitely many requirements. We use this with finite supports,
large sets of indices, and bounds on stages. -/
theorem pool {n : S.V} (hn : n ∈ S.omega) (G : S.V → Prop) (P : S.V → S.V → Prop)
    (d : D1 G) (e : D2 P) (start : ∃ w, G w)
    (merge : ∀ w, G w → ∀ v, G v → ∃ u, G u ∧
      ∀ j, P j w ∨ P j v → P j u) (h : ∀ j ∈ n, ∃ w, G w ∧ P j w) :
    ∃ w, G w ∧ ∀ j ∈ n, P j w := by
  suffices ∀ m ∈ S.omega, S.sub m n → ∃ w, G w ∧ ∀ j ∈ m, P j w from
    this n hn (fun _ r => r)
  apply natInd Z (fun m => S.sub m n → ∃ w, G w ∧ ∀ j ∈ m, P j w)
  · unfold Sets.sub
    repeat' first | apply d | apply e | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow
  · intro _
    obtain ⟨w,hw⟩ := start
    exact ⟨w,hw,fun _ r => (Z.empty _ r).elim⟩
  · intro m hm ih sub
    obtain ⟨w,hw,pw⟩ := ih fun _ r => sub _ (intoSucc Z r)
    obtain ⟨v,hv,pv⟩ := h m (sub _ (selfSucc Z _))
    obtain ⟨u,hu,pu⟩ := merge _ hw _ hv
    refine ⟨u,hu,fun j hj => pu _ ?_⟩
    rcases (Z.successor _ _).mp hj with r|rfl
    · exact .inl (pw _ r)
    · exact .inr pv

variable {K : Iteration S} {α β γ δ n m i j t p' q' T l : S.V}

theorem supportTuple (hn : n ∈ S.omega) (hp : K.represents α n t p')
    (cols : ∀ j ∈ n, ∀ f ∈ S.app t j, S.supportedMap K.A (K.space α) f) :
    S.supportedMap K.A (K.tuples α n) p' := by
  let I := S.indices K.A
  let P := fun j u => ∀ x ∈ I, ∀ y ∈ I, S.agrees u x y →
    S.app (S.app p' x) j = S.app (S.app p' y) j
  have h : ∀ j ∈ n, ∃ w, (w ∈ S.power K.A ∧ S.finite w) ∧ P j w := by
    intro j hj
    obtain ⟨f,hf,ef⟩ := hp.2 j hj
    obtain ⟨_,w,hw,fw,sw⟩ := cols j hj f hf
    refine ⟨w,⟨hw,fw⟩,fun x hx y hy ag => ?_⟩
    rw [ef x hx, ef y hy,sw x hx y hy ag]
  obtain ⟨w,⟨hw,fw⟩,pw⟩ := pool Z hn (fun w => w ∈ S.power K.A ∧ S.finite w) P
    (fun r => dand (dm r (dc _)) (dFin Z r)) (by
      intro a b ha hb
      unfold P
      repeat' first | apply dAgree | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact (shift (shift ha)) | exact hb | exact (shift hb) | exact (shift (shift hb)))
    ⟨_,(Z.powers _ _).mpr (emptySub Z _),finEmpty Z⟩ (by
      rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩
      obtain ⟨w,hw,fw,su,sv⟩ := finJoin Z (subPower Z hu) (subPower Z hv) fu fv
      refine ⟨w,⟨hw,fw⟩,fun j hj x hx y hy ag => ?_⟩
      exact hj.elim (fun e => e _ hx _ hy (fun k hk => ag k (su k hk)))
        (fun e => e _ hx _ hy (fun k hk => ag k (sv k hk)))) h
  exact ⟨hp.1,_,hw,fw,fun x hx y hy ag =>
    mapExt Z (val Z hp.1 hx) (val Z hp.1 hy) (fun j hj => pw j hj x hx y hy ag)⟩

variable {P Q : S.V → Prop} (U : S.ultra (S.indices K.A) K.D (S.cylinder K.A))

/- Only cylinders are decided by the ultrafilter. The support of the tuple
ensures that each truth set considered below is a cylinder. -/
def Big (K : Iteration S) (P : S.V → Prop) : Prop := S.large (S.indices K.A) K.D P

omit Z in
theorem bigCong (e : ∀ x ∈ S.indices K.A, P x ↔ Q x) : Big K P ↔ Big K Q := by
  constructor
  · rintro ⟨X,hX,eX⟩
    exact ⟨X,hX,fun x hx => (eX x hx).trans (e x hx)⟩
  · rintro ⟨X,hX,eX⟩
    exact ⟨X,hX,fun x hx => (eX x hx).trans (e x hx).symm⟩

include U
omit Z in
theorem bigAll (h : ∀ x ∈ S.indices K.A, P x) : Big K P :=
  ⟨_,U.1,fun x hx => iff_of_true hx (h x hx)⟩

omit Z in
theorem bigAnd (h : Big K P) (k : Big K Q) : Big K (fun x => P x ∧ Q x) := by
  obtain ⟨X,hX,eX⟩ := h
  obtain ⟨Y,hY,eY⟩ := k
  obtain ⟨W,hW,eW⟩ := U.2.2.2.2.1 X hX Y hY
  exact ⟨W,hW,fun x hx => (eW x).trans (and_congr (eX x hx) (eY x hx))⟩

theorem bigSome (h : Big K P) : ∃ x ∈ S.indices K.A, P x := by
  obtain ⟨X,hX,eX⟩ := h
  by_contra he
  have : X = S.zero := by
    apply Z.ext
    intro i
    refine ⟨fun hi => ?_,fun h => (Z.empty _ h).elim⟩
    have m := (U.2.2.1 _ hX).1 _ hi
    exact (he ⟨_,m,(eX _ m).mp hi⟩).elim
  exact U.2.1 (this ▸ hX)

theorem bigDec (d : DP fun v => P (v 0)) (hu : u ∈ S.power K.A) (fu : S.finite u)
    (h : ∀ x ∈ S.indices K.A, ∀ y ∈ S.indices K.A, S.agrees u x y → (P x ↔ P y)) :
    Big K P ∨ Big K (fun x => ¬P x) := by
  obtain ⟨X,hX⟩ := sep Z (S.indices K.A) P d
  have e : ∀ x ∈ S.indices K.A, x ∈ X ↔ P x := fun x hx =>
    (hX x).trans (and_iff_right hx)
  have c : S.cylinder K.A X :=
    ⟨fun x hx => ((hX x).mp hx).1,_,hu,fu,fun x hx y hy a =>
      (e _ hx).trans ((h _ hx _ hy a).trans (e _ hy).symm)⟩
  rcases U.2.2.2.2.2 X c with h'|⟨Y,hY,eY⟩
  · exact .inl ⟨X,h',e⟩
  · exact .inr ⟨Y,hY,fun x hx => (eY x).trans
      ((and_iff_right hx).trans (not_congr (e x hx)))⟩

theorem bigOf (h : Big K P) (d : Big K Q ∨ Big K (fun x => ¬ Q x))
    (e : ∀ x ∈ S.indices K.A, P x → Q x) : Big K Q := by
  rcases d with d|d
  · exact d
  obtain ⟨x,hx,hp,hn⟩ := bigSome Z U (bigAnd U h d)
  exact (hn (e x hx hp)).elim

theorem eqDec (hf : S.supportedMap K.A B f) (hg : S.supportedMap K.A B g) :
    Big K (fun x => S.app f x = S.app g x) ∨ Big K (fun x => S.app f x ≠ S.app g x) := by
  obtain ⟨_,u,hu,fu,su⟩ := hf
  obtain ⟨_,v,hv,fv,sv⟩ := hg
  obtain ⟨w,hw,fw,uw,vw⟩ := finJoin Z (subPower Z hu) (subPower Z hv) fu fv
  apply bigDec Z U _ hw fw
  · intro x hx y hy a
    rw [su _ hx _ hy (fun j hj => a j (uw j hj)),sv _ hx _ hy (fun j hj => a j (vw j hj))]
  · exact de (da (dc f) (dv 0)) (da (dc g) (dv 0))

omit Z in
theorem classSelf {c : S.V} (h : S.isClass K.A K.D B f c) : f ∈ c :=
  (h.2 f).mpr ⟨h.1,bigAll U (fun _ _ => rfl)⟩

theorem rebase {c : S.V} (h : S.isClass K.A K.D B f c) (hg : g ∈ c) :
    S.isClass K.A K.D B g c := by
  obtain ⟨sg,eg⟩ := (h.2 _).mp hg
  refine ⟨sg,fun a => ?_⟩
  rw [h.2]
  refine and_congr_right fun sa => ⟨fun ea => ?_,fun ea => ?_⟩
  · exact bigOf Z U (bigAnd U eg ea) (eqDec Z U sg sa)
      (fun _ _ e => e.1.symm.trans e.2)
  · exact bigOf Z U (bigAnd U eg ea) (eqDec Z U h.1 sa)
      (fun _ _ e => e.1.trans e.2)

theorem classEq {c d : S.V} (h : S.isClass K.A K.D B f c) (k : S.isClass K.A K.D B g d) :
    c = d ↔ Big K (fun x => S.app f x = S.app g x) := by
  constructor
  · rintro rfl
    exact ((h.2 _).mp (classSelf U k)).2
  · intro e
    have t := rebase Z U h ((h.2 g).mpr ⟨k.1,e⟩)
    exact Z.ext _ _ fun x => (t.2 x).trans (k.2 x).symm

omit U in
theorem makeClass (hf : S.supportedMap K.A B f) :
    ∃ c, S.isClass K.A K.D B f c := by
  obtain ⟨c,hc⟩ := sep Z (S.maps (S.indices K.A) B)
    (fun g => S.supportedMap K.A B g ∧
      S.large (S.indices K.A) K.D (fun x => S.app f x = S.app g x))
    (by
      unfold Sets.supportedMap Sets.large
      repeat' first | apply (dFin Z) | apply dAgree | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow)
  exact ⟨c,hf,fun g => (hc g).trans ⟨And.right,fun r => ⟨r.1.1,r⟩⟩⟩

variable (J : K.successor α)
include J

theorem column (ht : t ∈ K.tuples (S.succ α) n) (hj : j ∈ n)
    (hf : f ∈ S.app t j) : S.isClass K.A K.D (K.space α) f (S.app t j) := by
  obtain ⟨g,hg⟩ := (J.1 _).mp (val Z ht hj)
  exact rebase Z U hg hf

theorem repSupported (hn : n ∈ S.omega) (ht : t ∈ K.tuples (S.succ α) n)
    (hp : K.represents α n t p') : S.supportedMap K.A (K.tuples α n) p' :=
  supportTuple Z hn hp fun _ hj _ hf => (column Z U J ht hj hf).1

theorem agreeRep (hn : n ∈ S.omega) (ht : t ∈ K.tuples (S.succ α) n)
    (hp : K.represents α n t p') (hq : K.represents α n t q') :
    Big K (fun x => S.app p' x = S.app q' x) := by
  let P := fun j (w : S.V) => ∀ x ∈ w, S.app (S.app p' x) j = S.app (S.app q' x) j
  obtain ⟨w,hw,ew⟩ := pool Z hn (fun w => w ∈ K.D) P (fun h => dm h (dc _))
    (by
      intro a b ha hb
      unfold P
      repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact hb | exact (shift hb))
    ⟨_,U.1⟩ (by
      intro a ha b hb
      obtain ⟨c,hc,ec⟩ := U.2.2.2.2.1 _ ha _ hb
      exact ⟨_,hc,fun j h x hx => h.elim (fun p => p x ((ec _).mp hx).1)
        (fun p => p x ((ec _).mp hx).2)⟩) (by
      intro j hj
      obtain ⟨f,hf,ef⟩ := hp.2 j hj
      obtain ⟨g,hg,eg⟩ := hq.2 j hj
      obtain ⟨c,hc,ec⟩ := (((column Z U J ht hj hf).2 _).mp hg).2
      refine ⟨_,hc,fun x hx => ?_⟩
      have hi := (U.2.2.1 _ hc).1 _ hx
      rw [ef x hi,eg x hi]
      exact (ec x hi).mp hx)
  exact bigOf Z U (P := fun x => x ∈ w) ⟨w,hw,fun _ _ => Iff.rfl⟩
    (eqDec Z U (repSupported Z U J hn ht hp) (repSupported Z U J hn ht hq))
    (fun _ hx m => mapExt Z (val Z hp.1 hx) (val Z hq.1 hx) (fun j hj => ew j hj _ m))

omit U J in
theorem matrix (I n B : S.V) (R : S.V → S.V → S.V → Prop)
    (d : ∀ {a b c : (ℕ → S.V) → S.V}, DT a → DT b → DT c →
      DP fun v => R (a v) (b v) (c v))
    (e : ∀ i ∈ I, ∀ j ∈ n, ∃! y, y ∈ B ∧ R i j y) :
    ∃ p ∈ S.maps I (S.maps n B), ∀ i ∈ I, ∀ j ∈ n, R i j (S.app (S.app p i) j) := by
  apply build Z I (S.maps n B) (fun i f => ∀ j ∈ n, R i j (S.app f j))
  · intro a b ha hb
    repeat' first | apply d | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact hb | exact (shift hb)
  · intro i hi
    obtain ⟨f,hf,ef⟩ := build Z n B (R i) (fun hj hy => d (dc i) hj hy) (e i hi)
    exact ⟨f,⟨hf,ef⟩,fun g hg => mapExt Z hg.1 hf (fun j hj => (e i hi j hj).unique
      ⟨val Z hg.1 hj,hg.2 j hj⟩ ⟨val Z hf hj,ef j hj⟩)⟩

theorem pickRep (H : S.ACC) (hn : n ∈ S.omega) (ht : t ∈ K.tuples (S.succ α) n) :
    ∃ p, K.represents α n t p := by
  let I := S.indices K.A
  obtain ⟨F,hF,eF⟩ := chooseMap Z H n (S.maps I (K.space α)) (natSub Z _ hn)
    (fun j f => f ∈ S.app t j) (fun hj hf => dm hf (da (dc t) hj)) (by
      intro j hj
      obtain ⟨f,hf⟩ := (J.1 _).mp (val Z ht hj)
      exact ⟨f,hf.1.1,classSelf U hf⟩)
  obtain ⟨p,hp,ep⟩ := matrix Z I n (K.space α)
    (fun i j y => y = S.app (S.app F j) i)
    (fun a b c => de c (da (da (dc F) b) a))
    (fun i hi j hj => ⟨_,⟨val Z (val Z hF hj) hi,rfl⟩,fun _ r => r.2⟩)
  exact ⟨p,hp,fun j hj => ⟨_,eF _ hj,fun i hi => ep i hi j hj⟩⟩

def Los (K : Iteration S) (α n T i : S.V) :=
  ∀ t ∈ K.tuples (S.succ α) n, ∀ p, K.represents α n t p →
    (records T i (S.succ α) t ↔ Big K (fun x => records T i α (S.app p x)))

theorem decRow (hn : n ∈ S.omega) (ht : t ∈ K.tuples (S.succ α) n)
    (hp : K.represents α n t p') (T i : S.V) :
    Big K (fun x => records T i α (S.app p' x)) ∨
    Big K (fun x => ¬records T i α (S.app p' x)) := by
  obtain ⟨_,w,hw,fw,sw⟩ := repSupported Z U J hn ht hp
  apply bigDec Z U _ hw fw
  · intro x hx y hy agr
    rw [sw _ hx _ hy agr]
  · exact dm (dpa (dc _) (da (dc p') (dv 0))) (dc T)

theorem changeRep (ht : t ∈ K.tuples (S.succ α) n) (hp : K.represents α n t p')
    (hu : u ∈ K.tuples (S.succ α) n) (hj : j ∈ n) (ch : S.change n t u j) :
    ∃ q, K.represents α n u q ∧
      ∀ x ∈ S.indices K.A, S.change n (S.app p' x) (S.app q x) j := by
  obtain ⟨f,hf⟩ := (J.1 _).mp (val Z hu hj)
  obtain ⟨q,hq,eq⟩ := matrix Z (S.indices K.A) n (K.space α)
    (fun i k y => (k = j → y = S.app f i) ∧ (k ≠ j → y = S.app (S.app p' i) k))
    (by
      intro a b c ha hb hc
      repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact hb | exact hc)
    (by
      intro i hi k hk
      by_cases e : k = j
      · exact ⟨_,⟨val Z hf.1.1 hi,fun _ => rfl,fun h => (h e).elim⟩,fun _ r => r.2.1 e⟩
      · exact ⟨_,⟨val Z (val Z hp.1 hi) hk,fun h => (e h).elim,fun _ => rfl⟩,
          fun _ r => r.2.2 e⟩)
  refine ⟨q,⟨hq,?_⟩,fun x hx k hk h => ((eq _ hx _ hk).2 h).symm⟩
  intro k hk
  by_cases h : k = j
  · subst k
    exact ⟨_,classSelf U hf,fun i hi => (eq _ hi _ hj).1 rfl⟩
  · rw [← ch k hk h]
    obtain ⟨g,hg,eg⟩ := hp.2 k hk
    exact ⟨_,hg,fun i hi => ((eq i hi k hk).2 h).trans (eg i hi)⟩

/- Choose an entire changed assignment at each index, using the unchanged
assignment as a fallback. Only its j-th column needs a new class. -/
theorem witnessRep (H : S.ACC) (hn : n ∈ S.omega) (ht : t ∈ K.tuples (S.succ α) n)
    (hp : K.represents α n t p') (hj : j ∈ n) (T i : S.V) :
    ∃ u ∈ K.tuples (S.succ α) n, S.change n t u j ∧ ∃ q, K.represents α n u q ∧
      ∀ x ∈ S.indices K.A, (∃ y ∈ K.tuples α n, S.change n (S.app p' x) y j ∧
        records T i α y) → records T i α (S.app q x) := by
  let I := S.indices K.A
  let B := K.tuples α n
  let P := fun x y => S.change n (S.app p' x) y j ∧
    ((∃ z ∈ B, S.change n (S.app p' x) z j ∧ records T i α z) → records T i α y)
  obtain ⟨_,w,hw,fw,sw⟩ := repSupported Z U J hn ht hp
  obtain ⟨R,hR⟩ := relation Z I B P (by
    intro a b ha hb
    unfold P records
    repeat' first | apply dChange | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact ha | exact (shift ha) | exact hb | exact (shift hb))
  obtain ⟨q,hq,sq,eq⟩ := uniform Z H B hw fw R (by
    intro x hx
    by_cases e : ∃ z ∈ B, S.change n (S.app p' x) z j ∧ records T i α z
    · obtain ⟨z,hz,c,r⟩ := e
      exact ⟨_,hz,(hR _ hx _ hz).mpr ⟨c,fun _ => r⟩⟩
    · have m := val Z hp.1 hx
      exact ⟨_,m,(hR _ hx _ m).mpr ⟨fun _ _ _ => rfl,fun h => (e h).elim⟩⟩) (by
    intro x hx y hy a b hb rb
    apply (hR _ hy _ hb).mpr
    have e := (hR _ hx _ hb).mp rb
    unfold P at e ⊢
    rwa [← sw _ hx _ hy a])
  have ep : ∀ x ∈ I, P x (S.app q x) :=
    fun _ hx => (hR _ hx _ (val Z hq hx)).mp (eq _ hx)
  obtain ⟨f,hf,ef⟩ := build Z I (K.space α) (fun x b => b = S.app (S.app q x) j)
    (fun a b => de b (da (da (dc q) a) (dc j)))
    (fun _ hx => ⟨_,⟨val Z (val Z hq hx) hj,rfl⟩,fun _ e => e.2⟩)
  have sf : S.supportedMap K.A (K.space α) f := by
    refine ⟨hf,_,hw,fw,fun x hx y hy a => ?_⟩
    rw [ef x hx,ef y hy,sq _ hx _ hy a]
  obtain ⟨c,hc⟩ := makeClass Z (K := K) sf
  obtain ⟨u,hu,eu⟩ := overwrite Z ht j ((J.1 _).mpr ⟨f,hc⟩)
  refine ⟨u,hu,fun k hk ne => ((eu k hk).2 ne).symm,q,⟨hq,?_⟩,fun x hx => (ep x hx).2⟩
  intro k hk
  by_cases e : k = j
  · subst k
    rw [(eu _ hj).1 rfl]
    exact ⟨f,classSelf U hc,fun x hx => (ef x hx).symm⟩
  · rw [(eu _ hk).2 e]
    obtain ⟨g,hg,eg⟩ := hp.2 k hk
    exact ⟨g,hg,fun x hx => ((ep x hx).1 _ hk e).symm.trans (eg x hx)⟩

omit J U in
theorem project (ht : t ∈ S.maps n B) (hv : v ∈ S.maps m n) :
    ∃ u ∈ S.maps m B, ∀ j ∈ m, S.app u j = S.app t (S.app v j) :=
  build Z m B (fun j y => y = S.app t (S.app v j))
    (fun a b => de b (da (dc t) (da (dc v) a)))
    (fun _ hj => ⟨_,⟨val Z ht (val Z hv hj),rfl⟩,fun _ e => e.2⟩)

def Atom (K : Iteration S) (m E v α t : S.V) :=
  ∃ u ∈ K.tuples α m, (∀ j ∈ m, S.app u j = S.app t (S.app v j)) ∧ u ∈ K.rel α m E

omit J U in
theorem atomIff (hu : u ∈ K.tuples α m)
    (eu : ∀ j ∈ m, S.app u j = S.app t (S.app v j)) (E : S.V) :
    Atom K m E v α t ↔ u ∈ K.rel α m E := by
  refine ⟨?_,fun r => ⟨_,hu,eu,r⟩⟩
  rintro ⟨w,hw,ew,r⟩
  rwa [mapExt Z hu hw (fun j hj => (eu j hj).trans (ew j hj).symm)]

theorem losAtom {E : S.V} (hm : m ∈ S.omega) (ne : m ≠ S.zero) (he : E ∈ S.symbols m)
    (hv : v ∈ S.maps m n) (ht : t ∈ K.tuples (S.succ α) n)
    (hp : K.represents α n t p') :
    Atom K m E v (S.succ α) t ↔ Big K (fun x => Atom K m E v α (S.app p' x)) := by
  obtain ⟨u,hu,eu⟩ := project Z ht hv
  obtain ⟨q,hq,eq⟩ := matrix Z (S.indices K.A) m (K.space α)
    (fun x j b => b = S.app (S.app p' x) (S.app v j))
    (fun a b c => de c (da (da (dc p') a) (da (dc v) b)))
    (fun x hx j hj => ⟨_,⟨val Z (val Z hp.1 hx) (val Z hv hj),rfl⟩,fun _ r => r.2⟩)
  have qr : K.represents α m u q := by
    refine ⟨hq,fun j hj => ?_⟩
    rw [eu j hj]
    obtain ⟨f,hf,ef⟩ := hp.2 _ (val Z hv hj)
    exact ⟨_,hf,fun x hx => (eq x hx j hj).trans (ef x hx)⟩
  rw [atomIff Z (K := K) hu eu E,J.2.2 m hm ne E he u hu]
  have e : Big K (fun x => Atom K m E v α (S.app p' x)) ↔
      Big K (fun x => S.app q x ∈ K.rel α m E) :=
    bigCong (fun x hx => atomIff Z (K := K) (val Z hq hx) (eq x hx) E)
  rw [e]
  refine ⟨?_,fun h => ⟨q,qr,h⟩⟩
  rintro ⟨r,hr,lr⟩
  obtain ⟨_,w,hw,fw,sw⟩ := repSupported Z U J hm hu qr
  apply bigOf Z U (bigAnd U (agreeRep Z U J hm hu qr hr) lr)
  · apply bigDec Z U _ hw fw
    · intro x hx y hy a
      rw [sw x hx y hy a]
    · exact dm (da (dc q) (dv 0)) (dc _)
  · rintro x hx ⟨e',r'⟩
    rwa [e']

omit J U in
theorem rowInd (hl : l ∈ S.omega) (F : ∀ i ∈ S.succ l, K.formulaStep n T i)
    (P : S.V → Prop) (d : DP fun v => P (v 0))
    (step : ∀ i ∈ S.succ l, K.formulaStep n T i → (∀ j ∈ i, P j) → P i) :
    ∀ i ∈ S.succ l, P i :=
  inductionOn Z _ (natTrans Z _ (Z.infinity.1.2 _ hl)) P d
    (fun i hi => step i hi (F i hi))

/- Internal induction on rows proves the successor-stage invariant. -/
theorem los (H : S.ACC) (a : α ∈ K.stages) (b : S.succ α ∈ K.stages)
    (hn : n ∈ S.omega) (hl : l ∈ S.omega) (F : ∀ i ∈ S.succ l, K.formulaStep n T i) :
    ∀ i ∈ S.succ l, Los K α n T i := by
  apply rowInd Z hl F (Los K α n T)
  · unfold Los represents Big Sets.large records
    repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow
  · intro i hi step ih t ht p hp
    rcases step with ⟨j,hj,k,hk,r⟩|⟨m,hm,ne,E,he,v,hv,r⟩|⟨h,hh,r⟩|⟨h,hh,j,hj,r⟩|⟨h,hh,j,hj,r⟩
    · obtain ⟨f,hf,ef⟩ := hp.2 _ hj
      obtain ⟨g,hg,eg⟩ := hp.2 _ hk
      refine (r _ b _ ht).trans ((classEq Z U (column Z U J ht hj hf) (column Z U J ht hk hg)).trans (bigCong ?_))
      intro x hx
      refine Iff.trans ?_ (r _ a _ (val Z hp.1 hx)).symm
      change S.app f x = S.app g x ↔ S.app (S.app p x) j = S.app (S.app p x) k
      rw [ef _ hx,eg _ hx]
    · rw [r _ b _ ht]
      refine (losAtom Z U J hm ne he hv ht hp).trans (bigCong ?_)
      exact fun x hx => (r _ a _ (val Z hp.1 hx)).symm
    · refine (r _ b _ ht).trans ((not_congr (ih _ hh _ ht p hp)).trans ?_)
      constructor
      · intro neg
        have big := (decRow Z U J hn ht hp T h).resolve_left neg
        exact (bigCong (K := K) (Q := fun x => records T i α (S.app p x))
          (P := fun x => ¬records T h α (S.app p x))
          (fun x hx => (r _ a _ (val Z hp.1 hx)).symm)).mp big
      · intro big pos
        obtain ⟨x,hx,rx,px⟩ := bigSome Z U (bigAnd U big pos)
        exact (r _ a _ (val Z hp.1 hx)).mp rx px
    · refine (r _ b _ ht).trans ((and_congr (ih _ hh _ ht p hp) (ih _ hj _ ht p hp)).trans ?_)
      constructor
      · rintro ⟨lh,lj⟩
        exact (bigCong (K := K) (Q := fun x => records T i α (S.app p x))
          (P := fun x => records T h α (S.app p x) ∧ records T j α (S.app p x))
          (fun x hx => (r _ a _ (val Z hp.1 hx)).symm)).mp (bigAnd U lh lj)
      · intro big
        exact ⟨bigOf Z U big (decRow Z U J hn ht hp T h)
            (fun x hx e => ((r _ a _ (val Z hp.1 hx)).mp e).1),
          bigOf Z U big (decRow Z U J hn ht hp T j)
            (fun x hx e => ((r _ a _ (val Z hp.1 hx)).mp e).2)⟩
    · rw [r _ b _ ht]
      constructor
      · rintro ⟨u,hu,ch,ru⟩
        obtain ⟨q,hq,cq⟩ := changeRep Z U J ht hp hu hj ch
        exact bigOf Z U ((ih _ hh _ hu q hq).mp ru) (decRow Z U J hn ht hp T i)
          (fun x hx e => (r _ a _ (val Z hp.1 hx)).mpr ⟨_,val Z hq.1 hx,cq x hx,e⟩)
      · intro big
        obtain ⟨u,hu,ch,q,hq,eq⟩ := witnessRep Z U J H hn ht hp hj T h
        exact ⟨_,hu,ch,(ih _ hh _ hu q hq).mpr (bigOf Z U big (decRow Z U J hn hu hq T h)
          (fun x hx e => eq x hx ((r _ a _ (val Z hp.1 hx)).mp e)))⟩

omit U J

variable (L : K.kanoveiShelah)
include L

theorem down (hβ : β ∈ K.stages) (h : α ∈ β) : α ∈ K.last := by
  rcases (Z.successor _ _).mp hβ with m|e
  · exact L.2.2.1.1.1 _ m _ h
  · rwa [e] at h

theorem below (hβ : β ∈ K.stages) (h : α ∈ S.succ β) : α ∈ K.stages := by
  rcases (Z.successor _ _).mp h with m|rfl
  · exact intoSucc Z (down Z L hβ m)
  · exact hβ

theorem compareStage (a : α ∈ K.stages) (b : β ∈ K.stages) :
    α ∈ β ∨ α = β ∨ β ∈ α := by
  rcases (Z.successor _ _).mp a with h|e <;> rcases (Z.successor _ _).mp b with k|f
  · exact L.2.2.1.1.2 _ h _ k
  · exact .inl (f.symm ▸ h)
  · exact .inr (.inr (e.symm ▸ k))
  · exact .inr (.inl (e.trans f.symm))

theorem transStage (c : γ ∈ K.stages) (b : β ∈ γ) (a : α ∈ β) : α ∈ γ := by
  have mb := intoSucc Z (down Z L c b)
  have ma := intoSucc Z (down Z L mb a)
  rcases compareStage Z L ma c with h|h|h
  · exact h
  · obtain ⟨X,e⟩ := sep Z K.stages (fun x => x = α ∨ x = β)
      (dor (de (dv 0) (dc _)) (de (dv 0) (dc _)))
    have ha := (e α).mpr ⟨ma,.inl rfl⟩
    have hb := (e β).mpr ⟨mb,.inr rfl⟩
    obtain ⟨x,hx,m⟩ := Z.foundation X (fun eq => Z.empty _ (eq ▸ ha))
    rcases ((e x).mp hx).2 with rfl|rfl
    · exact (m β (h.symm ▸ b) hb).elim
    · exact (m α a ha).elim
  · obtain ⟨X,e⟩ := sep Z K.stages (fun x => x = α ∨ x = β ∨ x = γ)
      (by repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow)
    have ha := (e α).mpr ⟨ma,.inl rfl⟩
    have hb := (e β).mpr ⟨mb,.inr (.inl rfl)⟩
    have hc := (e γ).mpr ⟨c,.inr (.inr rfl)⟩
    obtain ⟨x,hx,m⟩ := Z.foundation X (fun eq => Z.empty _ (eq ▸ ha))
    rcases ((e x).mp hx).2 with rfl|rfl|rfl
    · exact (m γ h hc).elim
    · exact (m α a ha).elim
    · exact (m β b hb).elim

theorem leStage (c : γ ∈ K.stages) (b : β ∈ S.succ γ) (a : α ∈ S.succ β) :
    α ∈ S.succ γ := by
  rcases (Z.successor _ _).mp b with m|rfl
  · rcases (Z.successor _ _).mp a with n|rfl
    · exact intoSucc Z (transStage Z L c m n)
    · exact intoSucc Z m
  · exact a

theorem nonemptyStage (b : β ∈ K.stages) (ne : β ≠ S.zero) : S.zero ∈ β := by
  obtain ⟨x,hx,m⟩ := Z.foundation β ne
  have e : x = S.zero := by
    apply Z.ext
    intro y
    exact ⟨fun hy => (m y hy (transStage Z L b hx hy)).elim,
      fun h => (Z.empty _ h).elim⟩
  rwa [← e]

omit Z in
theorem arrows (b : β ∈ K.stages) (a : α ∈ S.succ β) :
    K.arrow α β ∈ S.maps (K.space α) (K.space β) :=
  (L.2.2.2.1.2 β b α a).1

theorem mapped (b : β ∈ K.stages) (a : α ∈ S.succ β)
    (ht : t ∈ K.tuples α n) :
    ∃ u ∈ K.tuples β n, S.imageTuple n (K.arrow α β) t u :=
  build Z n (K.space β) (fun j y => y = S.app (K.arrow α β) (S.app t j))
    (fun r s => de s (da (dc _) (da (dc _) r)))
    (fun _ h => ⟨_,⟨val Z (arrows L b a) (val Z ht h),rfl⟩,fun _ e => e.2⟩)

def Pres (K : Iteration S) (n T i α β : S.V) :=
  ∀ t ∈ K.tuples α n, ∀ u ∈ K.tuples β n, S.imageTuple n (K.arrow α β) t u →
    (records T i α t ↔ records T i β u)

theorem presId (a : α ∈ K.stages) : Pres K n T i α α := by
  intro t ht u hu e
  have : u = t := mapExt Z hu ht (fun j hj =>
    (e _ hj).trans (L.2.2.2.1.1 _ a _ (val Z ht hj)))
  rw [this]

theorem presComp (c : γ ∈ K.stages) (b : β ∈ S.succ γ) (a : α ∈ S.succ β)
    (p : Pres K n T i α β) (q : Pres K n T i β γ) : Pres K n T i α γ := by
  intro t ht u hu e
  obtain ⟨v,hv,ev⟩ := mapped Z L (below Z L c b) a ht
  refine (p _ ht _ hv ev).trans (q _ hv _ hu ?_)
  intro j hj
  rw [e _ hj,ev _ hj]
  exact (L.2.2.2.1.2 _ c _ b).2.2 _ a _ (val Z ht hj)

theorem tagImage (d : δ ∈ K.stages) (D : K.directLimit δ) (hx : x ∈ K.space δ) :
    ∃ α ∈ δ, ∃ y ∈ K.space α, S.app (K.arrow α δ) y = x := by
  obtain ⟨a,ha,y,hy,rfl⟩ := (D.1 _).mp hx
  obtain ⟨b,hb,z,hz,e,ez⟩ := D.2.1 a ha y hy.1
  refine ⟨a,ha,y,hy.1,?_⟩
  have sa := below Z L d (intoSucc Z ha)
  rcases (Z.successor _ _).mp hb with h|rfl
  · exact (hy.2 b h ((ranMem Z (arrows L sa hb)).mpr ⟨z,hz.1,e.symm⟩)).elim
  · rw [L.2.2.2.1.1 _ sa _ hz.1] at e
    rwa [e] at ez

/- At a limit every entry has an earlier representative. Bound all the
stages together, then use injectivity to recover the tuple uniquely. -/
theorem pull (d : δ ∈ K.stages) (D : K.directLimit δ) (a : α ∈ δ)
    (hn : n ∈ S.omega) (hu : u ∈ K.tuples δ n) :
    ∃ β ∈ δ, α ∈ S.succ β ∧ ∃ t ∈ K.tuples β n, S.imageTuple n (K.arrow β δ) t u := by
  let P := fun j b => ∃ y ∈ K.space b, S.app (K.arrow b δ) y = S.app u j
  have up : ∀ b ∈ δ, ∀ c ∈ δ, b ∈ S.succ c → ∀ j, P j b → P j c := by
    rintro b hb c hc bc j ⟨y,hy,e⟩
    have sc := below Z L d (intoSucc Z hc)
    exact ⟨_,val Z (arrows L sc bc) hy,
      ((L.2.2.2.1.2 _ d _ (intoSucc Z hc)).2.2 _ bc _ hy).symm.trans e⟩
  obtain ⟨b,hb,eb⟩ := pool Z hn (fun b => b ∈ δ) P (fun h => dm h (dc _))
    (by
      intro r s hr hs
      unfold P Iteration.space Iteration.arrow
      repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow | exact hr | exact (shift hr) | exact hs | exact (shift hs))
    ⟨_,a⟩ (by
      intro b hb c hc
      rcases compareStage Z L (below Z L d (intoSucc Z hb)) (below Z L d (intoSucc Z hc))
        with m|rfl|m
      · exact ⟨c,hc,fun j e => e.elim (up _ hb _ hc (intoSucc Z m) j) id⟩
      · exact ⟨_,hb,fun j e => e.elim id id⟩
      · exact ⟨b,hb,fun j e => e.elim id (up _ hc _ hb (intoSucc Z m) j)⟩)
    (by
      intro j hj
      obtain ⟨c,hc,y,hy,e⟩ := tagImage Z L d D (val Z hu hj)
      exact ⟨_,hc,_,hy,e⟩)
  have bd : ∃ c ∈ δ, α ∈ S.succ c ∧ b ∈ S.succ c := by
    rcases compareStage Z L (below Z L d (intoSucc Z a)) (below Z L d (intoSucc Z hb))
      with m|rfl|m
    · exact ⟨_,hb,intoSucc Z m,selfSucc Z _⟩
    · exact ⟨_,hb,selfSucc Z _,selfSucc Z _⟩
    · exact ⟨_,a,selfSucc Z _,intoSucc Z m⟩
  obtain ⟨c,hc,ac,bc⟩ := bd
  refine ⟨c,hc,ac,?_⟩
  apply build Z n (K.space c) (fun j y => S.app u j = S.app (K.arrow c δ) y)
    (fun r s => de (da (dc _) r) (da (dc _) s))
  intro j hj
  obtain ⟨y,hy,e⟩ := up _ hb _ hc bc j (eb _ hj)
  exact ⟨y,⟨hy,e.symm⟩,fun z hz =>
    (L.2.2.2.1.2 _ d _ (intoSucc Z hc)).2.1 _ hz.1 _ hy (hz.2.symm.trans e.symm)⟩

theorem presSucc (H : S.ACC) (a : α ∈ K.last) (b : S.succ α ∈ K.stages)
    (hn : n ∈ S.omega) (hl : l ∈ S.omega) (F : ∀ i ∈ S.succ l, K.formulaStep n T i)
    (hi : i ∈ S.succ l) : Pres K n T i α (S.succ α) := by
  intro t ht u hu eu
  have Ul := L.2.1.1
  have Js := L.2.2.2.2.2.1 α a
  obtain ⟨p,hp,ep⟩ := constMap Z (S.indices K.A) ht
  have rep : K.represents α n u p := by
    refine ⟨hp,fun j hj => ?_⟩
    obtain ⟨f,hf,ef⟩ := Js.2.1 _ (val Z ht hj)
    rw [eu _ hj]
    refine ⟨f,classSelf Ul hf,fun x hx => ?_⟩
    rw [ep x hx,ef x hx]
  rw [los Z Ul Js H (intoSucc Z a) b hn hl F i hi _ hu _ rep]
  constructor
  · intro r
    apply bigAll Ul
    intro x hx
    rwa [ep _ hx]
  · intro h
    obtain ⟨x,hx,r⟩ := bigSome Z Ul h
    rwa [ep _ hx] at r

/- At every stage require preservation from every earlier stage for all
rows. Reflection of an existential at a limit uses this stronger hypothesis. -/
def Through (K : Iteration S) (n T l β : S.V) :=
  ∀ α ∈ S.succ β, ∀ i ∈ S.succ l, Pres K n T i α β

theorem presLimit (d : δ ∈ K.stages) (D : K.directLimit δ)
    (hn : n ∈ S.omega) (hl : l ∈ S.omega) (F : ∀ i ∈ S.succ l, K.formulaStep n T i)
    (prev : ∀ b ∈ δ, Through K n T l b) :
    ∀ i ∈ S.succ l, ∀ α ∈ δ, Pres K n T i α δ := by
  apply rowInd Z hl F (fun i => ∀ α ∈ δ, Pres K n T i α δ)
  · unfold Pres records Sets.imageTuple Iteration.tuples Iteration.space Iteration.arrow
    repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow
  · intro i hi step ih a ha t ht u hu eu
    have a' := intoSucc Z ha
    have sa := below Z L d a'
    have coh := L.2.2.2.1.2 _ d _ a'
    rcases step with ⟨j,hj,k,hk,r⟩|⟨m,hm,ne,E,he,v,hv,r⟩|⟨h,hh,r⟩|⟨h,hh,j,hj,r⟩|⟨h,hh,j,hj,r⟩
    · rw [r _ sa _ ht,r _ d _ hu]
      change S.app t j = S.app t k ↔ S.app u j = S.app u k
      rw [eu _ hj,eu _ hk]
      exact ⟨congrArg (S.app (K.arrow a δ)),coh.2.1 _ (val Z ht hj) _ (val Z ht hk)⟩
    · obtain ⟨w,hw,ew⟩ := project Z ht hv
      obtain ⟨z,hz,ez⟩ := project Z hu hv
      rw [r _ sa _ ht,r _ d _ hu]
      refine (atomIff Z (K := K) (α := a) hw ew E).trans (Iff.trans ?_
        (atomIff Z (K := K) (α := δ) hz ez E).symm)
      refine (D.2.2 _ ha _ hm ne _ he _ hw _ hz ?_).symm
      intro j hj
      rw [ez _ hj,ew _ hj,eu _ (val Z hv hj)]
    · rw [r _ sa _ ht,r _ d _ hu]
      exact not_congr (ih _ hh _ ha _ ht _ hu eu)
    · rw [r _ sa _ ht,r _ d _ hu]
      exact and_congr (ih _ hh _ ha _ ht _ hu eu) (ih _ hj _ ha _ ht _ hu eu)
    · rw [r _ sa _ ht,r _ d _ hu]
      constructor
      · rintro ⟨w,hw,c,rw'⟩
        obtain ⟨z,hz,ez⟩ := mapped Z L d a' hw
        refine ⟨_,hz,?_,(ih _ hh _ ha _ hw _ hz ez).mp rw'⟩
        intro k hk e
        rw [eu _ hk,ez _ hk,c _ hk e]
      · rintro ⟨w,hw,c,rw'⟩
        obtain ⟨b,hb,ab,z,hz,ez⟩ := pull Z L d D ha hn hw
        have sb := below Z L d (intoSucc Z hb)
        obtain ⟨v,hv,ev⟩ := mapped Z L sb ab ht
        apply (r _ sa _ ht).mp
        apply (prev _ hb _ ab i hi _ ht _ hv ev).mpr
        apply (r _ sb _ hv).mpr
        refine ⟨_,hz,?_,(ih _ hh _ hb _ hz _ hw ez).mpr rw'⟩
        intro k hk e
        have bc := L.2.2.2.1.2 _ d _ (intoSucc Z hb)
        apply bc.2.1 _ (val Z hv hk) _ (val Z hz hk)
        rw [ev _ hk,← bc.2.2 _ ab _ (val Z ht hk),← eu _ hk,← ez _ hk,c _ hk e]

theorem through (H : S.ACC)
    (hn : n ∈ S.omega) (hl : l ∈ S.omega) (F : ∀ i ∈ S.succ l, K.formulaStep n T i) :
    ∀ b ∈ K.stages, Through K n T l b := by
  apply inductionOn Z K.stages (fun b hb _ h => below Z L hb (intoSucc Z h)) (Through K n T l)
  · unfold Through Pres records Sets.imageTuple Iteration.tuples Iteration.space Iteration.arrow
    repeat' first | apply dv | apply dc | apply dm | apply de | apply dand | apply dn | apply dimp | apply dall | apply dex | apply dor | apply diff | apply da | apply dpa | apply dma | apply ds | apply dpow
  · intro b hb prev a ha i hi
    rcases (Z.successor _ _).mp ha with m|rfl
    · by_cases h : ∃ c ∈ b, S.succ c = b
      · obtain ⟨c,hc,rfl⟩ := h
        exact presComp Z L hb (intoSucc Z hc) m (prev c hc a m i hi)
          (presSucc Z L H (down Z L hb hc) hb hn hl F hi)
      · have ne : b ≠ S.zero := fun e => Z.empty a (e ▸ m)
        have D := L.2.2.2.2.2.2.1 _ hb ne (fun c hc e => h ⟨c,hc,e⟩)
        exact presLimit Z L hb D hn hl F prev i hi a m
    · exact presId Z L hb

end Transfer

open Transfer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242644.main) := by
  rintro ⟨S,Z,H,K,L,n,hn,l,hl,T,F,t,ht,u,hu,e,fail⟩
  have h : K.last ∈ K.stages := selfSucc Z _
  have a : S.zero ∈ S.succ K.last := by
    by_cases eq : K.last = S.zero
    · rw [eq]
      exact selfSucc Z _
    · exact intoSucc Z (nonemptyStage Z L h eq)
  exact fail (through Z L H hn hl F _ h _ a _ (selfSucc Z l) _ ht _ hu e)
