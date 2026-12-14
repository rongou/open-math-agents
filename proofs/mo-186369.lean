import OMAStatements.S_mo_186369

/-
The universal simulation uses the fixed types InterpAlphabet and UnivState,
the fixed transition relation univDelta, and the fixed acceptance predicate
univAccept. Its full claim is that for every K : Language Bool with InNP K,
there exist P : BoolTable and slots steps : Polynomial ℕ such that for every
x : Word, if s = slots.eval x.length, t = steps.eval x.length, and
cap = univCapacity P s t x.length, then
  x ∈ K ↔ Accepted univDelta univAccept
    (univConfig P s cap x) (univFuel P s cap t x).
For the NP reduction the initialized pair also has to be writable in
polynomial time. The remaining crux is the following statement in full:
  ∀ (N : ℕ) (e : Letter InterpAlphabet UnivState ≃ Fin N)
    (P : BoolTable) (slots steps : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (univReduction e P slots steps)).
-/

namespace OMA.Mo186369

open OMA.S_mo_186369

private def Replace {A : Type} (rule : List A → List A → Prop) (u v : List A) : Prop :=
  ∃ l r x y, rule x y ∧ u = l ++ x ++ r ∧ v = l ++ y ++ r

private inductive Path {A : Type} (step : A → A → Prop) (u : A) : ℕ → A → Prop
  | nil : Path step u 0 u
  | snoc : Path step u n v → step v w → Path step u (n + 1) w

private theorem exists_path {A : Type} {step : A → A → Prop} {u v : A}
    (h : Relation.ReflTransGen step u v) : ∃ n, Path step u n v := by
  induction h with
  | refl => exact ⟨0, .nil⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.snoc h⟩

private theorem replace_context {A : Type} {rule : List A → List A → Prop}
    {u v : List A} (h : Replace rule u v) (l r : List A) :
    Replace rule (l ++ u ++ r) (l ++ v ++ r) := by
  obtain ⟨a, b, x, y, hxy, rfl, rfl⟩ := h
  exact ⟨l ++ a, b ++ r, x, y, hxy, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

private theorem replace_path_context {A : Type} {rule : List A → List A → Prop}
    {u v : List A} (h : Relation.ReflTransGen (Replace rule) u v) (l r : List A) :
    Relation.ReflTransGen (Replace rule) (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (replace_context h l r)

private inductive Letter (A Q : Type) where
  | cell : A → Letter A Q
  | ready : Q → Letter A Q
  | origin : Q → A → Letter A Q
  | seek
  | back
  | paid : Q → Letter A Q
  | fuel
  | spent
  | win
  deriving DecidableEq, Fintype

private inductive Passable {A Q : Type} : Letter A Q → Prop
  | cell (a : A) : Passable (.cell a)
  | spent : Passable .spent

private inductive ClockRule {A Q : Type}
    (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop) :
    List (Letter A Q) → List (Letter A Q) → Prop
  | start (q : Q) (a : A) :
      ClockRule δ F [.ready q, .cell a] [.origin q a, .seek]
  | seek {s} : Passable s → ClockRule δ F [.seek, s] [s, .seek]
  | turn : ClockRule δ F [.seek, .fuel] [.back, .spent]
  | back {s} : Passable s → ClockRule δ F [s, .back] [.back, s]
  | finish (q : Q) (a : A) :
      ClockRule δ F [.origin q a, .back] [.paid q, .cell a]
  | right {q a p b} : δ q a true p b →
      ClockRule δ F [.paid q, .cell a] [.cell b, .ready p]
  | left (c : A) {q a p b} : δ q a false p b →
      ClockRule δ F [.cell c, .paid q, .cell a] [.ready p, .cell c, .cell b]
  | accept {q} : F q → ClockRule δ F [.ready q] [.win]
  | spreadRight {s} : s ≠ .win → ClockRule δ F [.win, s] [.win, .win]
  | spreadLeft {s} : s ≠ .win → ClockRule δ F [s, .win] [.win, .win]

private abbrev ClockStep {A Q : Type}
    (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop) :=
  Replace (ClockRule δ F)

private theorem clockRule_length {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)} (h : ClockRule δ F u v) :
    u.length = v.length := by
  cases h <;> rfl

private theorem clockStep_length {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)} (h : ClockStep δ F u v) :
    u.length = v.length := by
  obtain ⟨l, r, x, y, hxy, rfl, rfl⟩ := h
  simp [clockRule_length hxy]

private def weight {A Q : Type} (n i : ℕ) : Letter A Q → ℕ
  | .ready _ => 2 * n + 4
  | .paid _ => 2 * n + 5
  | .seek => n + 2 - i
  | .back => 2 * n + 7 + i
  | .fuel => 4 * n + 10
  | .win => 0
  | _ => 1

private def potential {A Q : Type} (n i : ℕ) : List (Letter A Q) → ℕ
  | [] => 0
  | s :: w => weight n i s + potential n (i + 1) w

private theorem potential_append {A Q : Type} (n i : ℕ) (u v : List (Letter A Q)) :
    potential n i (u ++ v) = potential n i u + potential n (i + u.length) v := by
  induction u generalizing i with
  | nil => simp [potential]
  | cons a u ih =>
    simp only [List.cons_append, potential, ih, List.length_cons]
    rw [show i + (u.length + 1) = i + 1 + u.length by omega]
    exact (Nat.add_assoc _ _ _).symm

private theorem potential_le {A Q : Type} (n i : ℕ) (u : List (Letter A Q))
    (h : i + u.length ≤ n) : potential n i u ≤ u.length * (4 * n + 10) := by
  induction u generalizing i with
  | nil => simp [potential]
  | cons s u ih =>
    simp only [List.length_cons] at h ⊢
    rw [potential, Nat.add_mul, Nat.one_mul]
    have hs : weight n i s ≤ 4 * n + 10 := by
      cases s <;> simp only [weight] <;> omega
    have hu := ih (i + 1) (by omega)
    omega

private theorem weight_pos {A Q : Type} (n i : ℕ) (s : Letter A Q)
    (hi : i < n) (hs : s ≠ .win) : 0 < weight n i s := by
  cases s <;> simp_all [weight] <;> omega

private theorem clockRule_decreases {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)} (h : ClockRule δ F u v)
    (n i : ℕ) (hi : i + u.length ≤ n) : potential n i v < potential n i u := by
  cases h with
  | seek hs | back hs =>
    cases hs <;> simp only [potential, weight, List.length_cons, List.length_nil] at * <;> omega
  | spreadRight hs =>
    have hpos := weight_pos n (i + 1) _ (by simp at hi; omega) hs
    simpa only [potential, show ∀ j, weight n j (.win : Letter A Q) = 0 from fun _ => rfl,
      Nat.add_zero, Nat.zero_add] using hpos
  | spreadLeft hs =>
    have hpos := weight_pos n i _ (by simp at hi; omega) hs
    simpa only [potential, show ∀ j, weight n j (.win : Letter A Q) = 0 from fun _ => rfl,
      Nat.add_zero, Nat.zero_add] using hpos
  | _ =>
    simp only [potential, weight, List.length_cons, List.length_nil] at * <;> omega

private theorem clockStep_decreases {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)} (h : ClockStep δ F u v)
    (n : ℕ) (hu : u.length ≤ n) : potential n 0 v < potential n 0 u := by
  obtain ⟨l, r, x, y, hxy, rfl, rfl⟩ := h
  simp only [List.length_append] at hu
  have hdec := clockRule_decreases hxy n l.length (by omega)
  simp only [potential_append, List.length_append, Nat.zero_add, clockRule_length hxy]
  omega

private theorem clockPath_bound {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)} {k : ℕ}
    (h : Path (ClockStep δ F) u k v) :
    v.length = u.length ∧ k + potential u.length 0 v ≤ potential u.length 0 u := by
  induction h with
  | nil => simp
  | snoc _ h ih =>
    have heq := clockStep_length h
    have hdec := clockStep_decreases h u.length ih.1.le
    exact ⟨heq.symm.trans ih.1, by omega⟩

private theorem clockReach_bounded {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)}
    (h : Relation.ReflTransGen (ClockStep δ F) u v) :
    ∃ k ≤ u.length * (4 * u.length + 10), Path (ClockStep δ F) u k v := by
  obtain ⟨k, hk⟩ := exists_path h
  have hb := (clockPath_bound hk).2
  have hpot := potential_le u.length 0 u (by simp)
  exact ⟨k, by omega, hk⟩

private structure Config (A Q : Type) where
  before : List A
  state : Q
  after : List A

private inductive Move {A Q : Type} (δ : Q → A → Bool → Q → A → Prop) :
    Config A Q → Config A Q → Prop
  | right (l r : List A) {q a p b} : δ q a true p b →
      Move δ ⟨l, q, a :: r⟩ ⟨l ++ [b], p, r⟩
  | left (l r : List A) (c : A) {q a p b} : δ q a false p b →
      Move δ ⟨l ++ [c], q, a :: r⟩ ⟨l, p, c :: b :: r⟩

private def initialized {A Q : Type} (c : Config A Q) (used fuel : ℕ) :
    List (Letter A Q) :=
  c.before.map Letter.cell ++ [.ready c.state] ++ c.after.map Letter.cell ++
    List.replicate used .spent ++ List.replicate fuel .fuel

private theorem local_step {A : Type} {rule : List A → List A → Prop}
    {u v : List A} (h : rule u v) (l r : List A) :
    Replace rule (l ++ u ++ r) (l ++ v ++ r) :=
  ⟨l, r, u, v, h, rfl, rfl⟩

private theorem pass_fuel {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (xs ts : List (Letter A Q)) (hp : ∀ x ∈ xs, Passable x) :
    Relation.ReflTransGen (ClockStep δ F)
      (.seek :: xs ++ .fuel :: ts) (.back :: xs ++ .spent :: ts) := by
  induction xs with
  | nil =>
    exact .single (local_step ClockRule.turn [] ts)
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs := ih (fun y hy => hp y (by simp [hy]))
    have hseek := local_step (ClockRule.seek (δ := δ) (F := F) hx) [] (xs ++ .fuel :: ts)
    have hback := local_step (ClockRule.back (δ := δ) (F := F) hx) [] (xs ++ .spent :: ts)
    have hmid := replace_path_context hxs [x] []
    simp only [List.append_nil] at hmid
    exact (Relation.ReflTransGen.head hseek hmid).tail hback

private theorem charge {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (l r : List A) (q : Q) (a : A) (used fuel : ℕ) :
    Relation.ReflTransGen (ClockStep δ F) (initialized ⟨l, q, a :: r⟩ used (fuel + 1))
      (l.map Letter.cell ++ [.paid q, .cell a] ++ r.map Letter.cell ++
        List.replicate (used + 1) .spent ++ List.replicate fuel .fuel) := by
  let l' : List (Letter A Q) := l.map Letter.cell
  let mid : List (Letter A Q) := r.map Letter.cell ++ List.replicate used .spent
  let ts : List (Letter A Q) := List.replicate fuel .fuel
  have hp (s) (hs : s ∈ mid) : Passable s := by
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨a', _, rfl⟩ := List.mem_map.mp h
      exact .cell a'
    · rw [(List.mem_replicate.mp h).2]
      exact .spent
  have h₁ := local_step (ClockRule.start (δ := δ) (F := F) q a) l' (mid ++ .fuel :: ts)
  have h₂ := replace_path_context (pass_fuel (δ := δ) (F := F) mid ts hp)
    (l' ++ [.origin q a]) []
  have h₃ := local_step (ClockRule.finish (δ := δ) (F := F) q a) l' (mid ++ .spent :: ts)
  have h := (Relation.ReflTransGen.head h₁ (by simpa [List.append_assoc] using h₂)).tail h₃
  have hu : List.replicate (used + 1) (.spent : Letter A Q) =
      List.replicate used .spent ++ [.spent] := by rw [List.replicate_add]; rfl
  simpa [initialized, l', mid, ts, hu, List.append_assoc, List.replicate_succ] using h

private theorem lift_move {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {c d : Config A Q} (h : Move δ c d) (used fuel : ℕ) :
    Relation.ReflTransGen (ClockStep δ F) (initialized c used (fuel + 1))
      (initialized d (used + 1) fuel) := by
  cases h with
  | @right l r q a p b h =>
    have h₁ := charge (δ := δ) (F := F) l r q a used fuel
    have h₂ := local_step (ClockRule.right (F := F) h) (l.map Letter.cell)
      (r.map Letter.cell ++ List.replicate (used + 1) .spent ++ List.replicate fuel .fuel)
    exact h₁.tail (by simpa [initialized, List.append_assoc] using h₂)
  | @left l r c q a p b h =>
    have h₁ := charge (δ := δ) (F := F) (l ++ [c]) r q a used fuel
    have h₂ := local_step (ClockRule.left (F := F) c h) (l.map Letter.cell)
      (r.map Letter.cell ++ List.replicate (used + 1) .spent ++ List.replicate fuel .fuel)
    exact h₁.tail (by simpa [initialized, List.append_assoc] using h₂)

private theorem lift_path {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {c d : Config A Q} {k : ℕ} (h : Path (Move δ) c k d)
    (used fuel : ℕ) :
    Relation.ReflTransGen (ClockStep δ F) (initialized c used (fuel + k))
      (initialized d (used + k) fuel) := by
  induction h generalizing fuel with
  | nil => simpa only [Nat.add_zero] using (Relation.ReflTransGen.refl
      (r := ClockStep δ F) (a := initialized c used fuel))
  | @snoc n v w _ hv ih =>
    have h₁ := ih (fuel + 1)
    have h₂ := lift_move (F := F) hv (used + n) fuel
    rw [show fuel + (n + 1) = fuel + 1 + n by omega]
    simpa only [Nat.add_assoc] using h₁.trans h₂

private theorem paint_after {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (r : List (Letter A Q)) :
    Relation.ReflTransGen (ClockStep δ F) (.win :: r)
      (.win :: List.replicate r.length .win) := by
  induction r with
  | nil => exact .refl
  | cons s r ih =>
    classical
    have h : Relation.ReflTransGen (ClockStep δ F) (.win :: s :: r) (.win :: .win :: r) := by
      by_cases hs : s = .win
      · subst s
        exact .refl
      · exact .single (local_step (ClockRule.spreadRight hs) [] r)
    have hm := replace_path_context ih [.win] []
    simp only [List.append_nil] at hm
    exact h.trans hm

private theorem paint_before {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (l : List (Letter A Q)) :
    Relation.ReflTransGen (ClockStep δ F) (l ++ [.win])
      (List.replicate (l.length + 1) .win) := by
  induction l using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton l s ih =>
    classical
    have h : Relation.ReflTransGen (ClockStep δ F) (l ++ [s] ++ [.win])
        (l ++ [.win, .win]) := by
      by_cases hs : s = .win
      · subst s
        simpa [List.append_assoc] using (Relation.ReflTransGen.refl
          (r := ClockStep δ F) (a := l ++ [.win, .win]))
      · simpa [List.append_assoc] using (Relation.ReflTransGen.single
          (local_step (ClockRule.spreadLeft (δ := δ) (F := F) hs) l []))
    have hi := replace_path_context ih [] [.win]
    exact h.trans (by
      simpa [List.append_assoc, List.replicate_add] using hi)

private theorem paint_all {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (l r : List (Letter A Q)) :
    Relation.ReflTransGen (ClockStep δ F) (l ++ .win :: r)
      (List.replicate (l.length + 1 + r.length) .win) := by
  have h₁ := replace_path_context (paint_after (δ := δ) (F := F) r) l []
  have h₂ := replace_path_context (paint_before (δ := δ) (F := F) l) []
    (List.replicate r.length .win)
  simp only [List.append_nil] at h₁
  have h₂' : Relation.ReflTransGen (ClockStep δ F) (l ++ .win :: List.replicate r.length .win)
      (List.replicate (l.length + 1 + r.length) .win) := by
    simpa only [List.replicate_add, List.nil_append, List.cons_append, List.append_assoc] using h₂
  exact h₁.trans h₂'

private theorem clockReach_length {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {u v : List (Letter A Q)}
    (h : Relation.ReflTransGen (ClockStep δ F) u v) : u.length = v.length := by
  obtain ⟨k, hk⟩ := exists_path h
  exact (clockPath_bound hk).1.symm

private theorem accepts_of_run {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {c d : Config A Q} {k m : ℕ} (h : Path (Move δ) c k d)
    (hk : k ≤ m) (hd : F d.state) :
    Relation.ReflTransGen (ClockStep δ F) (initialized c 0 m)
      (List.replicate (initialized c 0 m).length .win) := by
  let r : List (Letter A Q) := d.after.map Letter.cell ++
    List.replicate k .spent ++ List.replicate (m - k) .fuel
  have h₁ := lift_path (F := F) h 0 (m - k)
  rw [Nat.sub_add_cancel hk, Nat.zero_add] at h₁
  have h₂ := local_step (ClockRule.accept (δ := δ) hd) (d.before.map Letter.cell) r
  have hs : initialized d k (m - k) = d.before.map Letter.cell ++ [.ready d.state] ++ r := by
    simp [initialized, r, List.append_assoc]
  rw [hs] at h₁
  have h₃ := h₁.tail h₂
  have hl := clockReach_length h₃
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rw [hl]
  exact h₃.trans (by simpa only [Nat.zero_add, List.append_assoc, List.cons_append,
    List.nil_append] using
    (paint_all (δ := δ) (F := F) (d.before.map Letter.cell) r))

private def coreWord {A Q : Type} (c : Config A Q) : List (A ⊕ Q) :=
  c.before.map Sum.inl ++ Sum.inr c.state :: c.after.map Sum.inl

private def projectLetter {A Q : Type} : Letter A Q → List (A ⊕ Q)
  | .cell a => [.inl a]
  | .ready q | .paid q => [.inr q]
  | .origin q a => [.inr q, .inl a]
  | _ => []

private def project {A Q : Type} (w : List (Letter A Q)) : List (A ⊕ Q) :=
  w.flatMap projectLetter

private def creditLetter {A Q : Type} : Letter A Q → ℕ
  | .fuel | .back | .paid _ => 1
  | _ => 0

private def credit {A Q : Type} (w : List (Letter A Q)) : ℕ :=
  (w.map creditLetter).sum

private theorem credit_append {A Q : Type} (u v : List (Letter A Q)) :
    credit (u ++ v) = credit u + credit v := by
  simp [credit]

private theorem core_split {A Q : Type} (l r : List A) (q p : Q) (x y : List (A ⊕ Q))
    (h : l.map Sum.inl ++ .inr q :: r.map Sum.inl = x ++ .inr p :: y) :
    x = l.map Sum.inl ∧ p = q ∧ y = r.map Sum.inl := by
  induction l generalizing x with
  | nil =>
    cases x with
    | nil => simpa [eq_comm] using h
    | cons a x =>
      have ht := congrArg List.tail h
      change r.map Sum.inl = x ++ .inr p :: y at ht
      have hm : Sum.inr p ∈ r.map (Sum.inl : A → A ⊕ Q) := by
        rw [ht]
        simp
      simp at hm
  | cons a l ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hp, hy⟩ := ih x h.2
      exact ⟨by simp only [List.map_cons, h.1], hp, hy⟩

private theorem core_right {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {q p : Q} {a b : A} (hδ : δ q a true p b) (d : Config A Q) (x y : List (A ⊕ Q))
    (h : coreWord d = x ++ .inr q :: .inl a :: y) :
    ∃ e, Move δ d e ∧ coreWord e = x ++ .inl b :: .inr p :: y := by
  rcases d with ⟨l, s, r⟩
  obtain ⟨rfl, rfl, hr⟩ := core_split l r s q x (.inl a :: y) h
  cases r with
  | nil => simp at hr
  | cons z r =>
    simp only [List.map_cons, List.cons.injEq, Sum.inl.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨_, Move.right l r hδ, by simp [coreWord]⟩

private theorem core_left {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {q p : Q} {a b : A} (c : A) (hδ : δ q a false p b) (d : Config A Q)
    (x y : List (A ⊕ Q)) (h : coreWord d = x ++ .inl c :: .inr q :: .inl a :: y) :
    ∃ e, Move δ d e ∧ coreWord e = x ++ .inr p :: .inl c :: .inl b :: y := by
  rcases d with ⟨l, s, r⟩
  obtain ⟨hl, rfl, hr⟩ := core_split l r s q (x ++ [.inl c]) (.inl a :: y)
    (by simpa [coreWord, List.append_assoc] using h)
  rcases List.eq_nil_or_concat l with rfl | ⟨l, z, rfl⟩
  · cases x <;> simp at hl
  · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at hl
    have hl' := List.append_inj' hl (by rfl)
    have hz : c = z := by simpa using hl'.2
    subst z
    have hx := hl'.1
    subst x
    cases r with
    | nil => simp at hr
    | cons z r =>
      simp only [List.map_cons, List.cons.injEq, Sum.inl.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, by simpa only [List.concat_eq_append] using Move.left l r c hδ,
        by simp [coreWord]⟩

private theorem project_append {A Q : Type} (u v : List (Letter A Q)) :
    project (u ++ v) = project u ++ project v := by
  simp [project]

private inductive Observation {A Q : Type} (δ : Q → A → Bool → Q → A → Prop)
    (F : Q → Prop) (x y : List (Letter A Q)) : Prop
  | silent : .win ∉ y → project x = project y → credit y ≤ credit x → Observation δ F x y
  | moves : .win ∉ y → credit y + 1 ≤ credit x →
      (∀ (d : Config A Q) (l r : List (A ⊕ Q)), coreWord d = l ++ project x ++ r →
        ∃ e, Move δ d e ∧ coreWord e = l ++ project y ++ r) → Observation δ F x y
  | accepts (q : Q) : F q → project x = [.inr q] → Observation δ F x y

private theorem observe_rule {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {x y : List (Letter A Q)} (h : ClockRule δ F x y) (hx : .win ∉ x) :
    Observation δ F x y := by
  cases h with
  | seek hp | back hp =>
    cases hp <;> exact .silent (by simp) rfl (Nat.le_refl _)
  | right ht =>
    refine .moves (by simp) (Nat.le_refl _) ?_
    intro d l r h
    have hs := core_right ht d l r (by simpa [project, projectLetter, List.append_assoc] using h)
    simpa [project, projectLetter, List.append_assoc] using hs
  | left c ht =>
    refine .moves (by simp) (Nat.le_refl _) ?_
    intro d l r h
    have hs := core_left c ht d l r (by simpa [project, projectLetter, List.append_assoc] using h)
    simpa [project, projectLetter, List.append_assoc] using hs
  | accept hf => exact .accepts _ hf rfl
  | spreadLeft _ | spreadRight _ => simp at hx
  | _ => exact .silent (by simp) rfl (Nat.le_refl _)

private def Accepted {A Q : Type} (δ : Q → A → Bool → Q → A → Prop)
    (F : Q → Prop) (c : Config A Q) (m : ℕ) : Prop :=
  ∃ k ≤ m, ∃ d, Path (Move δ) c k d ∧ F d.state

private def SimInv {A Q : Type} (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop)
    (c : Config A Q) (m : ℕ) (w : List (Letter A Q)) : Prop :=
  Accepted δ F c m ∨
    (.win ∉ w ∧ ∃ (k : ℕ) (d : Config A Q),
      Path (Move δ) c k d ∧ coreWord d = project w ∧ k + credit w ≤ m)

private theorem simulation_step {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {c : Config A Q} {m : ℕ} {u v : List (Letter A Q)}
    (hu : SimInv δ F c m u) (h : ClockStep δ F u v) : SimInv δ F c m v := by
  rcases hu with ha | ⟨hw, k, d, hd, hcore, hk⟩
  · exact .inl ha
  obtain ⟨l, r, x, y, hh, rfl, rfl⟩ := h
  simp only [List.mem_append, not_or] at hw
  simp only [project_append] at hcore
  simp only [credit_append] at hk
  cases observe_rule hh hw.1.2 with
  | silent hy hp hle =>
    exact .inr ⟨by simp [hw.1.1, hw.2, hy], k, d, hd, by
      simpa only [project_append, hp] using hcore, by simp only [credit_append]; omega⟩
  | moves hy hle hm =>
    obtain ⟨e, hde, he⟩ := hm d (project l) (project r) hcore
    exact .inr ⟨by simp [hw.1.1, hw.2, hy], k + 1, e, hd.snoc hde, by
      simpa only [project_append] using he, by simp only [credit_append]; omega⟩
  | accepts q hf hp =>
    have h' : coreWord d = project l ++ .inr q :: project r := by
      simpa only [hp, List.append_assoc, List.cons_append, List.nil_append] using hcore
    have hs := (core_split d.before d.after d.state q _ _ h').2.1
    exact .inl ⟨k, by omega, d, hd, hs ▸ hf⟩

private theorem init_project {A Q : Type} (c : Config A Q) (k m : ℕ) :
    project (initialized c k m) = coreWord c := by
  have hc (w : List A) : project (w.map Letter.cell : List (Letter A Q)) = w.map Sum.inl := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [project, projectLetter] using congrArg (List.cons (.inl a)) ih
  have hz (s : Letter A Q) (h : projectLetter s = []) (n : ℕ) :
      project (List.replicate n s) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [project, List.replicate_succ, h] using ih
  simp only [initialized, project_append, hc, hz .spent rfl, hz .fuel rfl, List.append_nil]
  simp [coreWord, List.append_assoc, project, projectLetter]

private theorem init_credit {A Q : Type} (c : Config A Q) (m : ℕ) :
    credit (initialized c 0 m) = m := by
  have hc (w : List A) : credit (w.map Letter.cell : List (Letter A Q)) = 0 := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [credit, creditLetter] using ih
  have hf : credit (List.replicate m (.fuel : Letter A Q)) = m := by
    simp [credit, creditLetter]
  simp only [initialized, credit_append, hc, hf]
  exact (Nat.zero_add m)

private theorem clocked_simulation {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} (c : Config A Q) (m : ℕ) :
    Relation.ReflTransGen (ClockStep δ F) (initialized c 0 m)
        (List.replicate (initialized c 0 m).length .win) ↔ Accepted δ F c m := by
  constructor
  · intro h
    have hinit : SimInv δ F c m (initialized c 0 m) := by
      exact Or.inr ⟨by simp [initialized], 0, c, .nil, (init_project c 0 m).symm, by
        simp [init_credit]⟩
    have hs {v} (hv : Relation.ReflTransGen (ClockStep δ F) (initialized c 0 m) v) :
        SimInv δ F c m v := by
      induction hv with
      | refl => exact hinit
      | tail _ hh ih => exact simulation_step ih hh
    rcases hs h with ha | ⟨hwin, _⟩
    · exact ha
    · have hn : (initialized c 0 m).length ≠ 0 := by simp [initialized]
      exact (hwin (List.mem_replicate.mpr ⟨hn, rfl⟩)).elim
  · rintro ⟨k, hk, d, h, hd⟩
    exact accepts_of_run h hk hd

private def Quiet : Word → Prop
  | [] => True
  | [b] => b = false
  | a :: b :: w => (a = false ∨ b = false) ∧ Quiet (b :: w)

private theorem quiet_tail {w : Word} (h : Quiet w) : Quiet w.tail := by
  cases w with
  | nil => trivial
  | cons a w =>
    cases w with
    | nil => trivial
    | cons b w => exact h.2

private theorem quiet_false {w : Word} (h : Quiet w) : Quiet (false :: w) := by
  cases w with
  | nil => rfl
  | cons b w => exact ⟨Or.inl rfl, h⟩

private theorem quiet_zeros (n : ℕ) : Quiet (List.replicate n false) := by
  induction n with
  | zero => trivial
  | succ n ih => exact quiet_false ih

private theorem quiet_blocks {u t s : Word} (p : Word) (hu : Quiet u)
    (h : u ++ t = p ++ true :: true :: s) : u.length ≤ p.length := by
  induction p generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons a u =>
      cases u with
      | nil =>
        change a = false at hu
        simp [hu] at h
      | cons b u =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact ((show a = false ∨ b = false from hu.1).elim
          (fun ha => Bool.noConfusion (h.1.symm.trans ha))
          (fun hb => Bool.noConfusion (h.2.1.symm.trans hb)))
  | cons a p ih =>
    cases u with
    | nil => simp
    | cons b u =>
      exact Nat.succ_le_succ (ih (quiet_tail hu) (List.cons.inj h).2)

private def blockTail {N : ℕ} (a : Fin N) : Word :=
  true :: false :: (List.replicate a.val false ++ true :: List.replicate (N - a.val) false)

private def block {N : ℕ} (a : Fin N) : Word := true :: blockTail a

private theorem block_length {N : ℕ} (a : Fin N) : (block a).length = N + 4 := by
  have ha := a.isLt
  simp only [block, blockTail, List.length_cons, List.length_append, List.length_replicate]
  omega

private theorem blockTail_quiet {N : ℕ} (a : Fin N) : Quiet (blockTail a) := by
  have ha := a.isLt
  have hn : N - a.val = (N - a.val - 1) + 1 := by omega
  have hp : Quiet (true :: List.replicate (N - a.val) false) := by
    rw [hn, List.replicate_succ]
    exact ⟨Or.inr rfl, quiet_false (quiet_zeros _)⟩
  have hs (i : ℕ) : Quiet (List.replicate i false ++
      true :: List.replicate (N - a.val) false) := by
    induction i with
    | zero => exact hp
    | succ i ih => exact quiet_false ih
  exact ⟨Or.inr rfl, quiet_false (hs a.val)⟩

private theorem zeros_injective (m n : ℕ) (u v : Word)
    (h : List.replicate m false ++ true :: u = List.replicate n false ++ true :: v) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n => exact congrArg Nat.succ (ih n (List.cons.inj h).2)

private theorem block_injective (N : ℕ) : Function.Injective (block (N := N)) := by
  intro a b h
  apply Fin.ext
  exact zeros_injective a.val b.val _ _ (congrArg (List.drop 3) h)

private theorem block_no_overlap {N : ℕ} (a b : Fin N) (t p s : Word)
    (hp : p ≠ []) (h : block a ++ t = p ++ block b ++ s) : N + 4 ≤ p.length := by
  cases p with
  | nil => contradiction
  | cons c p =>
    have he := (List.cons.inj h).2
    have he' : blockTail a ++ t = p ++ true :: true ::
        false :: ((List.replicate b.val false ++ true :: List.replicate (N - b.val) false) ++ s) := by
      simpa [block, blockTail, List.append_assoc] using he
    have hh : (blockTail a).length ≤ p.length := quiet_blocks p (blockTail_quiet a) he'
    rw [← block_length a]
    exact Nat.succ_le_succ hh

private noncomputable def recognize {N : ℕ} (w : Word) : Option (Fin N) := by
  classical
  exact if h : ∃ a : Fin N, block a <+: w then some h.choose else none

private theorem recognize_some {N : ℕ} {w : Word} {a : Fin N} :
    recognize w = some a ↔ block a <+: w := by
  classical
  unfold recognize
  split
  · rename_i h
    constructor
    · intro he
      cases Option.some.inj he
      exact h.choose_spec
    · intro ha
      have h₁ := List.prefix_iff_eq_take.mp h.choose_spec
      have h₂ := List.prefix_iff_eq_take.mp ha
      have he : block h.choose = block a := by
        rw [h₁, h₂, block_length, block_length]
      exact congrArg some (block_injective N he)
  · rename_i h
    exact ⟨by simp, fun ha => (h ⟨a, ha⟩).elim⟩

private noncomputable def readBlocks {N : ℕ} : Word → List (Fin N)
  | [] => []
  | b :: w => (recognize (b :: w)).toList ++ readBlocks w

private theorem read_quiet {N : ℕ} (w t : Word) (hq : Quiet w) :
    readBlocks (N := N) (w ++ t) = readBlocks t := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hn : recognize (N := N) ((b :: w) ++ t) = none := by
      cases h : recognize ((b :: w) ++ t) with
      | none => rfl
      | some a =>
        obtain ⟨s, hs⟩ := recognize_some.mp h
        have he : (b :: w) ++ t = [] ++ true :: true ::
            false :: ((List.replicate a.val false ++ true :: List.replicate (N - a.val) false) ++ s) := by
          simpa [block, blockTail] using hs.symm
        have hh := quiet_blocks [] hq he
        simp at hh
    change recognize (N := N) (b :: (w ++ t)) = none at hn
    simpa only [List.cons_append, readBlocks, hn, Option.toList_none, List.nil_append] using
      ih (quiet_tail hq)

private theorem read_block {N : ℕ} (a : Fin N) (t : Word) :
    readBlocks (block a ++ t) = a :: readBlocks t := by
  have h : recognize (block a ++ t) = some a := recognize_some.mpr ⟨t, rfl⟩
  change (recognize (block a ++ t)).toList ++ readBlocks (blockTail a ++ t) = _
  rw [h, read_quiet _ _ (blockTail_quiet a)]
  rfl

private theorem prefix_before_block {N : ℕ} (a b : Fin N) (p t : Word) (hp : p ≠ []) :
    block a <+: p ++ (block b ++ t) ↔ block a <+: p := by
  constructor
  · rintro ⟨r, hr⟩
    have hl : (block a).length ≤ p.length := by
      rw [block_length]
      exact block_no_overlap a b r p t hp (by simpa only [List.append_assoc] using hr)
    apply List.prefix_iff_eq_take.mpr
    have htake := List.prefix_iff_eq_take.mp (show block a <+: p ++ (block b ++ t) from ⟨r, hr⟩)
    rwa [List.take_append_of_le_length hl] at htake
  · intro h
    exact h.trans ⟨_, rfl⟩

private theorem recognize_before_block {N : ℕ} (b : Fin N) (p t : Word) (hp : p ≠ []) :
    recognize (N := N) (p ++ (block b ++ t)) = recognize p := by
  cases h : recognize (N := N) p with
  | some a =>
    exact recognize_some.mpr ((prefix_before_block a b p t hp).mpr (recognize_some.mp h))
  | none =>
    cases h' : recognize (N := N) (p ++ (block b ++ t)) with
    | none => rfl
    | some a =>
      have h'' := recognize_some.mpr ((prefix_before_block a b p t hp).mp (recognize_some.mp h'))
      rw [h] at h''
      contradiction

private theorem read_context_block {N : ℕ} (a : Fin N) (p t : Word) :
    readBlocks (p ++ (block a ++ t)) = readBlocks p ++ a :: readBlocks t := by
  induction p with
  | nil => exact read_block a t
  | cons b p ih =>
    have h := recognize_before_block a (b :: p) t (by simp)
    change recognize (N := N) (b :: (p ++ (block a ++ t))) = _ at h
    simp only [List.cons_append, readBlocks, h, ih, List.append_assoc]

private theorem readBlocks_length {N : ℕ} (w : Word) : (readBlocks (N := N) w).length ≤ w.length := by
  induction w with
  | nil => simp [readBlocks]
  | cons b w ih =>
    cases h : recognize (N := N) (b :: w) <;> simp [readBlocks, h] <;> omega

private def coded {B : Type} {N : ℕ} (e : B ≃ Fin N) (w : List B) : Word :=
  w.flatMap (fun a => block (e a))

private noncomputable def decoded {B : Type} {N : ℕ} (e : B ≃ Fin N) (w : Word) : List B :=
  (readBlocks w).map e.symm

private theorem coded_append {B : Type} {N : ℕ} (e : B ≃ Fin N) (u v : List B) :
    coded e (u ++ v) = coded e u ++ coded e v := by simp [coded]

private theorem coded_length {B : Type} {N : ℕ} (e : B ≃ Fin N) (u : List B) :
    (coded e u).length = u.length * (N + 4) := by
  induction u with
  | nil => simp [coded]
  | cons a u ih =>
    change (block (e a) ++ coded e u).length = _
    simp [block_length, ih, Nat.add_mul, Nat.add_comm]

private theorem read_coded {B : Type} {N : ℕ} (e : B ≃ Fin N) (u : List B) (t : Word) :
    readBlocks (coded e u ++ t) = u.map e ++ readBlocks t := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change readBlocks ((block (e a) ++ coded e u) ++ t) = _
    rw [List.append_assoc, read_block, ih]
    rfl

private theorem decoded_context {B : Type} {N : ℕ} (e : B ≃ Fin N) (u : List B)
    (p t : Word) (hu : u ≠ []) :
    decoded e (p ++ coded e u ++ t) = decoded e p ++ u ++ decoded e t := by
  cases u with
  | nil => contradiction
  | cons a u =>
    have h : readBlocks (p ++ coded e (a :: u) ++ t) =
        readBlocks p ++ (a :: u).map e ++ readBlocks t := by
      change readBlocks (p ++ (block (e a) ++ coded e u) ++ t) = _
      rw [List.append_assoc p, List.append_assoc (block (e a)), read_context_block, read_coded]
      simp [List.append_assoc]
    rw [decoded, h]
    simp [decoded, List.map_map, Function.comp_def]

private theorem decoded_coded {B : Type} {N : ℕ} (e : B ≃ Fin N) (u : List B) :
    decoded e (coded e u) = u := by
  have h := read_coded e u []
  simp only [List.append_nil, readBlocks] at h
  simp [decoded, h, List.map_map, Function.comp_def]

private theorem decoded_length {B : Type} {N : ℕ} (e : B ≃ Fin N) (w : Word) :
    (decoded e w).length ≤ w.length := by
  simpa [decoded] using (readBlocks_length (N := N) w)

private noncomputable def shortWords (B : Type) [Fintype B] : Finset (List B) := by
  classical
  exact Finset.univ.biUnion fun n : Fin 4 =>
    (Finset.univ : Finset (Fin n.val → B)).image List.ofFn

private theorem mem_shortWords {B : Type} [Fintype B] (w : List B) (h : w.length < 4) :
    w ∈ shortWords B := by
  classical
  exact Finset.mem_biUnion.mpr ⟨⟨w.length, h⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨fun i => w.get i, Finset.mem_univ _, List.ofFn_get w⟩⟩

private theorem clockRule_short {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {x y : List (Letter A Q)} (h : ClockRule δ F x y) :
    x.length < 4 ∧ y.length < 4 ∧ x ≠ [] ∧ y ≠ [] := by
  cases h <;> simp

private noncomputable def binaryRules {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop) : Rules := by
  classical
  let ws := shortWords (Letter A Q)
  exact ((ws ×ˢ ws).filter (fun (u, v) => ClockRule δ F u v)).image
    (fun (u, v) => (coded e u, coded e v))

private theorem mem_binaryRules {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop)
    (x y : Word) :
    (x, y) ∈ binaryRules e δ F ↔ ∃ a b, ClockRule δ F a b ∧ x = coded e a ∧ y = coded e b := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp h
    exact ⟨a, b, (Finset.mem_filter.mp hab).2, (congrArg Prod.fst he).symm,
      (congrArg Prod.snd he).symm⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have hs := clockRule_short hab
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_shortWords a hs.1, mem_shortWords b hs.2.1⟩, hab⟩, rfl⟩

private theorem binaryRules_length {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop) :
    ∀ rule ∈ binaryRules e δ F, rule.1.length = rule.2.length := by
  rintro ⟨x, y⟩ h
  obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_binaryRules e δ F x y).mp h
  simp [coded_length, clockRule_length hab]

private theorem encode_step {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) {δ : Q → A → Bool → Q → A → Prop} {F : Q → Prop}
    {u v : List (Letter A Q)} (h : ClockStep δ F u v) :
    RewriteStep (binaryRules e δ F) (coded e u) (coded e v) := by
  obtain ⟨l, r, x, y, hxy, rfl, rfl⟩ := h
  exact ⟨coded e x, coded e y, coded e l, coded e r,
    (mem_binaryRules e δ F _ _).mpr ⟨x, y, hxy, rfl, rfl⟩,
    by simp [coded_append], by simp [coded_append]⟩

private theorem decode_step {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) {δ : Q → A → Bool → Q → A → Prop} {F : Q → Prop}
    {u v : Word} (h : RewriteStep (binaryRules e δ F) u v) :
    ClockStep δ F (decoded e u) (decoded e v) := by
  obtain ⟨x, y, l, r, hxy, rfl, rfl⟩ := h
  obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_binaryRules e δ F x y).mp hxy
  have hs := (clockRule_short hab).2.2
  exact ⟨decoded e l, decoded e r, a, b, hab, decoded_context e a l r hs.1,
    decoded_context e b l r hs.2⟩

private theorem map_reach {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (hf : ∀ ⦃u v⦄, R u v → S (f u) (f v)) {u v : A}
    (h : Relation.ReflTransGen R u v) : Relation.ReflTransGen S (f u) (f v) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hf hs)

private theorem binary_reach_iff {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) {δ : Q → A → Bool → Q → A → Prop} {F : Q → Prop}
    (u v : List (Letter A Q)) :
    Relation.ReflTransGen (RewriteStep (binaryRules e δ F)) (coded e u) (coded e v) ↔
      Relation.ReflTransGen (ClockStep δ F) u v := by
  constructor
  · intro h
    have hm : Relation.ReflTransGen (ClockStep δ F) (decoded e (coded e u))
        (decoded e (coded e v)) :=
      map_reach (decoded e) (fun _ _ hh => decode_step e hh) h
    simpa only [decoded_coded] using hm
  · intro h
    exact map_reach (coded e) (fun _ _ hh => encode_step e hh) h

private theorem Path.map {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (hf : ∀ ⦃u v⦄, R u v → S (f u) (f v)) {u v : A} {k : ℕ}
    (h : Path R u k v) : Path S (f u) k (f v) := by
  induction h with
  | nil => exact .nil
  | snoc _ hs ih => exact ih.snoc (hf hs)

private theorem binary_bounded {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) {δ : Q → A → Bool → Q → A → Prop} {F : Q → Prop}
    {u v : Word} (h : Relation.ReflTransGen (RewriteStep (binaryRules e δ F)) u v) :
    ∃ k ≤ u.length * (4 * u.length + 10), Path (RewriteStep (binaryRules e δ F)) u k v := by
  obtain ⟨k, hk⟩ := exists_path h
  have hdec : Path (ClockStep δ F) (decoded e u) k (decoded e v) :=
    Path.map (decoded e) (fun _ _ hh => decode_step e hh) hk
  have hpot := (clockPath_bound hdec).2
  have hu := potential_le (decoded e u).length 0 (decoded e u) (by simp)
  have hn := decoded_length e u
  have hb := Nat.mul_le_mul hn (show 4 * (decoded e u).length + 10 ≤ 4 * u.length + 10 by omega)
  exact ⟨k, by omega, hk⟩

private def parsePair : Word → Option (Word × Word)
  | [] => none
  | false :: w => some ([], w)
  | [true] => none
  | true :: b :: w => (parsePair w).map (fun (u, v) => (b :: u, v))

private theorem parse_encode (u v : Word) : parsePair (encodePair (u, v)) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (parsePair (encodePair (u, v))).map (fun (s, t) => (b :: s, t)) = _
    rw [ih]
    rfl

private theorem parse_some {w u v : Word} (h : parsePair w = some (u, v)) :
    w = encodePair (u, v) := by
  induction w using parsePair.induct generalizing u v with
  | case1 => simp [parsePair] at h
  | case2 w =>
    simp [parsePair] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case3 => simp [parsePair] at h
  | case4 b w ih =>
    cases he : parsePair w with
    | none => simp [parsePair, he] at h
    | some p =>
      rcases p with ⟨s, t⟩
      simp [parsePair, he] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ih he]
      rfl

private noncomputable def stepCheck (R : Rules) (u v : Word) : Bool :=
  (List.range (u.length + 1)).any fun i =>
    R.toList.any fun (x, y) =>
      decide (u = u.take i ++ x ++ u.drop (i + x.length) ∧
        v = u.take i ++ y ++ u.drop (i + x.length))

private theorem stepCheck_spec (R : Rules) (u v : Word) :
    stepCheck R u v = true ↔ RewriteStep R u v := by
  simp only [stepCheck, List.any_eq_true, List.mem_range, Finset.mem_toList]
  constructor
  · rintro ⟨i, _, ⟨x, y⟩, hxy, h⟩
    have he := of_decide_eq_true h
    exact ⟨x, y, u.take i, u.drop (i + x.length), hxy, he.1, he.2⟩
  · rintro ⟨x, y, l, r, hxy, rfl, rfl⟩
    refine ⟨l.length, by simp, (x, y), hxy, ?_⟩
    apply decide_eq_true
    have ht : (l ++ x ++ r).take l.length = l := by
      rw [List.append_assoc, List.take_append_length]
    have hd : (l ++ x ++ r).drop (l.length + x.length) = r := by
      rw [← List.length_append, List.drop_append_length]
    rw [ht, hd]
    exact ⟨rfl, rfl⟩

private noncomputable def trailCheck (R : Rules) (goal : Word) : ℕ → Word → Word → Bool
  | _, u, [] => decide (u = goal)
  | 0, _, _ :: _ => false
  | n + 1, u, a :: w =>
    let row := (a :: w).take u.length
    decide (0 < u.length ∧ u.length ≤ (a :: w).length) &&
      stepCheck R u row && trailCheck R goal n row ((a :: w).drop u.length)

private noncomputable def verifier (R : Rules) (p : Word × Word) : Bool :=
  match parsePair p.1 with
  | none => false
  | some (u, v) => trailCheck R v p.2.length u p.2

private theorem trail_sound {R : Rules} {u v t : Word} {n : ℕ}
    (h : trailCheck R v n u t = true) : Relation.ReflTransGen (RewriteStep R) u v := by
  induction n generalizing u t with
  | zero =>
    cases t with
    | nil => have he : u = v := of_decide_eq_true h; exact he ▸ .refl
    | cons a t => simp [trailCheck] at h
  | succ n ih =>
    cases t with
    | nil => have he : u = v := of_decide_eq_true h; exact he ▸ .refl
    | cons a t =>
      simp only [trailCheck, Bool.and_eq_true] at h
      exact (ih h.2).head ((stepCheck_spec _ _ _).mp h.1.2)

private inductive ForwardPath {A : Type} (step : A → A → Prop) : A → ℕ → A → Prop
  | nil : ForwardPath step u 0 u
  | cons : step u v → ForwardPath step v n w → ForwardPath step u (n + 1) w

private theorem ForwardPath.snoc {A : Type} {step : A → A → Prop} {u v w : A} {n : ℕ}
    (h : ForwardPath step u n v) (hvw : step v w) : ForwardPath step u (n + 1) w := by
  induction h with
  | nil => exact .cons hvw .nil
  | cons huv _ ih => exact .cons huv (ih hvw)

private theorem Path.forward {A : Type} {step : A → A → Prop} {u v : A} {n : ℕ}
    (h : Path step u n v) : ForwardPath step u n v := by
  induction h with
  | nil => exact .nil
  | snoc _ hvw ih => exact ih.snoc hvw

private theorem length_of_step {R : Rules} {u v : Word}
    (hl : ∀ rule ∈ R, rule.1.length = rule.2.length) (h : RewriteStep R u v) :
    u.length = v.length := by
  obtain ⟨x, y, l, r, hxy, rfl, rfl⟩ := h
  exact by simp [hl (x, y) hxy]

private theorem ForwardPath.length_eq {R : Rules} {u v : Word} {k : ℕ}
    (h : ForwardPath (RewriteStep R) u k v)
    (hl : ∀ rule ∈ R, rule.1.length = rule.2.length) : u.length = v.length := by
  induction h with
  | nil => rfl
  | cons huv _ ih => exact (length_of_step hl huv).trans ih

private theorem trail_cons {R : Rules} {u v goal t : Word} {n : ℕ}
    (h : RewriteStep R u v) (he : u.length = v.length) (hn : 0 < u.length)
    (ht : trailCheck R goal n v t = true) :
    trailCheck R goal (n + 1) u (v ++ t) = true := by
  have hv : v ≠ [] := by
    intro hnil
    have hz : u.length = 0 := by simpa [hnil] using he
    omega
  have htake : (v ++ t).take u.length = v := he ▸ List.take_append_length
  have hdrop : (v ++ t).drop u.length = t := he ▸ List.drop_append_length
  have hlen : u.length ≤ (v ++ t).length := by simp [he]
  have hc := (stepCheck_spec R u v).mpr h
  cases v with
  | nil => contradiction
  | cons a v =>
    simp only [List.cons_append] at hlen htake hdrop ⊢
    simp only [trailCheck, htake, hdrop, hn, hlen, hc, ht, and_self, decide_true,
      Bool.and_self]

private theorem trail_complete {R : Rules} {u v : Word} {k : ℕ}
    (hl : ∀ rule ∈ R, rule.1.length = rule.2.length)
    (h : ForwardPath (RewriteStep R) u k v) (hn : 0 < u.length) :
    ∃ t : Word, t.length = k * u.length ∧ ∀ n ≥ k, trailCheck R v n u t = true := by
  induction h with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro n _
    cases n <;> simp [trailCheck]
  | @cons u v w k huv _ ih =>
    have he := length_of_step hl huv
    obtain ⟨t, ht, hc⟩ := ih (he ▸ hn)
    refine ⟨v ++ t, ?_, ?_⟩
    · simp [ht, he, Nat.add_mul, Nat.add_comm]
    · intro n hk
      cases n with
      | zero => omega
      | succ n =>
        exact trail_cons huv he hn (hc n (by omega))

private theorem length_encodePair (u v : Word) :
    (encodePair (u, v)).length = 2 * u.length + 1 + v.length := by
  have h (w : Word) : (w.flatMap fun bit => [true, bit]).length = 2 * w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [List.flatMap_cons, ih]; omega
  simp only [encodePair, List.length_append, List.length_cons, List.length_nil, h]

private theorem reachability_inNP {R : Rules}
    (hl : ∀ rule ∈ R, rule.1.length = rule.2.length)
    (hb : ∀ ⦃u v : Word⦄, Relation.ReflTransGen (RewriteStep R) u v →
      ∃ k ≤ u.length * (4 * u.length + 10), Path (RewriteStep R) u k v)
    (htm : Nonempty (Turing.TM2ComputableInPolyTime encodePair (fun b => [b]) (verifier R))) :
    InNP (ReachabilityLanguage R) := by
  let bound : Polynomial ℕ := Polynomial.X * (4 * Polynomial.X + 10) * Polynomial.X
  refine ⟨verifier R, bound, htm, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, v, rfl, hv⟩
    obtain ⟨k, hk, hp⟩ := hb hv
    by_cases hn : 0 < u.length
    · obtain ⟨t, ht, hc⟩ := trail_complete hl hp.forward hn
      have hkt : k ≤ t.length := by
        rw [ht]
        simpa using Nat.mul_le_mul_left k hn
      refine ⟨t, ?_, by simpa [verifier, parse_encode] using hc t.length hkt⟩
      have hn' : u.length ≤ (encodePair (u, v)).length := by rw [length_encodePair]; omega
      rw [ht]
      simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      exact Nat.mul_le_mul
        (hk.trans (Nat.mul_le_mul hn' (by omega))) hn'
    · have h0 : u.length = 0 := by omega
      have h1 : v.length = 0 := (hp.forward.length_eq hl).symm.trans h0
      have hu := List.length_eq_zero_iff.mp h0
      have hv' := List.length_eq_zero_iff.mp h1
      subst u
      subst v
      exact ⟨[], Nat.zero_le _, by simp [verifier, parse_encode, trailCheck]⟩
  · rintro ⟨t, _, ht⟩
    cases h : parsePair x with
    | none => simp [verifier, h] at ht
    | some p =>
      rcases p with ⟨u, v⟩
      exact ⟨u, v, parse_some h, trail_sound (by simpa [verifier, h] using ht)⟩

private theorem encoded_membership (R : Rules) (u v : Word) :
    encodePair (u, v) ∈ ReachabilityLanguage R ↔ Relation.ReflTransGen (RewriteStep R) u v := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    have h' := congrArg parsePair hab
    simp only [parse_encode, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h
  · intro h
    exact ⟨u, v, rfl, h⟩

private noncomputable def loadConfig {A Q : Type} (start : Q) (tag : Bool → A)
    (separator blank : A) (header : List A) (budget : Polynomial ℕ) (x : Word) : Config A Q :=
  ⟨[], start, header ++ x.map tag ++ separator :: List.replicate (budget.eval x.length) blank⟩

private noncomputable def loadPair {A Q : Type} {N : ℕ} (e : Letter A Q ≃ Fin N)
    (start : Q) (tag : Bool → A) (separator blank : A) (header : List A)
    (budget : Polynomial ℕ) (x : Word) : Word :=
  let u := initialized (loadConfig start tag separator blank header budget x) 0 (budget.eval x.length)
  encodePair (coded e u, coded e (List.replicate u.length .win))

private theorem loadPair_spec {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ}
    (e : Letter A Q ≃ Fin N) (δ : Q → A → Bool → Q → A → Prop) (F : Q → Prop)
    (start : Q) (tag : Bool → A) (separator blank : A) (header : List A)
    (budget : Polynomial ℕ) (x : Word) :
    loadPair e start tag separator blank header budget x ∈ ReachabilityLanguage (binaryRules e δ F)
      ↔ Accepted δ F (loadConfig start tag separator blank header budget x) (budget.eval x.length) := by
  unfold loadPair
  rw [encoded_membership, binary_reach_iff e, clocked_simulation]

private def stmtWrites {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → Set (Sigma Γ)
  | .push k f q => Set.range (fun s => Sigma.mk k (f s)) ∪ stmtWrites q
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtWrites q
  | .branch _ q r => stmtWrites q ∪ stmtWrites r
  | .goto _ | .halt => ∅

private theorem stmtWrites_finite {K Λ σ : Type} {Γ : K → Type} [Finite σ]
    (s : Turing.TM2.Stmt Γ Λ σ) : (stmtWrites s).Finite := by
  induction s with
  | push k f s ih => exact (Set.finite_range _).union ih
  | peek k f s ih | pop k f s ih | load f s ih => exact ih
  | branch f s t ihs iht => exact ihs.union iht
  | goto f | halt => exact Set.finite_empty

private def StackSupport {K : Type} {Γ : K → Type} (U : Set (Sigma Γ))
    (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k a, a ∈ S k → Sigma.mk k a ∈ U

private theorem stepAux_support {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (U : Set (Sigma Γ)) (s : Turing.TM2.Stmt Γ Λ σ)
    (hw : stmtWrites s ⊆ U) (v : σ) (S : ∀ k, List (Γ k)) (hS : StackSupport U S) :
    StackSupport U (Turing.TM2.stepAux s v S).stk := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [Turing.TM2.stepAux]
    refine ih (fun _ h => hw (Or.inr h)) _ _ ?_
    intro i a ha
    by_cases h : i = k
    · subst i
      rw [Function.update_self] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hw (Or.inl (Set.mem_range_self v))
      · exact hS k a ha
    · rw [Function.update_of_ne h] at ha
      exact hS i a ha
  | peek k f s ih =>
    exact ih hw _ S hS
  | pop k f s ih =>
    simp only [Turing.TM2.stepAux]
    refine ih hw _ _ ?_
    intro i a ha
    by_cases h : i = k
    · subst i
      rw [Function.update_self] at ha
      exact hS k a (List.mem_of_mem_tail ha)
    · rw [Function.update_of_ne h] at ha
      exact hS i a ha
  | load f s ih =>
    exact ih hw _ S hS
  | branch f s t ihs iht =>
    cases h : f v
    · simpa only [Turing.TM2.stepAux, h, Bool.cond_false] using
        iht (fun _ ha => hw (Or.inr ha)) v S hS
    · simpa only [Turing.TM2.stepAux, h, Bool.cond_true] using
        ihs (fun _ ha => hw (Or.inl ha)) v S hS
  | goto f | halt => exact hS

private theorem finite_machine_symbols (tm : Turing.FinTM2) :
    ∃ U : Set (Sigma tm.Γ), U.Finite ∧
      (∀ x, StackSupport U (Turing.initList tm x).stk) ∧
      ∀ c d : tm.Cfg, tm.step c = some d → StackSupport U c.stk → StackSupport U d.stk := by
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  let inputs := Set.range (fun a : tm.Γ tm.k₀ => Sigma.mk tm.k₀ a)
  let writes := ⋃ l, stmtWrites (tm.m l)
  refine ⟨inputs ∪ writes, (Set.finite_range _).union
    (Set.finite_iUnion (fun l => stmtWrites_finite (tm.m l))), ?_, ?_⟩
  · intro x k a ha
    by_cases h : k = tm.k₀
    · subst k
      exact Or.inl (Set.mem_range_self a)
    · simp [Turing.initList, h] at ha
  · rintro ⟨l, v, S⟩ d hd hS
    cases l with
    | none => simp [Turing.FinTM2.step] at hd
    | some l =>
      change some (Turing.TM2.stepAux (tm.m l) v S) = some d at hd
      cases Option.some.inj hd
      exact stepAux_support _ _ (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩)) _ _ hS

private def pushBound {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s => pushBound s + 1
  | .peek _ _ s | .pop _ _ s | .load _ s => pushBound s
  | .branch _ s t => max (pushBound s) (pushBound t)
  | .goto _ | .halt => 0

private theorem stepAux_length {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (s : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (i : K) :
    ((Turing.TM2.stepAux s v S).stk i).length ≤ (S i).length + pushBound s := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [Turing.TM2.stepAux, pushBound]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k f s ih | load f s ih => exact ih _ _
  | pop k f s ih =>
    simp only [Turing.TM2.stepAux, pushBound]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | branch f s t ihs iht =>
    cases h : f v
    · simpa only [Turing.TM2.stepAux, h, Bool.cond_false, pushBound] using
        (iht v S).trans (Nat.add_le_add_left (le_max_right (pushBound s) (pushBound t)) _)
    · simpa only [Turing.TM2.stepAux, h, Bool.cond_true, pushBound] using
        (ihs v S).trans (Nat.add_le_add_left (le_max_left (pushBound s) (pushBound t)) _)
  | goto f | halt => exact Nat.le_refl _

private theorem machine_stack_bound (tm : Turing.FinTM2) :
    ∃ B : ℕ, ∀ x n d, Path (fun c d : tm.Cfg => tm.step c = some d) (Turing.initList tm x) n d →
      ∀ i, (d.stk i).length ≤ x.length + n * B := by
  letI := tm.ΛFin
  let B := Finset.univ.sup (fun l : tm.Λ => pushBound (tm.m l))
  have hB : ∀ l, pushBound (tm.m l) ≤ B :=
    fun l => Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)
  have one : ∀ c d : tm.Cfg, tm.step c = some d →
      ∀ i, (d.stk i).length ≤ (c.stk i).length + B := by
    rintro ⟨l, v, S⟩ d hd i
    cases l with
    | none => simp [Turing.FinTM2.step] at hd
    | some l =>
      change some (Turing.TM2.stepAux (tm.m l) v S) = some d at hd
      cases Option.some.inj hd
      exact (stepAux_length (tm.m l) v S i).trans (Nat.add_le_add_left (hB l) _)
  refine ⟨B, ?_⟩
  intro x n d h
  induction h with
  | nil =>
    intro i
    by_cases hi : i = tm.k₀
    · subst i
      simp [Turing.initList]
    · simp [Turing.initList, hi]
  | @snoc n c d h hd ih =>
    intro i
    calc
      (d.stk i).length ≤ (c.stk i).length + B := one c d hd i
      _ ≤ x.length + n * B + B := Nat.add_le_add_right (ih i) _
      _ = x.length + (n + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem path_of_iterate {C : Type} (step : C → Option C) (c d : C) (n : ℕ)
    (h : (fun o : Option C => o.bind step)^[n] (some c) = some d) :
    Path (fun v w => step v = some w) c n d := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    cases Option.some.inj h
    exact .nil
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    have h' : ((fun o : Option C => o.bind step)^[n] (some c)).bind step = some d := h
    obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h'
    exact (ih v hv).snoc hd

private theorem bounded_machine_support (tm : Turing.FinTM2) :
    ∃ (U : Set (Sigma tm.Γ)) (B : ℕ), U.Finite ∧
      ∀ (x : List (tm.Γ tm.k₀)) (d : tm.Cfg) (n : ℕ),
        StateTransition.EvalsToInTime tm.step (Turing.initList tm x) (some d) n →
        StackSupport U d.stk ∧ ∀ i, (d.stk i).length ≤ x.length + n * B := by
  obtain ⟨U, hU, hinit, hstep⟩ := finite_machine_symbols tm
  obtain ⟨B, hB⟩ := machine_stack_bound tm
  refine ⟨U, B, hU, ?_⟩
  have support (x) {m : ℕ} {d : tm.Cfg}
      (p : Path (fun v w => tm.step v = some w) (Turing.initList tm x) m d) :
      StackSupport U d.stk := by
    induction p with
    | nil => exact hinit x
    | snoc _ he ih => exact hstep _ _ he ih
  intro x d n h
  have hp := path_of_iterate tm.step (Turing.initList tm x) d h.steps h.evals_in_steps
  exact ⟨support x hp, fun i => (hB x h.steps d hp i).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right B h.steps_le_m) _)⟩

private def pairPrefix (w : Word) : Word :=
  w.flatMap (fun b => [true, b])

private theorem loadPair_stream {A Q : Type} {N : ℕ} (e : Letter A Q ≃ Fin N)
    (start : Q) (tag : Bool → A) (separator blank : A)
    (header : List A) (budget : Polynomial ℕ) (x : Word) :
    let m := budget.eval x.length
    let b := fun a => block (e a)
    loadPair e start tag separator blank header budget x =
      pairPrefix (b (.ready start) ++ coded e (header.map Letter.cell)) ++
      x.flatMap (fun bit => pairPrefix (b (.cell (tag bit)))) ++
      pairPrefix (b (.cell separator)) ++
      (List.replicate m (pairPrefix (b (.cell blank)))).flatten ++
      (List.replicate m (pairPrefix (b .fuel))).flatten ++
      [false] ++
      (List.replicate (header.length + x.length + 2 + 2 * m) (b .win)).flatten := by
  have hlength :
      (initialized (loadConfig start tag separator blank header budget x) 0
        (budget.eval x.length)).length =
        header.length + x.length + 2 + 2 * budget.eval x.length := by
    simp [initialized, loadConfig]
    omega
  dsimp only
  unfold loadPair encodePair
  dsimp only
  rw [hlength]
  simp only [initialized, loadConfig, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.map_replicate, List.replicate_zero, List.nil_append, List.append_nil,
    List.cons_append, coded, List.flatMap_append, List.flatMap_cons,
    List.flatMap_map, List.flatMap_assoc, pairPrefix, List.append_assoc,
    Function.comp_apply]
  simp only [List.flatMap_replicate]

private theorem zip_rewrite {R : Rules}
    (hr : ∀ r ∈ R, r.1.length = r.2.length) {u v : Word} (huv : u.length = v.length) :
    RewriteStep R u v ↔
      ∃ x y l r : Word, (x, y) ∈ R ∧
        u.zip v = l.map (fun b => (b, b)) ++ x.zip y ++ r.map (fun b => (b, b)) := by
  have diagonal (w : Word) : w.zip w = w.map (fun b => (b, b)) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [ih]
  have join (x y l r : Word) (hxy : x.length = y.length) :
      (l ++ x ++ r).zip (l ++ y ++ r) =
        l.map (fun b => (b, b)) ++ x.zip y ++ r.map (fun b => (b, b)) := by
    rw [List.zip_append (by simp [hxy]), List.zip_append rfl, diagonal l, diagonal r]
  constructor
  · rintro ⟨x, y, l, r, h, rfl, rfl⟩
    exact ⟨x, y, l, r, h, join x y l r (hr (x, y) h)⟩
  · rintro ⟨x, y, l, r, h, hz⟩
    rw [← join x y l r (hr (x, y) h)] at hz
    have h' := congrArg List.unzip hz
    rw [List.unzip_zip huv, List.unzip_zip (by simp [hr (x, y) h])] at h'
    exact ⟨x, y, l, r, h, congrArg Prod.fst h', congrArg Prod.snd h'⟩

private def emitStack {K Λ σ : Type} {Γ : K → Type} (k : K) :
    List (Γ k) → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | [], s => s
  | a :: w, s => emitStack k w (.push k (fun _ => a) s)

private theorem stepAux_emitStack {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (k : K) (w : List (Γ k)) (s : Turing.TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ j, List (Γ j)) :
    Turing.TM2.stepAux (emitStack k w s) v S =
      Turing.TM2.stepAux s v (Function.update S k (w ++ S k)) := by
  induction w generalizing s with
  | nil => simp [emitStack]
  | cons a w ih =>
    rw [emitStack, ih, Turing.TM2.stepAux, Function.update_self, Function.update_idem]
    rfl

private inductive TableOp (K A P : Type) where
  | jump (target : P)
  | push (stack : K) (symbol : A) (target : P)
  | read (stack : K) (pop : Bool) (symbol : Option A) (target : P)

private abbrev TableCfg (K A P : Type) := P × (K → List A)

private def TableOp.run {K A P : Type} [DecidableEq K] [DecidableEq A]
    (S : K → List A) : TableOp K A P → Option (TableCfg K A P)
  | .jump p => some (p, S)
  | .push k a p => some (p, Function.update S k (a :: S k))
  | .read k pop a p =>
      if (S k).head? = a then some (p, if pop then Function.update S k (S k).tail else S)
      else none

private def TableStep {K A P : Type} [DecidableEq K] [DecidableEq A]
    (rows : P → List (TableOp K A P)) (c d : TableCfg K A P) : Prop :=
  ∃ op ∈ rows c.1, op.run c.2 = some d

private abbrev MachinePC (tm : Turing.FinTM2) := (Option tm.Λ ⊕ tm.Stmt) × tm.σ

private def stackSymbols {K : Type} {Γ : K → Type} (S : ∀ k, List (Γ k)) :
    K → List (Sigma Γ) := fun k => (S k).map (Sigma.mk k)

private theorem stackSymbols_update {K : Type} {Γ : K → Type} [DecidableEq K]
    (S : ∀ k, List (Γ k)) (k : K) (w : List (Γ k)) :
    stackSymbols (Function.update S k w) =
      Function.update (stackSymbols S) k (w.map (Sigma.mk k)) := by
  funext i
  by_cases h : i = k
  · subst i
    simp [stackSymbols]
  · simp [stackSymbols, Function.update_of_ne h]

private def untagSymbol {K : Type} {Γ : K → Type} [DecidableEq K] (k : K)
    (o : Option (Sigma Γ)) : Option (Γ k) :=
  o.bind (fun x => if h : x.1 = k then some (h ▸ x.2) else none)

private theorem untagSymbol_map {K : Type} {Γ : K → Type} [DecidableEq K] (k : K)
    (a : Option (Γ k)) : untagSymbol k (a.map (Sigma.mk k)) = a := by
  cases a <;> simp [untagSymbol]

private def encodeCfg (tm : Turing.FinTM2) (c : tm.Cfg) :
    TableCfg tm.K (Sigma tm.Γ) (MachinePC tm) :=
  ((.inl c.l, c.var), stackSymbols c.stk)

private def residualCfg (tm : Turing.FinTM2) (s : tm.Stmt) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm) :=
  ((.inr s, v), stackSymbols S)

private def readRows (tm : Turing.FinTM2) (U : List (Sigma tm.Γ)) (k : tm.K)
    (pop : Bool) (f : tm.σ → Option (tm.Γ k) → tm.σ) (s : tm.Stmt) (v : tm.σ) :
    List (TableOp tm.K (Sigma tm.Γ) (MachinePC tm)) :=
  (none :: U.map some).map (fun a => .read k pop a (.inr s, f v (untagSymbol k a)))

private def machineRows (tm : Turing.FinTM2) (U : List (Sigma tm.Γ)) :
    MachinePC tm → List (TableOp tm.K (Sigma tm.Γ) (MachinePC tm))
  | (.inl none, _) => []
  | (.inl (some l), v) => [.jump (.inr (tm.m l), v)]
  | (.inr (.push k f s), v) => [.push k ⟨k, f v⟩ (.inr s, v)]
  | (.inr (.peek k f s), v) => readRows tm U k false f s v
  | (.inr (.pop k f s), v) => readRows tm U k true f s v
  | (.inr (.load f s), v) => [.jump (.inr s, f v)]
  | (.inr (.branch f s t), v) => [.jump (.inr (cond (f v) s t), v)]
  | (.inr (.goto f), v) => [.jump (.inl (some (f v)), v)]
  | (.inr .halt, v) => [.jump (.inl none, v)]

private def residualNext (tm : Turing.FinTM2) (s : tm.Stmt) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm) :=
  match s with
  | .push k f s => residualCfg tm s v (Function.update S k (f v :: S k))
  | .peek k f s => residualCfg tm s (f v (S k).head?) S
  | .pop k f s => residualCfg tm s (f v (S k).head?) (Function.update S k (S k).tail)
  | .load f s => residualCfg tm s (f v) S
  | .branch f s t => residualCfg tm (cond (f v) s t) v S
  | .goto f => encodeCfg tm ⟨some (f v), v, S⟩
  | .halt => encodeCfg tm ⟨none, v, S⟩

private theorem readRows_spec (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (k : tm.K) (pop : Bool)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (s : tm.Stmt) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (hS : StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ)) S)
    (d : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm)) :
    (∃ op ∈ readRows tm U k pop f s v, op.run (stackSymbols S) = some d) ↔
      d = residualCfg tm s (f v (S k).head?)
        (if pop then Function.update S k (S k).tail else S) := by
  have hh : (stackSymbols S k).head? = (S k).head?.map (Sigma.mk k) := by
    unfold stackSymbols
    cases S k <;> rfl
  have ht : (stackSymbols S k).tail = (S k).tail.map (Sigma.mk k) := by
    unfold stackSymbols
    cases S k <;> rfl
  have hpop :
      (if pop then Function.update (stackSymbols S) k (stackSymbols S k).tail
        else stackSymbols S) =
      stackSymbols (if pop then Function.update S k (S k).tail else S) := by
    cases pop <;> simp [ht, stackSymbols_update]
  have hrow : (stackSymbols S k).head? ∈ none :: U.map some := by
    unfold stackSymbols
    cases h : S k with
    | nil => simp
    | cons a w =>
      have ha := hS k a (by simp [h])
      simpa using ha
  unfold readRows
  simp only [List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨a, _, ha⟩
    simp only [TableOp.run] at ha
    split at ha
    next h =>
      subst a
      simpa only [hpop, hh, untagSymbol_map, Option.some.injEq, eq_comm, residualCfg] using ha
    next => contradiction
  · rintro rfl
    refine ⟨_, hrow, ?_⟩
    simp only [TableOp.run, hpop, hh, eq_self, if_true, untagSymbol_map, residualCfg]

private theorem residual_step (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (s : tm.Stmt) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hS : StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ)) S)
    (d : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm)) :
    TableStep (machineRows tm U) (residualCfg tm s v S) d ↔ d = residualNext tm s v S := by
  cases s with
  | peek k f s =>
    simpa only [TableStep, residualCfg, machineRows, residualNext, Bool.false_eq_true,
      if_false] using readRows_spec tm U k false f s v S hS d
  | pop k f s =>
    simpa only [TableStep, residualCfg, machineRows, residualNext, if_true] using
      readRows_spec tm U k true f s v S hS d
  | push k f s | load f s | branch f s t | goto f | halt =>
    simp [TableStep, residualCfg, encodeCfg, machineRows, residualNext, TableOp.run,
      stackSymbols_update, stackSymbols, eq_comm]

private theorem entry_step (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (c : tm.Cfg) (d : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm)) :
    TableStep (machineRows tm U) (encodeCfg tm c) d ↔
      ∃ l, c.l = some l ∧ d = residualCfg tm (tm.m l) c.var c.stk := by
  rcases c with ⟨p, v, S⟩
  cases p <;> simp [TableStep, encodeCfg, residualCfg, machineRows, TableOp.run, eq_comm]

private def stmtSteps {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s | .peek _ _ s | .pop _ _ s | .load _ s => stmtSteps s + 1
  | .branch _ s t => max (stmtSteps s) (stmtSteps t) + 1
  | .goto _ | .halt => 1

private theorem stackSupport_push {K : Type} {Γ : K → Type} [DecidableEq K]
    {U : Set (Sigma Γ)} {S : ∀ k, List (Γ k)} (hS : StackSupport U S)
    (k : K) (a : Γ k) (ha : Sigma.mk k a ∈ U) :
    StackSupport U (Function.update S k (a :: S k)) := by
  intro i b hb
  by_cases h : i = k
  · subst i
    rw [Function.update_self] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hS k b hb
  · exact hS i b (by simpa only [Function.update_of_ne h] using hb)

private theorem stackSupport_pop {K : Type} {Γ : K → Type} [DecidableEq K]
    {U : Set (Sigma Γ)} {S : ∀ k, List (Γ k)} (hS : StackSupport U S) (k : K) :
    StackSupport U (Function.update S k (S k).tail) := by
  intro i a ha
  by_cases h : i = k
  · subst i
    rw [Function.update_self] at ha
    exact hS k a (List.mem_of_mem_tail ha)
  · exact hS i a (by simpa only [Function.update_of_ne h] using ha)

private theorem residual_path (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (s : tm.Stmt) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hw : stmtWrites s ⊆ (↑(U.toFinset) : Set (Sigma tm.Γ)))
    (hs : StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ)) S) :
    ∃ n ≤ stmtSteps s, ForwardPath (TableStep (machineRows tm U))
      (residualCfg tm s v S) n (encodeCfg tm (Turing.TM2.stepAux s v S)) := by
  induction s generalizing v S with
  | push k f s ih =>
    obtain ⟨n, hn, hp⟩ := ih v _ (fun _ h => hw (Or.inr h))
      (stackSupport_push hs k (f v) (hw (Or.inl (Set.mem_range_self v))))
    exact ⟨n + 1, Nat.succ_le_succ hn,
      .cons ((residual_step tm U (.push k f s) v S hs _).mpr rfl) hp⟩
  | peek k f s ih =>
    obtain ⟨n, hn, hp⟩ := ih (f v (S k).head?) S hw hs
    exact ⟨n + 1, Nat.succ_le_succ hn,
      .cons ((residual_step tm U (.peek k f s) v S hs _).mpr rfl) hp⟩
  | pop k f s ih =>
    obtain ⟨n, hn, hp⟩ := ih (f v (S k).head?) _ hw (stackSupport_pop hs k)
    exact ⟨n + 1, Nat.succ_le_succ hn,
      .cons ((residual_step tm U (.pop k f s) v S hs _).mpr rfl) hp⟩
  | load f s ih =>
    obtain ⟨n, hn, hp⟩ := ih (f v) S hw hs
    exact ⟨n + 1, Nat.succ_le_succ hn,
      .cons ((residual_step tm U (.load f s) v S hs _).mpr rfl) hp⟩
  | branch f s t ihs iht =>
    cases h : f v
    · obtain ⟨n, hn, hp⟩ := iht v S (fun _ h => hw (Or.inr h)) hs
      have he := (residual_step tm U (.branch f s t) v S hs _).mpr rfl
      refine ⟨n + 1, Nat.succ_le_succ (hn.trans (le_max_right _ _)), ?_⟩
      simp only [residualNext, h] at he
      simpa only [Turing.TM2.stepAux, h, Bool.cond_false] using ForwardPath.cons he hp
    · obtain ⟨n, hn, hp⟩ := ihs v S (fun _ h => hw (Or.inl h)) hs
      have he := (residual_step tm U (.branch f s t) v S hs _).mpr rfl
      refine ⟨n + 1, Nat.succ_le_succ (hn.trans (le_max_left _ _)), ?_⟩
      simp only [residualNext, h] at he
      simpa only [Turing.TM2.stepAux, h, Bool.cond_true] using ForwardPath.cons he hp
  | goto f => exact ⟨1, le_rfl, .cons ((residual_step tm U (.goto f) v S hs _).mpr rfl) .nil⟩
  | halt => exact ⟨1, le_rfl, .cons ((residual_step tm U .halt v S hs _).mpr rfl) .nil⟩

private inductive MachineView (tm : Turing.FinTM2) (U : Set (Sigma tm.Γ)) :
    tm.Cfg → TableCfg tm.K (Sigma tm.Γ) (MachinePC tm) → Prop
  | entry (c) : StackSupport U c.stk → MachineView tm U c (encodeCfg tm c)
  | residual (s v S) : stmtWrites s ⊆ U → StackSupport U S →
      MachineView tm U (Turing.TM2.stepAux s v S) (residualCfg tm s v S)

private theorem residual_view (tm : Turing.FinTM2) (U : Set (Sigma tm.Γ))
    (s : tm.Stmt) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hw : stmtWrites s ⊆ U) (hs : StackSupport U S) :
    MachineView tm U (Turing.TM2.stepAux s v S) (residualNext tm s v S) := by
  cases s with
  | push k f s =>
    exact .residual _ _ _ (fun _ h => hw (Or.inr h))
      (stackSupport_push hs k (f v) (hw (Or.inl (Set.mem_range_self v))))
  | peek k f s => exact .residual s (f v (S k).head?) S hw hs
  | pop k f s => exact .residual s (f v (S k).head?) _ hw (stackSupport_pop hs k)
  | load f s => exact .residual s (f v) S hw hs
  | branch f s t =>
    cases h : f v
    · rw [residualNext, Turing.TM2.stepAux, h]
      exact .residual t v S (fun _ a => hw (Or.inr a)) hs
    · rw [residualNext, Turing.TM2.stepAux, h]
      exact .residual s v S (fun _ a => hw (Or.inl a)) hs
  | goto f => exact .entry ⟨some (f v), v, S⟩ hs
  | halt => exact .entry ⟨none, v, S⟩ hs

private theorem machineView_step (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ))
    (hw : ∀ l, stmtWrites (tm.m l) ⊆ (↑(U.toFinset) : Set (Sigma tm.Γ)))
    {c : tm.Cfg} {u d : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm)}
    (hu : MachineView tm (↑(U.toFinset) : Set (Sigma tm.Γ)) c u)
    (hd : TableStep (machineRows tm U) u d) :
    ∃ c', (c' = c ∨ tm.step c = some c') ∧
      MachineView tm (↑(U.toFinset) : Set (Sigma tm.Γ)) c' d := by
  cases hu with
  | entry c hc =>
    obtain ⟨l, hl, rfl⟩ := (entry_step tm U c d).mp hd
    refine ⟨_, Or.inr ?_, .residual _ _ _ (hw l) hc⟩
    rcases c with ⟨p, v, S⟩
    change p = some l at hl
    subst p
    rfl
  | residual s v S hw' hs =>
    cases (residual_step tm U s v S hs d).mp hd
    exact ⟨_, Or.inl rfl, residual_view tm _ s v S hw' hs⟩

private theorem Path.trans {C : Type} {step : C → C → Prop} {u v w : C} {m n : ℕ}
    (hp : Path step u m v) (hq : Path step v n w) : Path step u (m + n) w := by
  induction hq with
  | nil => exact hp
  | snoc _ h ih => exact ih.snoc h

private theorem ForwardPath.toPath {C : Type} {step : C → C → Prop} {u v : C} {n : ℕ}
    (h : ForwardPath step u n v) : Path step u n v := by
  induction h with
  | nil => exact .nil
  | @cons u v w n he _ ih =>
    simpa only [Nat.zero_add, Nat.one_add] using (Path.nil.snoc he).trans ih

private theorem encodeCfg_injective (tm : Turing.FinTM2) : Function.Injective (encodeCfg tm) := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  have he := Prod.mk.inj h
  have hl := Sum.inl.inj (Prod.mk.inj he.1).1
  have hv := (Prod.mk.inj he.1).2
  have hS : S = S' := by
    funext k
    exact (List.map_injective_iff.mpr sigma_mk_injective) (congrFun he.2 k)
  cases hl
  cases hv
  cases hS
  rfl

private theorem machineView_entry_iff (tm : Turing.FinTM2) (U : Set (Sigma tm.Γ))
    {c d : tm.Cfg} (h : MachineView tm U c (encodeCfg tm d)) : c = d := by
  generalize he : encodeCfg tm d = u at h
  cases h with
  | entry c _ => exact encodeCfg_injective tm he.symm
  | residual s v S _ _ =>
    have hd : Sum.inl d.l = Sum.inr s := congrArg (fun t => t.1.1) he
    cases hd

private theorem table_path_view (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ))
    (hw : ∀ l, stmtWrites (tm.m l) ⊆ (↑U.toFinset : Set (Sigma tm.Γ)))
    {c : tm.Cfg} (hc : StackSupport (↑U.toFinset : Set (Sigma tm.Γ)) c.stk)
    {t : TableCfg tm.K (Sigma tm.Γ) (MachinePC tm)} {m : ℕ}
    (p : Path (TableStep (machineRows tm U)) (encodeCfg tm c) m t) :
    ∃ (d : tm.Cfg) (n : ℕ), n ≤ m ∧ Path (fun v w => tm.step v = some w) c n d ∧
      MachineView tm (↑U.toFinset : Set (Sigma tm.Γ)) d t := by
  induction p with
  | nil => exact ⟨_, 0, le_rfl, .nil, .entry _ hc⟩
  | snoc _ hd ih =>
    obtain ⟨d, n, hn, hp, hv⟩ := ih
    obtain ⟨d', h | h, hd'⟩ := machineView_step tm U hw hv hd
    · subst d'
      exact ⟨d, n, hn.trans (Nat.le_succ _), hp, hd'⟩
    · exact ⟨d', n + 1, Nat.succ_le_succ hn, hp.snoc h, hd'⟩

private theorem machineTable_paths (tm : Turing.FinTM2)
    [DecidableEq (Sigma tm.Γ)] (extra : List (Sigma tm.Γ)) :
    ∃ (U : List (Sigma tm.Γ)) (B : ℕ),
      (∀ a ∈ extra, a ∈ U.toFinset) ∧
      (∀ l, stmtWrites (tm.m l) ⊆ (↑(U.toFinset) : Set (Sigma tm.Γ))) ∧
      (∀ x, StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ)) (Turing.initList tm x).stk) ∧
      ∀ x (d : tm.Cfg),
        (∀ n, Path (fun c d => tm.step c = some d) (Turing.initList tm x) n d →
          ∃ m ≤ n * B, Path (TableStep (machineRows tm U))
            (encodeCfg tm (Turing.initList tm x)) m (encodeCfg tm d)) ∧
        (∀ m, Path (TableStep (machineRows tm U))
          (encodeCfg tm (Turing.initList tm x)) m (encodeCfg tm d) →
          ∃ n ≤ m, Path (fun c d => tm.step c = some d) (Turing.initList tm x) n d) := by
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  let inputs := Set.range (fun a : tm.Γ tm.k₀ => Sigma.mk tm.k₀ a)
  let writes := ⋃ l, stmtWrites (tm.m l)
  let V := (inputs ∪ writes) ∪ (↑extra.toFinset : Set (Sigma tm.Γ))
  have hU : V.Finite := ((Set.finite_range _).union
    (Set.finite_iUnion (fun l => stmtWrites_finite (tm.m l)))).union (Finset.finite_toSet _)
  let U := hU.toFinset.toList
  have hset : (↑(U.toFinset) : Set (Sigma tm.Γ)) = V := by
    ext a
    simp [U]
  let B := Finset.univ.sup (fun l : tm.Λ => stmtSteps (tm.m l)) + 1
  have hB (l : tm.Λ) : stmtSteps (tm.m l) + 1 ≤ B :=
    Nat.succ_le_succ (Finset.le_sup (f := fun l => stmtSteps (tm.m l)) (Finset.mem_univ l))
  have hw (l : tm.Λ) : stmtWrites (tm.m l) ⊆ (↑(U.toFinset) : Set (Sigma tm.Γ)) := by
    rw [hset]
    exact fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))
  have hi (x) : StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ))
      (Turing.initList tm x).stk := by
    rw [hset]
    intro k a ha
    by_cases h : k = tm.k₀
    · subst k
      exact Or.inl (Or.inl (Set.mem_range_self a))
    · simp [Turing.initList, h] at ha
  have forward (x) {d : tm.Cfg} {n : ℕ}
      (p : Path (fun c d => tm.step c = some d) (Turing.initList tm x) n d) :
      StackSupport (↑(U.toFinset) : Set (Sigma tm.Γ)) d.stk ∧
      ∃ m ≤ n * B, Path (TableStep (machineRows tm U))
        (encodeCfg tm (Turing.initList tm x)) m (encodeCfg tm d) := by
    induction p with
    | nil => exact ⟨hi x, 0, Nat.zero_le _, .nil⟩
    | @snoc n c d _ he ih =>
      obtain ⟨hc, m, hm, hp⟩ := ih
      rcases c with ⟨l, v, S⟩
      cases l with
      | none => simp [Turing.FinTM2.step] at he
      | some l =>
        change some (Turing.TM2.stepAux (tm.m l) v S) = some d at he
        cases Option.some.inj he
        obtain ⟨k, hk, hq⟩ := residual_path tm U (tm.m l) v S (hw l) hc
        have hent := (entry_step tm U ⟨some l, v, S⟩ _).mpr ⟨l, rfl, rfl⟩
        refine ⟨stepAux_support _ _ (hw l) _ _ hc, m + (k + 1), ?_,
          hp.trans (ForwardPath.cons hent hq).toPath⟩
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hm ((Nat.succ_le_succ hk).trans (hB l))
  have hextra (a) (ha : a ∈ extra) : a ∈ U.toFinset := by
    change a ∈ (↑U.toFinset : Set (Sigma tm.Γ))
    rw [hset]
    exact Or.inr (List.mem_toFinset.mpr ha)
  refine ⟨U, B, hextra, hw, hi, fun x d => ⟨fun n p => (forward x p).2, ?_⟩⟩
  intro m p
  obtain ⟨c, n, hn, hp, hc⟩ := table_path_view tm U hw (hi x) p
  cases machineView_entry_iff tm _ hc
  exact ⟨n, hn, hp⟩

private def TableOp.scoped {K A P : Type} (alphabet : Set A) (keys : Set P) :
    TableOp K A P → Prop
  | .jump p => p ∈ keys
  | .push _ a p => a ∈ alphabet ∧ p ∈ keys
  | .read _ _ a p => (∀ b ∈ a, b ∈ alphabet) ∧ p ∈ keys

private def TableScoped {K A P : Type} (alphabet : Set A) (keys : Set P)
    (c : TableCfg K A P) : Prop :=
  c.1 ∈ keys ∧ ∀ k a, a ∈ c.2 k → a ∈ alphabet

private noncomputable def pcKeys (tm : Turing.FinTM2) : Finset (MachinePC tm) := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  exact (Finset.univ.disjSum (Finset.univ.biUnion fun l => Turing.TM2.stmts₁ (tm.m l))).product
    Finset.univ

private theorem mem_pcKeys_entry (tm : Turing.FinTM2) (l : Option tm.Λ) (v : tm.σ) :
    ((Sum.inl l, v) : MachinePC tm) ∈ pcKeys tm := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  unfold pcKeys
  apply Finset.mk_mem_product
  · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ l)
  · exact Finset.mem_univ v

private theorem mem_pcKeys_residual (tm : Turing.FinTM2) (s : tm.Stmt) (v : tm.σ) :
    ((Sum.inr s, v) : MachinePC tm) ∈ pcKeys tm ↔
      ∃ l, s ∈ Turing.TM2.stmts₁ (tm.m l) := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  unfold pcKeys
  refine Finset.mem_product.trans ?_
  simp only [Finset.mem_univ, and_true]
  refine Finset.inr_mem_disjSum.trans (Finset.mem_biUnion.trans ?_)
  simp only [Finset.mem_univ, true_and]
  exact Iff.rfl

private theorem stmtWrites_mono {K Λ σ : Type} {Γ : K → Type}
    {t s : Turing.TM2.Stmt Γ Λ σ} (h : t ∈ Turing.TM2.stmts₁ s) :
    stmtWrites t ⊆ stmtWrites s := by
  classical
  induction s with
  | push k f s ih =>
    rcases Finset.mem_insert.mp (by simpa only [Turing.TM2.stmts₁] using h) with rfl | h
    · exact fun _ h => h
    · exact fun a ha => Or.inr (ih h ha)
  | peek k f s ih | pop k f s ih | load f s ih =>
    rcases Finset.mem_insert.mp (by simpa only [Turing.TM2.stmts₁] using h) with rfl | h
    · exact fun _ h => h
    · exact ih h
  | branch f s t ihs iht =>
    rcases Finset.mem_insert.mp (by simpa only [Turing.TM2.stmts₁] using h) with rfl | h
    · exact fun _ h => h
    · rcases Finset.mem_union.mp h with h | h
      · exact fun a ha => Or.inl (ihs h ha)
      · exact fun a ha => Or.inr (iht h ha)
  | goto f | halt =>
    have he := Finset.mem_singleton.mp (by simpa only [Turing.TM2.stmts₁] using h)
    rw [he]

private theorem readRows_scoped (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (k : tm.K) (pop : Bool)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (s : tm.Stmt) (v : tm.σ)
    (hs : ∀ u, ((Sum.inr s, u) : MachinePC tm) ∈ pcKeys tm)
    (op : TableOp tm.K (Sigma tm.Γ) (MachinePC tm)) (hop : op ∈ readRows tm U k pop f s v) :
    op.scoped (↑U.toFinset) (↑(pcKeys tm)) := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
  refine ⟨?_, hs _⟩
  intro a ha
  cases o with
  | none => simp at ha
  | some a' =>
    have h : a' = a := by simpa using ha
    subst a'
    simpa using ho

private theorem machineRows_scoped (tm : Turing.FinTM2) [DecidableEq (Sigma tm.Γ)]
    (U : List (Sigma tm.Γ)) (hw : ∀ l, stmtWrites (tm.m l) ⊆ (↑U.toFinset : Set (Sigma tm.Γ)))
    (p : MachinePC tm) (hp : p ∈ pcKeys tm) (op : TableOp tm.K (Sigma tm.Γ) (MachinePC tm))
    (hop : op ∈ machineRows tm U p) : op.scoped (↑U.toFinset) (↑(pcKeys tm)) := by
  classical
  rcases p with ⟨l | s, v⟩
  · cases l with
    | none => simp [machineRows] at hop
    | some l =>
      have he : op = .jump (.inr (tm.m l), v) := by simpa [machineRows] using hop
      subst op
      exact (mem_pcKeys_residual tm _ _).mpr ⟨l, Turing.TM2.stmts₁_self⟩
  · obtain ⟨l, hl⟩ := (mem_pcKeys_residual tm _ _).mp hp
    have hchild (t : tm.Stmt) (u : tm.σ) (ht : t ∈ Turing.TM2.stmts₁ s) :
        ((Sum.inr t, u) : MachinePC tm) ∈ pcKeys tm :=
      (mem_pcKeys_residual tm _ _).mpr ⟨l, Turing.TM2.stmts₁_trans hl ht⟩
    have hw' : stmtWrites s ⊆ (↑U.toFinset : Set (Sigma tm.Γ)) :=
      (stmtWrites_mono hl).trans (hw l)
    cases s with
    | push k f s =>
      have he : op = .push k ⟨k, f v⟩ (.inr s, v) := by simpa [machineRows] using hop
      subst op
      exact ⟨hw' (Or.inl (Set.mem_range_self v)),
        hchild s v (by rw [Turing.TM2.stmts₁]; exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩
    | peek k f s | pop k f s =>
      exact readRows_scoped tm U k _ f s v
        (fun u => hchild s u (by rw [Turing.TM2.stmts₁]; exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)) op hop
    | load f s =>
      have he : op = .jump (.inr s, f v) := by simpa [machineRows] using hop
      subst op
      exact hchild s _ (by rw [Turing.TM2.stmts₁]; exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    | branch f s t =>
      have he : op = .jump (.inr (cond (f v) s t), v) := by simpa [machineRows] using hop
      subst op
      apply hchild
      cases h : f v
      · change t ∈ Turing.TM2.stmts₁ (.branch f s t)
        rw [Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self)
      · change s ∈ Turing.TM2.stmts₁ (.branch f s t)
        rw [Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self)
    | goto f =>
      have he : op = .jump (.inl (some (f v)), v) := by simpa [machineRows] using hop
      subst op
      exact mem_pcKeys_entry tm _ _
    | halt =>
      have he : op = .jump (.inl none, v) := by simpa [machineRows] using hop
      subst op
      exact mem_pcKeys_entry tm _ _

private structure TableCode {A : Type} (allowed : Set A) where
  encode : A → ℕ
  decode : ℕ → Option A
  size : ℕ
  decode_encode : ∀ a ∈ allowed, decode (encode a) = some a
  encode_decode : ∀ n a, decode n = some a → encode a = n
  decode_large : ∀ n ≥ size, decode n = none

private noncomputable def TableCode.ofFinset {A : Type} (V : Finset A) :
    TableCode (↑V : Set A) := by
  classical
  let E := Fintype.equivFin {a // a ∈ V}
  exact {
    encode := fun a => if h : a ∈ V then (E ⟨a, h⟩).val else V.card
    decode := fun i => if h : i < Fintype.card {a // a ∈ V} then
      some (E.symm ⟨i, h⟩).val else none
    size := Fintype.card {a // a ∈ V}
    decode_encode := fun a ha => by
      change a ∈ V at ha
      rw [dif_pos ha, dif_pos (E ⟨a, ha⟩).isLt]
      exact congrArg (fun a : {a // a ∈ V} => some a.val) (E.symm_apply_apply ⟨a, ha⟩)
    encode_decode := fun n a h => by
      split at h
      next hn =>
        cases Option.some.inj h
        rw [dif_pos (E.symm ⟨n, hn⟩).property]
        exact congrArg Fin.val (E.apply_symm_apply ⟨n, hn⟩)
      next => contradiction
    decode_large := fun _ h => dif_neg (Nat.not_lt.mpr h)
  }

private def TableOp.encode {K A P : Type} {keys : Set P} {symbols : Set A}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys) :
    TableOp K A P → TableOp ℕ ℕ ℕ
  | .jump p => .jump (PC.encode p)
  | .push k a p => .push (KC.encode k) (AC.encode a) (PC.encode p)
  | .read k pop a p => .read (KC.encode k) pop (a.map AC.encode) (PC.encode p)

private def encodeStacks {K A : Type} {symbols : Set A}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols)
    (S : K → List A) (i : ℕ) : List ℕ :=
  (((KC.decode i).map S).getD []).map AC.encode

private theorem TableCode.encode_inj {A : Type} {U : Set A} (C : TableCode U)
    {a b : A} (ha : a ∈ U) (hb : b ∈ U) (he : C.encode a = C.encode b) : a = b := by
  have h := congrArg C.decode he
  rw [C.decode_encode _ ha, C.decode_encode _ hb] at h
  exact Option.some.inj h

private theorem encodeStacks_at {K A : Type} {symbols : Set A}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (S : K → List A) (k : K) :
    encodeStacks KC AC S (KC.encode k) = (S k).map AC.encode := by
  simp [encodeStacks, KC.decode_encode k (Set.mem_univ k)]

private theorem encodeStacks_update {K A : Type} [DecidableEq K] {symbols : Set A}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols)
    (S : K → List A) (k : K) (w : List A) :
    encodeStacks KC AC (Function.update S k w) =
      Function.update (encodeStacks KC AC S) (KC.encode k) (w.map AC.encode) := by
  funext i
  by_cases hi : i = KC.encode k
  · subst i
    rw [encodeStacks_at, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi]
    unfold encodeStacks
    cases hd : KC.decode i with
    | none => rfl
    | some j =>
      by_cases hj : j = k
      · subst j
        exact (hi (KC.encode_decode _ _ hd).symm).elim
      · simp [hd, Function.update_of_ne hj]

private def encodeTableCfg {K A P : Type} {keys : Set P} {symbols : Set A}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (c : TableCfg K A P) : TableCfg ℕ ℕ ℕ :=
  (PC.encode c.1, encodeStacks KC AC c.2)

private theorem TableCode.option_inj {A : Type} {U : Set A} (C : TableCode U)
    {a b : Option A} (ha : ∀ x ∈ a, x ∈ U) (hb : ∀ x ∈ b, x ∈ U) :
    a.map C.encode = b.map C.encode ↔ a = b := by
  constructor
  · intro h
    cases a with
    | none => cases b <;> simp_all
    | some a =>
      cases b with
      | none => simp at h
      | some b =>
        simp only [Option.map_some, Option.some.injEq] at h
        exact congrArg some (C.encode_inj (ha a (by simp)) (hb b (by simp)) h)
  · rintro rfl
    rfl

private theorem list_head_mem {A : Type} {a : A} {w : List A} (h : a ∈ w.head?) : a ∈ w := by
  cases w <;> simp_all

private theorem TableOp.run_encode {K A P : Type} [DecidableEq K] [DecidableEq A]
    {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (op : TableOp K A P) (ho : op.scoped symbols keys)
    (S : K → List A) (hs : ∀ k a, a ∈ S k → a ∈ symbols) :
    ((op.encode KC AC PC).run (encodeStacks KC AC S)) =
      (op.run S).map (encodeTableCfg KC AC PC) := by
  cases op with
  | jump p => rfl
  | push k a p =>
    simp only [TableOp.encode, TableOp.run, Option.map_some, encodeTableCfg,
      encodeStacks_at, encodeStacks_update, List.map_cons]
  | read k pop a p =>
    have hh : ((S k).map AC.encode).head? = (S k).head?.map AC.encode := by
      cases S k <;> rfl
    have ht : ((S k).map AC.encode).tail = (S k).tail.map AC.encode := by
      cases S k <;> rfl
    have guard := AC.option_inj (a := (S k).head?) (b := a)
      (fun b hb => hs k b (list_head_mem hb)) ho.1
    simp only [TableOp.encode, TableOp.run, encodeStacks_at, hh, guard]
    by_cases h : (S k).head? = a
    · rw [if_pos h, if_pos h]
      cases pop
      · rfl
      · simp only [eq_self, if_true, Option.map_some, encodeTableCfg, ht, encodeStacks_update]
    · rw [if_neg h, if_neg h]
      rfl

private theorem TableOp.run_scoped {K A P : Type} [DecidableEq K] [DecidableEq A]
    {symbols : Set A} {keys : Set P}
    {op : TableOp K A P} (ho : op.scoped symbols keys)
    {c d : TableCfg K A P} (hc : TableScoped symbols keys c) (he : op.run c.2 = some d) :
    TableScoped symbols keys d := by
  cases op with
  | jump p =>
    cases Option.some.inj he
    exact ⟨ho, hc.2⟩
  | push k a p =>
    cases Option.some.inj he
    refine ⟨ho.2, ?_⟩
    intro i b hb
    by_cases h : i = k
    · subst i
      change b ∈ Function.update c.2 k (a :: c.2 k) k at hb
      rw [Function.update_self] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ho.1
      · exact hc.2 k b hb
    · exact hc.2 i b (by simpa only [Function.update_of_ne h] using hb)
  | read k pop a p =>
    simp only [TableOp.run] at he
    split at he
    next =>
      cases Option.some.inj he
      refine ⟨ho.2, ?_⟩
      cases pop
      · exact hc.2
      · intro i b hb
        change b ∈ Function.update c.2 k (c.2 k).tail i at hb
        by_cases h : i = k
        · subst i
          rw [Function.update_self] at hb
          exact hc.2 k b (List.mem_of_mem_tail hb)
        · exact hc.2 i b (by simpa only [Function.update_of_ne h] using hb)
    next => contradiction

private theorem TableCode.list_inj {A : Type} {U : Set A} (C : TableCode U)
    {a b : List A} (ha : ∀ x ∈ a, x ∈ U) (hb : ∀ x ∈ b, x ∈ U)
    (he : a.map C.encode = b.map C.encode) : a = b := by
  induction a generalizing b with
  | nil => simpa using he
  | cons a w ih =>
    cases b with
    | nil => simp at he
    | cons b t =>
      simp only [List.map_cons, List.cons.injEq] at he
      have h := C.encode_inj (ha a (by simp)) (hb b (by simp)) he.1
      rw [h, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) he.2]

private theorem encodeTableCfg_inj {K A P : Type} {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    {c d : TableCfg K A P} (hc : TableScoped symbols keys c) (hd : TableScoped symbols keys d)
    (h : encodeTableCfg KC AC PC c = encodeTableCfg KC AC PC d) : c = d := by
  apply Prod.ext
  · exact PC.encode_inj hc.1 hd.1 (congrArg Prod.fst h)
  · funext k
    have he := congrFun (congrArg Prod.snd h) (KC.encode k)
    change encodeStacks KC AC c.2 (KC.encode k) = encodeStacks KC AC d.2 (KC.encode k) at he
    rw [encodeStacks_at, encodeStacks_at] at he
    exact AC.list_inj (hc.2 k) (hd.2 k) he

private def serializeTable {K A P : Type} {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (rows : P → List (TableOp K A P)) : List (ℕ × TableOp ℕ ℕ ℕ) :=
  (List.range PC.size).flatMap (fun i =>
    ((PC.decode i).map (fun p => (rows p).map
      (fun op => (i, op.encode KC AC PC)))).getD [])

private def serializedRows (table : List (ℕ × TableOp ℕ ℕ ℕ)) (i : ℕ) : List (TableOp ℕ ℕ ℕ) :=
  table.filterMap (fun row => if row.1 = i then some row.2 else none)

private theorem serializedRows_spec {K A P : Type} {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (rows : P → List (TableOp K A P)) {p : P} (hp : p ∈ keys) (op : TableOp ℕ ℕ ℕ) :
    op ∈ serializedRows (serializeTable KC AC PC rows) (PC.encode p) ↔
      ∃ r ∈ rows p, r.encode KC AC PC = op := by
  have hp' : PC.encode p < PC.size := by
    by_contra h
    have he := PC.decode_large (PC.encode p) (Nat.le_of_not_gt h)
    rw [PC.decode_encode p hp] at he
    contradiction
  simp only [serializedRows, List.mem_filterMap, serializeTable, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ⟨⟨i, o⟩, ⟨j, _, hj⟩, he⟩
    split at he
    next hi =>
      change i = PC.encode p at hi
      subst i
      have ho : o = op := Option.some.inj he
      subst o
      cases hd : PC.decode j with
      | none => simp [hd] at hj
      | some q =>
        simp only [hd, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at hj
        obtain ⟨r, hr, hi, he⟩ := hj
        subst j
        rw [PC.decode_encode p hp] at hd
        cases Option.some.inj hd
        exact ⟨r, hr, he⟩
    next => contradiction
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(PC.encode p, r.encode KC AC PC), ⟨PC.encode p, hp', by
      simp only [PC.decode_encode p hp, Option.map_some, Option.getD_some, List.mem_map]
      exact ⟨r, hr, rfl⟩⟩, by simp⟩

private theorem serialized_step {K A P : Type} [DecidableEq K] [DecidableEq A]
    {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (rows : P → List (TableOp K A P))
    (hw : ∀ p ∈ keys, ∀ op ∈ rows p, op.scoped symbols keys)
    {c : TableCfg K A P} (hc : TableScoped symbols keys c) (t : TableCfg ℕ ℕ ℕ) :
    TableStep (serializedRows (serializeTable KC AC PC rows)) (encodeTableCfg KC AC PC c) t ↔
      ∃ d, TableStep rows c d ∧ TableScoped symbols keys d ∧ t = encodeTableCfg KC AC PC d := by
  constructor
  · rintro ⟨op, ho, he⟩
    obtain ⟨r, hr, rfl⟩ := (serializedRows_spec KC AC PC rows hc.1 op).mp ho
    change ((r.encode KC AC PC).run (encodeStacks KC AC c.2)) = some t at he
    have hv := hw c.1 hc.1 r hr
    rw [TableOp.run_encode KC AC PC r hv _ hc.2] at he
    cases h : r.run c.2 with
    | none => simp [h] at he
    | some d =>
      rw [h, Option.map_some] at he
      exact ⟨d, ⟨r, hr, h⟩, TableOp.run_scoped hv hc h, (Option.some.inj he).symm⟩
  · rintro ⟨d, ⟨r, hr, he⟩, _, rfl⟩
    refine ⟨r.encode KC AC PC, (serializedRows_spec KC AC PC rows hc.1 _).mpr ⟨r, hr, rfl⟩, ?_⟩
    exact (TableOp.run_encode KC AC PC r (hw c.1 hc.1 r hr) _ hc.2).trans
      (by rw [he]; rfl)

private theorem serialized_paths {K A P : Type} [DecidableEq K] [DecidableEq A]
    {symbols : Set A} {keys : Set P}
    (KC : TableCode (Set.univ : Set K)) (AC : TableCode symbols) (PC : TableCode keys)
    (rows : P → List (TableOp K A P))
    (hw : ∀ p ∈ keys, ∀ op ∈ rows p, op.scoped symbols keys)
    {c : TableCfg K A P} (hc : TableScoped symbols keys c)
    {n : ℕ} {t : TableCfg ℕ ℕ ℕ} :
    Path (TableStep (serializedRows (serializeTable KC AC PC rows)))
      (encodeTableCfg KC AC PC c) n t ↔
      ∃ d, Path (TableStep rows) c n d ∧ TableScoped symbols keys d ∧
        t = encodeTableCfg KC AC PC d := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨c, .nil, hc, rfl⟩
    | snoc _ he ih =>
      obtain ⟨d, hd, hv, rfl⟩ := ih
      obtain ⟨e, ht, hv', rfl⟩ := (serialized_step KC AC PC rows hw hv _).mp he
      exact ⟨e, hd.snoc ht, hv', rfl⟩
  · rintro ⟨d, hd, _, rfl⟩
    suffices ∀ {n d}, Path (TableStep rows) c n d →
        TableScoped symbols keys d ∧
          Path (TableStep (serializedRows (serializeTable KC AC PC rows)))
            (encodeTableCfg KC AC PC c) n (encodeTableCfg KC AC PC d) from (this hd).2
    intro n d hp
    induction hp with
    | nil => exact ⟨hc, .nil⟩
    | snoc _ he ih =>
      obtain ⟨r, hr, hs⟩ := he
      have hv := TableOp.run_scoped (hw _ ih.1.1 r hr) ih.1 hs
      exact ⟨hv, ih.2.snoc ((serialized_step KC AC PC rows hw ih.1 _).mpr
        ⟨_, ⟨r, hr, hs⟩, hv, rfl⟩)⟩

private def tableInput (pc stack : ℕ) (tag : Bool → ℕ) (w : Word) : TableCfg ℕ ℕ ℕ :=
  (pc, fun j => if j = stack then w.map tag else [])

private theorem encodeInit (tm : Turing.FinTM2)
    {keys : Set (MachinePC tm)} {symbols : Set (Sigma tm.Γ)}
    (KC : TableCode (Set.univ : Set tm.K)) (AC : TableCode symbols) (PC : TableCode keys)
    (tag : Bool → tm.Γ tm.k₀) (w : Word) :
    encodeTableCfg KC AC PC (encodeCfg tm (Turing.initList tm (w.map tag))) =
      tableInput (PC.encode (.inl (some tm.main), tm.initialState)) (KC.encode tm.k₀)
        (fun b => AC.encode ⟨tm.k₀, tag b⟩) w := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  change encodeStacks KC AC (stackSymbols (Turing.initList tm (w.map tag)).stk) j =
    if j = KC.encode tm.k₀ then List.map (fun b => AC.encode ⟨tm.k₀, tag b⟩) w else []
  by_cases hj : j = KC.encode tm.k₀
  · subst j
    rw [encodeStacks_at, if_pos rfl]
    simp [stackSymbols, Turing.initList, List.map_map, Function.comp_def]
  · rw [if_neg hj]
    unfold encodeStacks
    cases hd : KC.decode j with
    | none => rfl
    | some k =>
      have hk : k ≠ tm.k₀ := fun h => hj (h ▸ (KC.encode_decode _ _ hd).symm)
      simp [hd, stackSymbols, Turing.initList, hk]

private theorem outCode_of_halt (tm : Turing.FinTM2)
    {keys : Set (MachinePC tm)} {symbols : Set (Sigma tm.Γ)}
    (KC : TableCode (Set.univ : Set tm.K)) (AC : TableCode symbols) (PC : TableCode keys)
    (symbol : tm.Γ tm.k₁) :
    (encodeTableCfg KC AC PC (encodeCfg tm (Turing.haltList tm [symbol]))).2
        (KC.encode tm.k₁) = [AC.encode ⟨tm.k₁, symbol⟩] := by
  change encodeStacks KC AC (stackSymbols (Turing.haltList tm [symbol]).stk) (KC.encode tm.k₁) = _
  rw [encodeStacks_at]
  simp [stackSymbols, Turing.haltList]

private theorem Path.reaches {C : Type} {step : C → Option C} {u v : C} {n : ℕ}
    (p : Path (fun a b => step a = some b) u n v) : StateTransition.Reaches step u v := by
  induction p with
  | nil => exact .refl
  | snoc _ hs ih => exact ih.tail hs

private theorem Path.terminal_unique {C : Type} {step : C → Option C} {u v w : C} {m n : ℕ}
    (p : Path (fun a b => step a = some b) u m v) (hv : step v = none)
    (q : Path (fun a b => step a = some b) u n w) (hw : step w = none) : v = w :=
  Part.mem_unique (StateTransition.mem_eval.mpr ⟨p.reaches, hv⟩)
    (StateTransition.mem_eval.mpr ⟨q.reaches, hw⟩)

private structure BoolTable where
  program : List (ℕ × TableOp ℕ ℕ ℕ)
  start : ℕ
  stop : ℕ
  inputStack : ℕ
  outputStack : ℕ
  bit : Bool → ℕ
  yes : ℕ

private def BoolTable.initial (P : BoolTable) (w : Word) : TableCfg ℕ ℕ ℕ :=
  tableInput P.start P.inputStack P.bit w

private abbrev BoolTable.step (P : BoolTable) :=
  TableStep (serializedRows P.program)

private def BoolTable.accepts (P : BoolTable) (c : TableCfg ℕ ℕ ℕ) : Prop :=
  c.1 = P.stop ∧ c.2 P.outputStack = [P.yes]

private theorem boolTable_of_polytime {X : Type} (enc : X → Word) (f : X → Bool)
    (h : Turing.TM2ComputableInPolyTime enc (fun b => [b]) f) :
    ∃ (P : BoolTable) (bound : Polynomial ℕ),
      ∀ x : X,
        (f x = true → ∃ n ≤ bound.eval (enc x).length, ∃ t,
          Path P.step (P.initial (enc x)) n t ∧ P.accepts t) ∧
        (∀ n t, Path P.step (P.initial (enc x)) n t → P.accepts t → f x = true) := by
  classical
  let tm := h.tm
  letI : Fintype tm.K := tm.kFin
  let input := fun b => Sigma.mk tm.k₀ (h.inputAlphabet.symm b)
  let output := fun b => Sigma.mk tm.k₁ (h.outputAlphabet.symm b)
  obtain ⟨U, B, houtput, hw, hi, hm⟩ := machineTable_paths tm [output false, output true]
  have hout (b : Bool) : output b ∈ (↑U.toFinset : Set (Sigma tm.Γ)) :=
    houtput _ (by cases b <;> simp)
  let KC : TableCode (Set.univ : Set tm.K) := by
    rw [← Finset.coe_univ]
    exact TableCode.ofFinset Finset.univ
  let AC := TableCode.ofFinset U.toFinset
  let PC := TableCode.ofFinset (pcKeys tm)
  let P : BoolTable :=
    ⟨serializeTable KC AC PC (machineRows tm U), PC.encode (.inl (some tm.main), tm.initialState),
      PC.encode (.inl none, tm.initialState), KC.encode tm.k₀, KC.encode tm.k₁,
      fun b => AC.encode (input b), AC.encode (output true)⟩
  let init (x : X) := Turing.initList tm ((enc x).map h.inputAlphabet.symm)
  let done (b : Bool) := Turing.haltList tm [h.outputAlphabet.symm b]
  have hin (x) : TableScoped (↑U.toFinset) (↑(pcKeys tm)) (encodeCfg tm (init x)) := by
    refine ⟨mem_pcKeys_entry tm _ _, ?_⟩
    intro k a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hi _ k b hb
  have hdone (b : Bool) : TableScoped (↑U.toFinset) (↑(pcKeys tm)) (encodeCfg tm (done b)) := by
    refine ⟨mem_pcKeys_entry tm _ _, ?_⟩
    intro k a ha
    by_cases hk : k = tm.k₁
    · subst k
      have he : a = output b := by simpa [encodeCfg, stackSymbols, done, Turing.haltList, output] using ha
      rw [he]
      exact hout b
    · simp [encodeCfg, stackSymbols, done, Turing.haltList, hk] at ha
  have hinit (x) : encodeTableCfg KC AC PC (encodeCfg tm (init x)) = P.initial (enc x) :=
    encodeInit tm KC AC PC h.inputAlphabet.symm (enc x)
  have hstep (p : MachinePC tm) (hp : p ∈ (↑(pcKeys tm) : Set (MachinePC tm)))
      (op) (ho : op ∈ machineRows tm U p) := machineRows_scoped tm U hw p hp op ho
  have hcorrect (x) : ∃ k ≤ h.time.eval (enc x).length,
      Path (fun a b => tm.step a = some b) (init x) k (done (f x)) := by
    have hr := h.outputsFun x
    exact ⟨hr.steps, hr.steps_le_m, path_of_iterate tm.step _ _ _ hr.evals_in_steps⟩
  refine ⟨P, h.time * Polynomial.C B, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨k, hk, hr⟩ := hcorrect x
    obtain ⟨m, hm, hp⟩ := ((hm _ (done (f x))).1 k hr)
    have ht := (serialized_paths KC AC PC (machineRows tm U) hstep (hin x)).mpr
      ⟨_, hp, hdone (f x), rfl⟩
    rw [hinit] at ht
    refine ⟨m, ?_, encodeTableCfg KC AC PC (encodeCfg tm (done (f x))), ht, rfl, ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact hm.trans (Nat.mul_le_mul_right B hk)
    · change _ = [AC.encode (output true)]
      rw [hx]
      exact outCode_of_halt tm KC AC PC _
  · intro n t ht ha
    rw [← hinit] at ht
    obtain ⟨d, hd, hv, rfl⟩ :=
      (serialized_paths KC AC PC (machineRows tm U) hstep (hin x)).mp ht
    have he : d.1 = (.inl none, tm.initialState) :=
      PC.encode_inj hv.1 (mem_pcKeys_entry tm none tm.initialState) ha.1
    obtain ⟨c, k, _, hc, hview⟩ := table_path_view tm U hw (hi _) hd
    cases hview with
    | residual s v S _ _ =>
      have hn : Sum.inr s = (Sum.inl none : Option tm.Λ ⊕ tm.Stmt) := congrArg Prod.fst he
      cases hn
    | entry c _ =>
      have hl : c.l = none := Sum.inl.inj (congrArg Prod.fst he)
      obtain ⟨j, _, hj⟩ := hcorrect x
      have heq : c = done (f x) := hc.terminal_unique
        (by rcases c with ⟨l, v, S⟩; change l = none at hl; subst l; rfl) hj rfl
      subst c
      have hy := ha.2
      change (encodeTableCfg KC AC PC (encodeCfg tm (done (f x)))).2 (KC.encode tm.k₁) =
        [AC.encode (output true)] at hy
      change (encodeTableCfg KC AC PC (encodeCfg tm
        (Turing.haltList tm [h.outputAlphabet.symm (f x)]))).2 (KC.encode tm.k₁) = _ at hy
      rw [outCode_of_halt] at hy
      have htag : output (f x) = output true :=
        AC.encode_inj (hout _) (hout _) (List.cons.inj hy).1
      exact h.outputAlphabet.symm.injective (sigma_mk_injective htag)

private theorem polynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro u v huv
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k a =>
    simpa only [Polynomial.eval_monomial] using
      Nat.mul_le_mul_left a (Nat.pow_le_pow_left huv k)

private theorem inNP_boolTable {K : Language Bool} (hK : InNP K) :
    ∃ (P : BoolTable) (certificateBound runBound : Polynomial ℕ),
      ∀ x : Word,
        (x ∈ K → ∃ certificate : Word, certificate.length ≤ certificateBound.eval x.length ∧
          ∃ n ≤ runBound.eval x.length, ∃ t,
            Path P.step (P.initial (encodePair (x, certificate))) n t ∧ P.accepts t) ∧
        (∀ (certificate : Word) (n : ℕ) (t : TableCfg ℕ ℕ ℕ),
          certificate.length ≤ certificateBound.eval x.length →
          Path P.step (P.initial (encodePair (x, certificate))) n t → P.accepts t → x ∈ K) := by
  obtain ⟨verify, cap, ⟨hV⟩, hK⟩ := hK
  obtain ⟨P, bound, hP⟩ := boolTable_of_polytime encodePair verify hV
  refine ⟨P, cap, bound.comp (2 * Polynomial.X + 1 + cap), fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨c, hc, hv⟩ := (hK x).mp hx
    obtain ⟨n, hn, t, ht, ha⟩ := (hP (x, c)).1 hv
    refine ⟨c, hc, n, ?_, t, ht, ha⟩
    rw [Polynomial.eval_comp]
    refine hn.trans (polynomial_eval_mono bound ?_)
    rw [length_encodePair]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega
  · intro c n t hc ht ha
    exact (hK x).mpr ⟨c, hc, (hP (x, c)).2 n t ht ha⟩

-- Records are newest first. A pop clears the live bit without changing
-- the record boundaries, so a single scan from the newest end can service any stack.
private structure StackRecord where
  stack : ℕ
  symbol : ℕ
  live : Bool

private abbrev StackLog := List StackRecord

private def StackRecord.atStack (r : StackRecord) (k : ℕ) : Option ℕ :=
  if r.live ∧ r.stack = k then some r.symbol else none

private def StackLog.decode (L : StackLog) (k : ℕ) : List ℕ :=
  L.filterMap (fun r => r.atStack k)

private theorem StackLog.decode_cons (r : StackRecord) (L : StackLog) (k : ℕ) :
    StackLog.decode (r :: L) k =
      match r.atStack k with
      | none => L.decode k
      | some a => a :: L.decode k := by
  cases h : r.atStack k <;> simp [StackLog.decode, h]

private def StackRecord.width (r : StackRecord) := r.stack + r.symbol + 3

private def StackLog.width (L : StackLog) : ℕ :=
  (L.map StackRecord.width).sum

private def StackLog.scan (k : ℕ) : StackLog → Option ℕ × StackLog
  | [] => (none, [])
  | r :: L =>
    if r.live ∧ r.stack = k then (some r.symbol, { r with live := false } :: L)
    else
      let result := StackLog.scan k L
      (result.1, r :: result.2)

private theorem StackLog.scan_spec (k : ℕ) (L : StackLog) :
    (L.scan k).1 = (L.decode k).head? ∧
      (L.scan k).2.decode = Function.update L.decode k (L.decode k).tail ∧
      (L.scan k).2.width = L.width := by
  induction L with
  | nil =>
    refine ⟨rfl, ?_, rfl⟩
    funext j
    by_cases hj : j = k
    · subst j
      simp [StackLog.decode, StackLog.scan]
    · simp [StackLog.decode, StackLog.scan, Function.update_of_ne hj]
  | cons r L ih =>
    by_cases hr : r.live ∧ r.stack = k
    · simp only [StackLog.scan, if_pos hr, Prod.fst, Prod.snd]
      refine ⟨?_, ?_, rfl⟩
      · simp [StackLog.decode_cons, StackRecord.atStack, hr]
      · funext j
        by_cases hj : j = k
        · subst j
          simp [StackLog.decode_cons, StackRecord.atStack, hr]
        · have hne : r.stack ≠ j := fun he => hj (he.symm.trans hr.2)
          simp [StackLog.decode_cons, StackRecord.atStack, hne, Function.update_of_ne hj]
    · simp only [StackLog.scan, if_neg hr, Prod.fst, Prod.snd]
      refine ⟨?_, ?_, ?_⟩
      · simpa [StackLog.decode_cons, StackRecord.atStack, hr] using ih.1
      · funext j
        have he := congrFun ih.2.1 j
        by_cases hj : j = k
        · subst j
          simpa [StackLog.decode_cons, StackRecord.atStack, hr] using he
        · rw [Function.update_of_ne hj] at he ⊢
          simp only [StackLog.decode_cons, he]
      · simpa [StackLog.width] using congrArg (r.width + ·) ih.2.2

private theorem StackLog.decode_push (L : StackLog) (k a : ℕ) :
    StackLog.decode (⟨k, a, true⟩ :: L) = Function.update L.decode k (a :: L.decode k) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [StackLog.decode_cons, StackRecord.atStack]
  · simp [StackLog.decode_cons, StackRecord.atStack, Ne.symm h, Function.update_of_ne h]

private abbrev LogCfg := ℕ × StackLog

private def LogCfg.decode (c : LogCfg) : TableCfg ℕ ℕ ℕ := (c.1, c.2.decode)

private def TableOp.runLog (L : StackLog) : TableOp ℕ ℕ ℕ → Option LogCfg
  | .jump p => some (p, L)
  | .push k a p => some (p, ⟨k, a, true⟩ :: L)
  | .read k pop a p =>
    let result := L.scan k
    if result.1 = a then some (p, if pop then result.2 else L) else none

private theorem TableOp.runLog_decode (L : StackLog) (op : TableOp ℕ ℕ ℕ) :
    (op.runLog L).map LogCfg.decode = op.run L.decode := by
  cases op with
  | jump p => rfl
  | push k a p => simp [TableOp.runLog, TableOp.run, LogCfg.decode, StackLog.decode_push]
  | read k pop a p =>
    obtain ⟨hh, hs, _⟩ := L.scan_spec k
    by_cases h : (L.decode k).head? = a
    · cases pop <;> simp [TableOp.runLog, TableOp.run, LogCfg.decode, hh, hs, h]
    · simp [TableOp.runLog, TableOp.run, hh, h]

private def TableOp.logGrowth : TableOp ℕ ℕ ℕ → ℕ
  | .push k a _ => k + a + 3
  | _ => 0

private theorem TableOp.runLog_width (L : StackLog) (op : TableOp ℕ ℕ ℕ)
    (d : LogCfg) (h : op.runLog L = some d) :
    d.2.width = L.width + op.logGrowth := by
  cases op with
  | jump p =>
    simp only [TableOp.runLog, Option.some.injEq] at h
    subst d
    simp [TableOp.logGrowth]
  | push k a p =>
    simp only [TableOp.runLog, Option.some.injEq] at h
    subst d
    simp [StackLog.width, StackRecord.width, TableOp.logGrowth, Nat.add_comm]
  | read k pop a p =>
    simp only [TableOp.runLog] at h
    split at h
    · cases pop <;> (simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst d)
      · simp [TableOp.logGrowth]
      · simpa [TableOp.logGrowth] using (L.scan_spec k).2.2
    · contradiction

private def LogStep (P : BoolTable) (c d : LogCfg) : Prop :=
  ∃ op ∈ serializedRows P.program c.1, op.runLog c.2 = some d

private theorem logStep_iff (P : BoolTable) (c : LogCfg) (d : TableCfg ℕ ℕ ℕ) :
    P.step c.decode d ↔ ∃ e, LogStep P c e ∧ e.decode = d := by
  constructor
  · rintro ⟨op, hm, ho⟩
    have he := op.runLog_decode c.2
    change op.run c.2.decode = some d at ho
    rw [ho] at he
    cases h : op.runLog c.2 with
    | none => simp [h] at he
    | some e => exact ⟨e, ⟨op, hm, h⟩, Option.some.inj (by simpa only [h, Option.map_some] using he)⟩
  · rintro ⟨e, ⟨op, hm, ho⟩, rfl⟩
    refine ⟨op, hm, ?_⟩
    change op.run c.2.decode = some e.decode
    rw [← op.runLog_decode, ho]
    rfl

private theorem logPath_iff (P : BoolTable) (c : LogCfg) (n : ℕ) (d : TableCfg ℕ ℕ ℕ) :
    Path P.step c.decode n d ↔ ∃ e, Path (LogStep P) c n e ∧ e.decode = d := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨c, .nil, rfl⟩
    | snoc h hs ih =>
      obtain ⟨e, he, rfl⟩ := ih
      obtain ⟨z, hz, rfl⟩ := (logStep_iff P _ _).mp hs
      exact ⟨z, he.snoc hz, rfl⟩
  · rintro ⟨e, h, rfl⟩
    exact h.map LogCfg.decode (fun a b hab => (logStep_iff P a b.decode).mpr ⟨b, hab, rfl⟩)

private inductive StackCell where
  | live
  | erased
  | tick
  | separator
  | endRecord
  deriving DecidableEq

private instance : Fintype StackCell :=
  Fintype.ofList [.live, .erased, .tick, .separator, .endRecord] (by intro x; cases x <;> simp)

private def StackRecord.tape (r : StackRecord) : List StackCell :=
  (if r.live then .live else .erased) ::
    List.replicate r.stack .tick ++ .separator :: List.replicate r.symbol .tick ++ [.endRecord]

private def StackLog.tape (L : StackLog) : List StackCell := L.flatMap StackRecord.tape

private theorem StackRecord.tape_length (r : StackRecord) : r.tape.length = r.width := by
  simp [StackRecord.tape, StackRecord.width]
  omega

private theorem StackLog.tape_length (L : StackLog) : L.tape.length = L.width := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    change (r.tape ++ StackLog.tape L).length = r.width + StackLog.width L
    rw [List.length_append, r.tape_length, ih]

private theorem StackLog.scan_tape (k : ℕ) (L : StackLog) :
    match (L.scan k).1 with
    | none => (L.scan k).2 = L
    | some a => ∃ before after,
        L.tape = before ++ (StackRecord.mk k a true).tape ++ after ∧
        (L.scan k).2.tape = before ++ (StackRecord.mk k a false).tape ++ after := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    by_cases hr : r.live ∧ r.stack = k
    · rw [StackLog.scan, if_pos hr]
      refine ⟨[], StackLog.tape L, ?_, ?_⟩
      · cases r with
        | mk j a live =>
          obtain ⟨hl, hj⟩ := hr
          change live = true at hl
          change j = k at hj
          subst live
          subst j
          rfl
      · simp [StackLog.tape, hr.2]
    · rw [StackLog.scan, if_neg hr]
      cases h : (StackLog.scan k L).1 with
      | none =>
        rw [h] at ih
        change r :: (StackLog.scan k L).2 = r :: L
        rw [ih]
      | some a =>
        rw [h] at ih
        obtain ⟨before, after, hpre, hpost⟩ := ih
        refine ⟨r.tape ++ before, after, ?_, ?_⟩
        · change r.tape ++ StackLog.tape L = _
          simpa only [List.append_assoc] using congrArg (r.tape ++ ·) hpre
        · change r.tape ++ (StackLog.scan k L).2.tape = _
          simpa only [List.append_assoc] using congrArg (r.tape ++ ·) hpost

private def BoolTable.initialLog (P : BoolTable) (w : Word) : LogCfg :=
  (P.start, w.map fun b => ⟨P.inputStack, P.bit b, true⟩)

private theorem BoolTable.initialLog_decode (P : BoolTable) (w : Word) :
    (P.initialLog w).decode = P.initial w := by
  apply Prod.ext
  · rfl
  · funext k
    change StackLog.decode (w.map fun b => ⟨P.inputStack, P.bit b, true⟩) k =
      if k = P.inputStack then w.map P.bit else []
    induction w with
    | nil => split <;> rfl
    | cons b w ih =>
      by_cases hk : k = P.inputStack
      · subst k
        simp [StackLog.decode_cons, StackRecord.atStack, ih]
      · simp [StackLog.decode_cons, StackRecord.atStack, hk, Ne.symm hk, ih]

private def BoolTable.inputWidth (P : BoolTable) : ℕ :=
  P.inputStack + max (P.bit false) (P.bit true) + 3

private theorem BoolTable.initialLog_width (P : BoolTable) (w : Word) :
    (P.initialLog w).2.width ≤ w.length * P.inputWidth := by
  induction w with
  | nil => simp [BoolTable.initialLog, StackLog.width]
  | cons b w ih =>
    change (P.inputStack + P.bit b + 3) + (P.initialLog w).2.width ≤
      (w.length + 1) * P.inputWidth
    have hb : P.bit b ≤ max (P.bit false) (P.bit true) := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [Nat.succ_mul]
    unfold BoolTable.inputWidth at *
    omega

private def BoolTable.growth (P : BoolTable) : ℕ :=
  (P.program.map fun row => row.2.logGrowth).sum

private theorem nat_le_list_sum {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (by simp)

private theorem logStep_width (P : BoolTable) {c d : LogCfg} (h : LogStep P c d) :
    d.2.width ≤ c.2.width + P.growth := by
  obtain ⟨op, hm, he⟩ := h
  rw [op.runLog_width c.2 d he]
  apply Nat.add_le_add_left
  obtain ⟨⟨q, row⟩, hrow, hr⟩ := List.mem_filterMap.mp hm
  split at hr
  · obtain rfl : row = op := Option.some.inj hr
    exact nat_le_list_sum (List.mem_map.mpr ⟨(q, row), hrow, rfl⟩)
  · contradiction

private theorem logPath_width (P : BoolTable) {c d : LogCfg} {n : ℕ}
    (h : Path (LogStep P) c n d) : d.2.width ≤ c.2.width + n * P.growth := by
  induction h with
  | nil => simp
  | snoc _ h ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (logStep_width P h).trans (Nat.add_le_add_right ih _)

private theorem inNP_logTable {K : Language Bool} (hK : InNP K) :
    ∃ (P : BoolTable) (certificateBound runBound : Polynomial ℕ),
      ∀ x : Word,
        (x ∈ K → ∃ c : Word, c.length ≤ certificateBound.eval x.length ∧
          ∃ n ≤ runBound.eval x.length, ∃ t,
            Path (LogStep P) (P.initialLog (encodePair (x, c))) n t ∧ P.accepts t.decode) ∧
        (∀ (c : Word) (n : ℕ) (t : LogCfg), c.length ≤ certificateBound.eval x.length →
          Path (LogStep P) (P.initialLog (encodePair (x, c))) n t →
          P.accepts t.decode → x ∈ K) := by
  obtain ⟨P, cap, time, hP⟩ := inNP_boolTable hK
  refine ⟨P, cap, time, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨c, hc, n, hn, d, hd, ha⟩ := (hP x).1 hx
    rw [← P.initialLog_decode] at hd
    obtain ⟨e, he, rfl⟩ := (logPath_iff P _ _ _).mp hd
    exact ⟨c, hc, n, hn, e, he, ha⟩
  · intro c n e hc he ha
    apply (hP x).2 c n e.decode hc _ ha
    rw [← P.initialLog_decode]
    exact (logPath_iff P _ _ _).mpr ⟨e, he, rfl⟩

-- Once the generator skips a slot, subsequent slots stay unused.
private inductive WitnessCell where
  | slot
  | bit (value : Bool)
  | delimiter
  deriving DecidableEq, Fintype

private inductive WitnessState where
  | filling (canWrite : Bool)
  | finished
  deriving DecidableEq, Fintype

private inductive WitnessRule : WitnessState → WitnessCell → Bool → WitnessState → WitnessCell → Prop
  | write (b : Bool) : WitnessRule (.filling true) .slot true (.filling true) (.bit b)
  | skip (w : Bool) : WitnessRule (.filling w) .slot true (.filling false) .slot
  | stop (w : Bool) : WitnessRule (.filling w) .delimiter true .finished .delimiter

private theorem witness_slot_step (l r : List WitnessCell) (w : Bool)
    {d : Config WitnessCell WitnessState} :
    Move WitnessRule ⟨l, .filling w, .slot :: r⟩ d →
      d = ⟨l ++ [.slot], .filling false, r⟩ ∨
      w = true ∧ ∃ b, d = ⟨l ++ [.bit b], .filling true, r⟩ := by
  intro h
  cases h with
  | right l r h =>
    cases h with
    | skip => exact Or.inl rfl
    | write b => exact Or.inr ⟨rfl, b, rfl⟩
  | left l r c h => cases h

private theorem witness_stop_step (l r : List WitnessCell) (w : Bool)
    {d : Config WitnessCell WitnessState} :
    Move WitnessRule ⟨l, .filling w, .delimiter :: r⟩ d →
      d = ⟨l ++ [.delimiter], .finished, r⟩ := by
  intro h
  cases h with
  | right l r h => cases h; rfl
  | left l r c h => cases h

private theorem witness_finished_path {l r : List WitnessCell} {n : ℕ}
    {d : Config WitnessCell WitnessState} :
    ForwardPath (Move WitnessRule) ⟨l, .finished, r⟩ n d →
      n = 0 ∧ d = ⟨l, .finished, r⟩ := by
  intro h
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ =>
    cases hs with
    | right l r h => cases h
    | left l r c h => cases h

private def witnessWritten (l : List WitnessCell) (c : Word) (slots : ℕ) (r : List WitnessCell) :
    Config WitnessCell WitnessState :=
  ⟨l ++ c.map WitnessCell.bit ++ List.replicate (slots - c.length) .slot ++ [.delimiter],
    .finished, r⟩

private theorem witness_path_sound (slots : ℕ) (l r : List WitnessCell) (w : Bool)
    {n : ℕ} {d : Config WitnessCell WitnessState}
    (h : ForwardPath (Move WitnessRule) ⟨l, .filling w, List.replicate slots .slot ++ .delimiter :: r⟩ n d)
    (hd : d.state = .finished) :
    ∃ c : Word, (w = false → c = []) ∧ c.length ≤ slots ∧ n = slots + 1 ∧
      d = witnessWritten l c slots r := by
  induction slots generalizing l w n d with
  | zero =>
    cases h with
    | nil => cases hd
    | cons hs ht =>
      obtain rfl := witness_stop_step l r w hs
      obtain ⟨rfl, rfl⟩ := witness_finished_path ht
      exact ⟨[], fun _ => rfl, by simp, rfl, by simp [witnessWritten]⟩
  | succ slots ih =>
    cases h with
    | nil => cases hd
    | cons hs ht =>
      rcases witness_slot_step l _ w hs with he | ⟨rfl, b, he⟩
      · cases he
        obtain ⟨c, hc, _, rfl, rfl⟩ := ih (l ++ [.slot]) false ht hd
        obtain rfl := hc rfl
        refine ⟨[], fun _ => rfl, by simp, rfl, ?_⟩
        simp [witnessWritten, List.replicate_succ, List.append_assoc]
      · cases he
        obtain ⟨c, _, hc, rfl, rfl⟩ := ih (l ++ [.bit b]) true ht hd
        refine ⟨b :: c, by simp, by simpa using Nat.succ_le_succ hc, rfl, ?_⟩
        simp [witnessWritten, List.append_assoc]

private theorem witness_path_complete (slots : ℕ) (l r : List WitnessCell) (w : Bool)
    (c : Word) (hc : c.length ≤ slots) (hw : w = false → c = []) :
    ForwardPath (Move WitnessRule) ⟨l, .filling w, List.replicate slots .slot ++ .delimiter :: r⟩
      (slots + 1) (witnessWritten l c slots r) := by
  induction slots generalizing l w c with
  | zero =>
    obtain rfl : c = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
    have h : ForwardPath (Move WitnessRule) ⟨l, .filling w, .delimiter :: r⟩ 1
        ⟨l ++ [.delimiter], .finished, r⟩ := .cons (.right l r (.stop w)) .nil
    simpa [witnessWritten] using h
  | succ slots ih =>
    cases c with
    | nil =>
      have h := ih (l ++ [.slot]) false [] (by simp) (fun _ => rfl)
      have h' := ForwardPath.cons (.right l (List.replicate slots .slot ++ .delimiter :: r)
        (WitnessRule.skip w)) h
      simpa [witnessWritten, List.replicate_succ, List.append_assoc] using h'
    | cons b c =>
      have hwt : w = true := by
        cases w
        · cases hw rfl
        · rfl
      subst w
      have h := ih (l ++ [.bit b]) true c (Nat.le_of_succ_le_succ hc) (by simp)
      have h' := ForwardPath.cons (.right l (List.replicate slots .slot ++ .delimiter :: r)
        (WitnessRule.write b)) h
      simpa [witnessWritten, List.replicate_succ, List.append_assoc] using h'

private def unaryField (n : ℕ) : Word := List.replicate n true ++ [false]

private def readUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readUnary w).map (fun (n, rest) => (n + 1, rest))

private theorem readUnary_field (n : ℕ) (rest : Word) :
    readUnary (unaryField n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unaryField, List.replicate_succ, List.cons_append, readUnary]
    change (readUnary (unaryField n ++ rest)).map (fun (j, tail) => (j + 1, tail)) = _
    rw [ih]
    rfl

private def readFields : ℕ → Word → Option (List ℕ × Word)
  | 0, w => some ([], w)
  | n + 1, w =>
    match readUnary w with
    | none => none
    | some (field, rest) =>
      match readFields n rest with
      | none => none
      | some (fields, rest) => some (field :: fields, rest)

private theorem readFields_fields (fields : List ℕ) (rest : Word) :
    readFields fields.length (fields.flatMap unaryField ++ rest) = some (fields, rest) := by
  induction fields with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readFields,
      readUnary_field, ih]

private def instructionFields (row : ℕ × TableOp ℕ ℕ ℕ) : List ℕ :=
  match row.2 with
  | .jump target => [row.1, 0, 0, 0, target]
  | .push stack symbol target => [row.1, 1, stack, symbol, target]
  | .read stack pop expected target =>
    [row.1, if pop then 3 else 2, stack, (expected.map Nat.succ).getD 0, target]

private def readInstruction (fields : List ℕ) : Option (ℕ × TableOp ℕ ℕ ℕ) :=
  match fields with
  | [pc, 0, 0, 0, target] => some (pc, .jump target)
  | [pc, 1, stack, symbol, target] => some (pc, .push stack symbol target)
  | [pc, 2, stack, 0, target] => some (pc, .read stack false none target)
  | [pc, 2, stack, symbol + 1, target] => some (pc, .read stack false (some symbol) target)
  | [pc, 3, stack, 0, target] => some (pc, .read stack true none target)
  | [pc, 3, stack, symbol + 1, target] => some (pc, .read stack true (some symbol) target)
  | _ => none

private theorem readInstruction_fields (row : ℕ × TableOp ℕ ℕ ℕ) :
    readInstruction (instructionFields row) = some row := by
  obtain ⟨q, op⟩ := row
  cases op with
  | jump target => rfl
  | push stack symbol target => rfl
  | read stack pop expected target => cases pop <;> cases expected <;> rfl

private def encodeInstruction (row : ℕ × TableOp ℕ ℕ ℕ) : Word :=
  (instructionFields row).flatMap unaryField

private theorem readFields_instruction (row : ℕ × TableOp ℕ ℕ ℕ) (rest : Word) :
    readFields 5 (encodeInstruction row ++ rest) = some (instructionFields row, rest) := by
  have hl : (instructionFields row).length = 5 := by
    obtain ⟨q, op⟩ := row
    cases op <;> rfl
  rw [← hl]
  exact readFields_fields (instructionFields row) rest

private def readProgram : ℕ → Word → Option (List (ℕ × TableOp ℕ ℕ ℕ) × Word)
  | 0, w => some ([], w)
  | n + 1, w =>
    match readFields 5 w with
    | none => none
    | some (fields, rest) =>
      match readInstruction fields, readProgram n rest with
      | some row, some (rows, rest) => some (row :: rows, rest)
      | _, _ => none

private theorem readProgram_program (rows : List (ℕ × TableOp ℕ ℕ ℕ)) (rest : Word) :
    readProgram rows.length (rows.flatMap encodeInstruction ++ rest) = some (rows, rest) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readProgram,
      readFields_instruction, readInstruction_fields, ih]

-- A gap program reads the cell in the direction it is about to travel.
-- This makes a leftward sweep the mirror of a rightward sweep.
private structure GapProgram (A Q : Type) where
  right : Q → Bool
  act : Q → A → Option (Q × A)

private def GapProgram.next {A Q : Type} (P : GapProgram A Q) (c : Config A Q) :
    Option (Config A Q) :=
  if P.right c.state then
    match c.after with
    | [] => none
    | a :: r => (P.act c.state a).map fun (p, b) => ⟨c.before ++ [b], p, r⟩
  else
    match c.before.getLast? with
    | none => none
    | some a => (P.act c.state a).map fun (p, b) => ⟨c.before.dropLast, p, b :: c.after⟩

private abbrev GapStep {A Q : Type} (P : GapProgram A Q) (c d : Config A Q) :=
  P.next c = some d

private theorem gap_right {A Q : Type} {P : GapProgram A Q} {q p : Q} {a b : A}
    (l r : List A) (hdir : P.right q = true) (hact : P.act q a = some (p, b)) :
    GapStep P ⟨l, q, a :: r⟩ ⟨l ++ [b], p, r⟩ := by
  simp [GapStep, GapProgram.next, hdir, hact]

private theorem gap_left {A Q : Type} {P : GapProgram A Q} {q p : Q} {a b : A}
    (l r : List A) (hdir : P.right q = false) (hact : P.act q a = some (p, b)) :
    GapStep P ⟨l ++ [a], q, r⟩ ⟨l, p, b :: r⟩ := by
  simp [GapStep, GapProgram.next, hdir, hact, List.getLast?_append]

private theorem Path.single {A : Type} {step : A → A → Prop} {u v : A} (h : step u v) :
    Path step u 1 v :=
  .snoc .nil h

private theorem gap_scan_right {A Q : Type} {P : GapProgram A Q} {q : Q}
    (hdir : P.right q = true) (f : A → A) (l w r : List A)
    (h : ∀ a ∈ w, P.act q a = some (q, f a)) :
    Path (GapStep P) ⟨l, q, w ++ r⟩ w.length ⟨l ++ w.map f, q, r⟩ := by
  induction w generalizing l with
  | nil => simpa using (Path.nil : Path (GapStep P) ⟨l, q, r⟩ 0 _ )
  | cons a w ih =>
    have h₁ := gap_right l (w ++ r) hdir (h a (by simp))
    have h₂ := ih (l ++ [f a]) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa only [List.cons_append, List.map_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.nil_append, Nat.one_add] using (Path.single h₁).trans h₂

private theorem gap_scan_left {A Q : Type} {P : GapProgram A Q} {q : Q}
    (hdir : P.right q = false) (f : A → A) (l w r : List A)
    (h : ∀ a ∈ w, P.act q a = some (q, f a)) :
    Path (GapStep P) ⟨l ++ w, q, r⟩ w.length ⟨l, q, w.map f ++ r⟩ := by
  induction w generalizing l r with
  | nil => simpa using (Path.nil : Path (GapStep P) ⟨l, q, r⟩ 0 _ )
  | cons a w ih =>
    have h₁ := ih (l ++ [a]) r (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h₂ := gap_left l (w.map f ++ r) hdir (h a (by simp))
    simpa only [List.cons_append, List.map_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.nil_append] using h₁.snoc h₂

private theorem gap_skip_right {A Q : Type} {P : GapProgram A Q} {q : Q}
    (hdir : P.right q = true) (l w r : List A)
    (h : ∀ a ∈ w, P.act q a = some (q, a)) :
    Path (GapStep P) ⟨l, q, w ++ r⟩ w.length ⟨l ++ w, q, r⟩ := by
  simpa using gap_scan_right hdir id l w r h

private theorem gap_skip_left {A Q : Type} {P : GapProgram A Q} {q : Q}
    (hdir : P.right q = false) (l w r : List A)
    (h : ∀ a ∈ w, P.act q a = some (q, a)) :
    Path (GapStep P) ⟨l ++ w, q, r⟩ w.length ⟨l, q, w ++ r⟩ := by
  simpa using gap_scan_left hdir id l w r h

private inductive CompareCell (A : Type) where
  | leftStart
  | tick
  | marked
  | leftEnd
  | rightStart
  | rightEnd
  | payload (a : A)
  deriving DecidableEq

private noncomputable instance {A : Type} [Fintype A] : Fintype (CompareCell A) := by
  classical
  exact Fintype.ofList ([.leftStart, .tick, .marked, .leftEnd, .rightStart, .rightEnd] ++
    Finset.univ.toList.map CompareCell.payload) (by intro x; cases x <;> simp)

private inductive CompareState where
  | start
  | onLeft
  | crossRight (more : Bool)
  | onRight (more : Bool)
  | back
  | rewind (equal : Bool)
  | restoreRight (equal : Bool)
  | crossLeft (equal : Bool)
  | restoreLeft (equal : Bool)
  | done (equal : Bool)
  deriving DecidableEq

private instance : Fintype CompareState :=
  Fintype.ofList [.start, .onLeft, .crossRight false, .crossRight true, .onRight false,
    .onRight true, .back, .rewind false, .rewind true, .restoreRight false, .restoreRight true,
    .crossLeft false, .crossLeft true, .restoreLeft false, .restoreLeft true, .done false,
    .done true] (by intro q; cases q <;> simp)

private def compareProgram (A : Type) : GapProgram (CompareCell A) CompareState where
  right
    | .start | .onLeft | .crossRight _ | .onRight _ => true
    | _ => false
  act
    | .start, .leftStart => some (.onLeft, .leftStart)
    | .onLeft, .marked => some (.onLeft, .marked)
    | .onLeft, .tick => some (.crossRight true, .marked)
    | .onLeft, .leftEnd => some (.crossRight false, .leftEnd)
    | .crossRight b, .rightStart => some (.onRight b, .rightStart)
    | .crossRight b, a => some (.crossRight b, a)
    | .onRight b, .marked => some (.onRight b, .marked)
    | .onRight true, .tick => some (.back, .marked)
    | .onRight false, .tick => some (.rewind false, .tick)
    | .onRight b, .rightEnd => some (.rewind (!b), .rightEnd)
    | .back, .leftStart => some (.start, .leftStart)
    | .back, a => some (.back, a)
    | .rewind b, a => some (.restoreRight b, a)
    | .restoreRight b, .marked => some (.restoreRight b, .tick)
    | .restoreRight b, .rightStart => some (.crossLeft b, .rightStart)
    | .crossLeft b, .leftEnd => some (.restoreLeft b, .leftEnd)
    | .crossLeft b, a => some (.crossLeft b, a)
    | .restoreLeft b, .marked => some (.restoreLeft b, .tick)
    | .restoreLeft b, .tick => some (.restoreLeft b, .tick)
    | .restoreLeft b, .leftStart => some (.done b, .leftStart)
    | _, _ => none

private def marks {A : Type} (n : ℕ) : List (CompareCell A) :=
  List.replicate n .marked

private def ticks {A : Type} (n : ℕ) : List (CompareCell A) :=
  List.replicate n .tick

private theorem mem_marks {A : Type} {n : ℕ} {a : CompareCell A} (h : a ∈ marks n) :
    a = .marked :=
  (List.mem_replicate.mp h).2

private theorem mem_ticks {A : Type} {n : ℕ} {a : CompareCell A} (h : a ∈ ticks n) :
    a = .tick :=
  (List.mem_replicate.mp h).2

private theorem compare_cross_right {A : Type} (more : Bool) (l bridge r : List (CompareCell A))
    (used : ℕ) (h : .rightStart ∉ bridge) :
    Path (GapStep (compareProgram A))
      ⟨l, .crossRight more, bridge ++ (.rightStart :: (marks used ++ r))⟩
      (bridge.length + 1 + used)
      ⟨l ++ bridge ++ [.rightStart] ++ marks used, .onRight more, r⟩ := by
  have h₁ := gap_skip_right (P := compareProgram A) (q := .crossRight more) rfl
    l bridge (.rightStart :: (marks used ++ r)) (by
      intro a ha
      have hne : a ≠ .rightStart := fun he => h (he ▸ ha)
      cases a <;> simp_all [compareProgram])
  have h₂ := gap_right (P := compareProgram A) (q := .crossRight more) (a := .rightStart)
    (l ++ bridge) (marks used ++ r) rfl rfl
  have h₃ := gap_skip_right (P := compareProgram A) (q := .onRight more) rfl
    (l ++ bridge ++ [.rightStart]) (marks used) r (by
      intro a ha
      rw [mem_marks ha]
      rfl)
  simpa only [marks, List.length_replicate] using (h₁.snoc h₂).trans h₃

private theorem compare_back {A : Type} (l w r : List (CompareCell A))
    (h : .leftStart ∉ w) :
    Path (GapStep (compareProgram A)) ⟨l ++ [.leftStart] ++ w, .back, r⟩
      (w.length + 1) ⟨l, .start, .leftStart :: w ++ r⟩ := by
  have h₁ := gap_skip_left (P := compareProgram A) (q := .back) rfl
    (l ++ [.leftStart]) w r (by
      intro a ha
      have hne : a ≠ .leftStart := fun he => h (he ▸ ha)
      cases a <;> simp_all [compareProgram])
  exact h₁.snoc (gap_left (P := compareProgram A) (q := .back) l (w ++ r) rfl rfl)

private theorem compare_restore {A : Type} (equal : Bool) (l gap r : List (CompareCell A))
    (ml xl my : ℕ) (h : .leftEnd ∉ gap) :
    Path (GapStep (compareProgram A))
      ⟨l ++ [.leftStart] ++ marks ml ++ ticks xl ++ [.leftEnd] ++ gap ++ [.rightStart] ++
        marks my, .restoreRight equal, r⟩
      (my + 1 + gap.length + 1 + (ml + xl) + 1)
      ⟨l, .done equal, .leftStart :: ticks (ml + xl) ++ .leftEnd :: gap ++
        .rightStart :: ticks my ++ r⟩ := by
  let l₀ := l ++ [.leftStart]
  let l₁ := l₀ ++ marks ml ++ ticks xl
  let l₂ := l₁ ++ [.leftEnd]
  let l₃ := l₂ ++ gap
  let l₄ := l₃ ++ [.rightStart]
  have h₁ := gap_scan_left (P := compareProgram A) (q := .restoreRight equal) rfl
    (fun _ => .tick) l₄ (marks my) r (by
      intro a ha
      rw [mem_marks ha]
      rfl)
  have h₁' : Path (GapStep (compareProgram A))
      ⟨l₄ ++ marks my, .restoreRight equal, r⟩ my
      ⟨l₄, .restoreRight equal, ticks my ++ r⟩ := by
    simpa only [marks, ticks, List.length_replicate, List.map_replicate] using h₁
  have h₂ := gap_left (P := compareProgram A) (q := .restoreRight equal) (a := .rightStart)
    l₃ (ticks my ++ r) rfl rfl
  have h₃ := gap_skip_left (P := compareProgram A) (q := .crossLeft equal) rfl
    l₂ gap (.rightStart :: (ticks my ++ r)) (by
      intro a ha
      have hne : a ≠ .leftEnd := fun he => h (he ▸ ha)
      cases a <;> simp_all [compareProgram])
  have h₄ := gap_left (P := compareProgram A) (q := .crossLeft equal) (a := .leftEnd)
    l₁ (gap ++ (.rightStart :: (ticks my ++ r))) rfl rfl
  have h₅ := gap_scan_left (P := compareProgram A) (q := .restoreLeft equal) rfl
    (fun _ => .tick) l₀ (marks ml ++ ticks xl)
    (.leftEnd :: (gap ++ (.rightStart :: (ticks my ++ r)))) (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rw [mem_marks ha]
        rfl
      · rw [mem_ticks ha]
        rfl)
  have h₅' : Path (GapStep (compareProgram A))
      ⟨l₁, .restoreLeft equal, .leftEnd :: (gap ++ (.rightStart :: (ticks my ++ r)))⟩
      (ml + xl)
      ⟨l₀, .restoreLeft equal, ticks (ml + xl) ++
        (.leftEnd :: (gap ++ (.rightStart :: (ticks my ++ r))))⟩ := by
    simpa only [l₁, marks, ticks, List.length_append, List.length_replicate, List.map_append,
      List.map_replicate, List.replicate_add, List.append_assoc] using h₅
  have h₆ := gap_left (P := compareProgram A) (q := .restoreLeft equal) (a := .leftStart) l
    (ticks (ml + xl) ++ (.leftEnd :: (gap ++ (.rightStart :: (ticks my ++ r))))) rfl rfl
  simpa only [l₄, l₃, l₂, l₁, l₀, List.append_assoc, List.cons_append, List.nil_append] using
    (((h₁'.snoc h₂).trans h₃).snoc h₄ |>.trans h₅').snoc h₆

private theorem compare_finish {A : Type} (more equal : Bool) (l gap r : List (CompareCell A))
    {a : CompareCell A} (ml xl my : ℕ) (h : .leftEnd ∉ gap)
    (hact : (compareProgram A).act (.onRight more) a = some (.rewind equal, a)) :
    Path (GapStep (compareProgram A))
      ⟨l ++ [.leftStart] ++ marks ml ++ ticks xl ++ [.leftEnd] ++ gap ++ [.rightStart] ++
        marks my, .onRight more, a :: r⟩
      (2 + (my + 1 + gap.length + 1 + (ml + xl) + 1))
      ⟨l, .done equal, .leftStart :: ticks (ml + xl) ++ .leftEnd :: gap ++
        .rightStart :: ticks my ++ a :: r⟩ := by
  let p := l ++ [.leftStart] ++ marks ml ++ ticks xl ++ [.leftEnd] ++ gap ++
    [.rightStart] ++ marks my
  have h₁ := gap_right (P := compareProgram A) p r rfl hact
  have h₂ := gap_left (P := compareProgram A) (q := .rewind equal) (a := a) p r rfl rfl
  exact ((Path.single h₁).snoc h₂).trans (compare_restore equal l gap (a :: r) ml xl my h)

private def compareStart {A : Type} (l gap r : List (CompareCell A)) (used x y : ℕ) :
    Config (CompareCell A) CompareState :=
  ⟨l, .start, .leftStart :: marks used ++ ticks x ++ .leftEnd :: gap ++
    .rightStart :: marks used ++ ticks y ++ .rightEnd :: r⟩

private def compareAtRight {A : Type} (l gap r : List (CompareCell A)) (more : Bool)
    (ml xl my y : ℕ) : Config (CompareCell A) CompareState :=
  ⟨l ++ [.leftStart] ++ marks ml ++ ticks xl ++ [.leftEnd] ++ gap ++
    [.rightStart] ++ marks my, .onRight more, ticks y ++ .rightEnd :: r⟩

private theorem compare_start {A : Type} (l r : List (CompareCell A)) (used : ℕ) :
    Path (GapStep (compareProgram A)) ⟨l, .start, .leftStart :: (marks used ++ r)⟩
      (1 + used) ⟨l ++ [.leftStart] ++ marks used, .onLeft, r⟩ := by
  have h₁ := gap_right (P := compareProgram A) (q := .start) (a := .leftStart)
    l (marks used ++ r) rfl rfl
  have h₂ := gap_skip_right (P := compareProgram A) (q := .onLeft) rfl
    (l ++ [.leftStart]) (marks used) r (by
      intro a ha
      rw [mem_marks ha]
      rfl)
  simpa only [marks, List.length_replicate] using (Path.single h₁).trans h₂

private theorem compare_enter_zero {A : Type} (l gap r : List (CompareCell A))
    (used y : ℕ) (h : .rightStart ∉ gap) :
    Path (GapStep (compareProgram A)) (compareStart l gap r used 0 y)
      (2 * used + gap.length + 3) (compareAtRight l gap r false used 0 used y) := by
  let l' := l ++ [.leftStart] ++ marks used
  let r' := ticks y ++ .rightEnd :: r
  have h₁ := compare_start l (.leftEnd :: (gap ++ (.rightStart :: (marks used ++ r')))) used
  have h₂ := gap_right (P := compareProgram A) (q := .onLeft) (a := .leftEnd)
    l' (gap ++ (.rightStart :: (marks used ++ r'))) rfl rfl
  have h₃ := compare_cross_right false (l' ++ [.leftEnd]) gap r' used h
  have hn : (1 + used + 1) + (gap.length + 1 + used) = 2 * used + gap.length + 3 := by omega
  simpa [hn, l', r', compareStart, compareAtRight, ticks, List.append_assoc] using
    (h₁.snoc h₂).trans h₃

private theorem compare_enter_succ {A : Type} (l gap r : List (CompareCell A))
    (used x y : ℕ) (h : .rightStart ∉ gap) :
    Path (GapStep (compareProgram A)) (compareStart l gap r used (x + 1) y)
      (2 * used + x + gap.length + 4) (compareAtRight l gap r true (used + 1) x used y) := by
  let l' := l ++ [.leftStart] ++ marks used
  let r' := ticks y ++ .rightEnd :: r
  let bridge := ticks x ++ .leftEnd :: gap
  have h₁ := compare_start l (.tick :: (bridge ++ (.rightStart :: (marks used ++ r')))) used
  have h₂ := gap_right (P := compareProgram A) (q := .onLeft) (a := .tick)
    l' (bridge ++ (.rightStart :: (marks used ++ r'))) rfl rfl
  have h₃ := compare_cross_right true (l' ++ [.marked]) bridge r' used (by
    intro hb
    rcases List.mem_append.mp hb with hb | hb
    · cases mem_ticks hb
    · exact h (by simpa using hb))
  have hn : (1 + used + 1) + (bridge.length + 1 + used) =
      2 * used + x + gap.length + 4 := by
    simp [bridge, ticks]
    omega
  have hp := (h₁.snoc h₂).trans h₃
  rw [hn] at hp
  have ht : ticks (x + 1) = (.tick : CompareCell A) :: ticks x := rfl
  have hm : marks (used + 1) = (marks used : List (CompareCell A)) ++ [.marked] := by
    rw [marks, List.replicate_add]
    rfl
  simpa only [compareStart, compareAtRight, l', r', bridge, ht, hm, List.append_assoc,
    List.cons_append, List.nil_append] using hp

private theorem compare_mark_right {A : Type} (l gap r : List (CompareCell A))
    (used x y : ℕ) (h : .leftStart ∉ gap) :
    Path (GapStep (compareProgram A)) (compareAtRight l gap r true (used + 1) x used (y + 1))
      (2 * used + x + gap.length + 6) (compareStart l gap r (used + 1) x y) := by
  let w := marks (used + 1) ++ ticks x ++ [.leftEnd] ++ gap ++ [.rightStart] ++
    marks (used + 1)
  let rest := ticks y ++ .rightEnd :: r
  let pre := l ++ [.leftStart] ++ marks (used + 1) ++ ticks x ++ [.leftEnd] ++ gap ++
    [.rightStart] ++ marks used
  have he : pre ++ [.marked] = l ++ [.leftStart] ++ w := by
    simp only [pre, w, marks, List.replicate_add, List.replicate_one, List.append_assoc]
  have h₁ := gap_right (P := compareProgram A) (q := .onRight true) (a := .tick)
    pre rest rfl rfl
  rw [he] at h₁
  have h₂ := compare_back l w rest (by
    simp [w, marks, ticks, List.mem_replicate, h])
  have hn : 1 + (w.length + 1) = 2 * used + x + gap.length + 6 := by
    simp [w, marks, ticks]
    omega
  have hp := (Path.single h₁).trans h₂
  rw [hn] at hp
  simpa only [w, rest, pre, compareAtRight, compareStart, ticks, List.replicate_succ,
    List.append_assoc, List.cons_append, List.nil_append] using hp

private def compareResult {A : Type} (l gap r : List (CompareCell A)) (x y : ℕ) (equal : Bool) :
    Config (CompareCell A) CompareState :=
  ⟨l, .done equal, .leftStart :: ticks x ++ .leftEnd :: gap ++ .rightStart ::
    ticks y ++ .rightEnd :: r⟩

private theorem compare_finish_view {A : Type} (more equal : Bool)
    (l gap r : List (CompareCell A)) {a : CompareCell A} {rest : List (CompareCell A)}
    (ml xl my y : ℕ) (h : .leftEnd ∉ gap)
    (hy : ticks y ++ .rightEnd :: r = a :: rest)
    (hact : (compareProgram A).act (.onRight more) a = some (.rewind equal, a)) :
    Path (GapStep (compareProgram A)) (compareAtRight l gap r more ml xl my y)
      (2 + (my + 1 + gap.length + 1 + (ml + xl) + 1))
      (compareResult l gap r (ml + xl) (my + y) equal) := by
  have hp := compare_finish more equal l gap rest ml xl my h hact
  rw [← hy] at hp
  simpa only [compareAtRight, compareResult, ticks, List.replicate_add, List.cons_append, List.append_assoc] using hp

private def compareWidth {A : Type} (gap : List (CompareCell A)) (used x y : ℕ) :=
  2 * used + x + y + gap.length + 4

-- After each completed round the two fields have exactly the same number of marks.
-- The numbers of unmarked ticks determine the remaining comparison.
private theorem compare_path {A : Type} (l gap r : List (CompareCell A))
    (h₁ : .leftStart ∉ gap) (h₂ : .leftEnd ∉ gap) (h₃ : .rightStart ∉ gap)
    (used x y : ℕ) :
    ∃ n ≤ (x + 1) * (2 * compareWidth gap used x y),
      Path (GapStep (compareProgram A)) (compareStart l gap r used x y) n
        (compareResult l gap r (used + x) (used + y) (decide (x = y))) := by
  induction x generalizing used y with
  | zero =>
    have hp := compare_enter_zero l gap r used y h₃
    cases y with
    | zero =>
      have hq := compare_finish_view false true l gap r used 0 used 0 h₂
        (a := .rightEnd) (rest := r) rfl rfl
      refine ⟨_, ?_, hp.trans hq⟩
      simp only [Nat.zero_add, Nat.one_mul, compareWidth]
      omega
    | succ y =>
      have hq := compare_finish_view false false l gap r used 0 used (y + 1) h₂
        (a := .tick) (rest := ticks y ++ .rightEnd :: r) rfl rfl
      refine ⟨_, ?_, hp.trans hq⟩
      simp only [Nat.zero_add, Nat.one_mul, compareWidth]
      omega
  | succ x ih =>
    have hp := compare_enter_succ l gap r used x y h₃
    cases y with
    | zero =>
      have hq := compare_finish_view true false l gap r (used + 1) x used 0 h₂
        (a := .rightEnd) (rest := r) rfl rfl
      refine ⟨2 * used + x + gap.length + 4 +
          (2 + (used + 1 + gap.length + 1 + (used + 1 + x) + 1)), ?_, ?_⟩
      · have hle : 2 * compareWidth gap used (x + 1) 0 ≤
            (x + 1 + 1) * (2 * compareWidth gap used (x + 1) 0) := by
          simpa using Nat.mul_le_mul_right (2 * compareWidth gap used (x + 1) 0)
            (show 1 ≤ x + 1 + 1 by omega)
        refine Nat.le_trans ?_ hle
        unfold compareWidth
        omega
      · simpa only [Nat.add_right_comm used 1 x, Nat.add_assoc, Nat.succ_ne_zero, decide_false] using hp.trans hq
    | succ y =>
      have hq := compare_mark_right l gap r used x y h₁
      obtain ⟨n, hn, ht⟩ := ih (used + 1) y
      refine ⟨2 * used + x + gap.length + 4 + (2 * used + x + gap.length + 6) + n, ?_, ?_⟩
      · have he : compareWidth gap (used + 1) x y =
            compareWidth gap used (x + 1) (y + 1) := by
          unfold compareWidth
          omega
        rw [he] at hn
        rw [Nat.add_mul, Nat.one_mul]
        have hc : 2 * used + x + gap.length + 4 + (2 * used + x + gap.length + 6) ≤
            2 * compareWidth gap used (x + 1) (y + 1) := by
          unfold compareWidth
          omega
        exact (Nat.add_le_add hc hn).trans_eq (Nat.add_comm _ _)
      · simpa only [Nat.add_right_comm used 1 x, Nat.add_right_comm used 1 y,
          Nat.succ_inj, Nat.add_assoc] using (hp.trans hq).trans ht

private theorem compare_halts {A : Type} (l gap r : List (CompareCell A)) (x y : ℕ)
    (b : Bool) : (compareProgram A).next (compareResult l gap r x y b) = none := by
  cases h : l.getLast? <;> simp [GapProgram.next, compareResult, compareProgram, h]

private theorem compare_result_unique {A : Type} (l gap r : List (CompareCell A))
    (h₁ : .leftStart ∉ gap) (h₂ : .leftEnd ∉ gap) (h₃ : .rightStart ∉ gap)
    (used x y n : ℕ) {d : Config (CompareCell A) CompareState} {b : Bool}
    (hp : Path (GapStep (compareProgram A)) (compareStart l gap r used x y) n d)
    (hd : d.state = .done b) :
    d = compareResult l gap r (used + x) (used + y) (decide (x = y)) := by
  have hhalt : (compareProgram A).next d = none := by
    cases h : d.before.getLast? <;> simp [GapProgram.next, compareProgram, hd, h]
  obtain ⟨_, _, hq⟩ := compare_path l gap r h₁ h₂ h₃ used x y
  exact hp.terminal_unique hhalt hq (compare_halts l gap r _ _ _)

-- Gap moves may be nondeterministic. An ordinary Move implements a left gap
-- move by reading left, editing on the way right, and returning to the gap.
private inductive GapMove {A Q : Type} (R : Q → A → Bool → Q → A → Prop) :
    Config A Q → Config A Q → Prop
  | right (l r : List A) {q a p b} : R q a true p b →
      GapMove R ⟨l, q, a :: r⟩ ⟨l ++ [b], p, r⟩
  | left (l r : List A) {q a p b} : R q a false p b →
      GapMove R ⟨l ++ [a], q, r⟩ ⟨l, p, b :: r⟩

private def GapProgram.rules {A Q : Type} (P : GapProgram A Q)
    (q : Q) (a : A) (dir : Bool) (p : Q) (b : A) : Prop :=
  P.right q = dir ∧ P.act q a = some (p, b)

private theorem gap_step_iff_move {A Q : Type} (P : GapProgram A Q) (c d : Config A Q) :
    GapStep P c d ↔ GapMove P.rules c d := by
  constructor
  · cases c with
    | mk l q r =>
      intro h
      cases hd : P.right q with
      | true =>
        cases r with
        | nil => simp [GapStep, GapProgram.next, hd] at h
        | cons a r =>
          cases hs : P.act q a with
          | none => simp [GapStep, GapProgram.next, hd, hs] at h
          | some ab =>
            rcases ab with ⟨p, b⟩
            simp only [GapStep, GapProgram.next, hd, if_true, hs, Option.map_some,
              Option.some.injEq] at h
            rw [← h]
            exact .right l r ⟨hd, hs⟩
      | false =>
        rcases List.eq_nil_or_concat l with rfl | ⟨l, a, rfl⟩
        · simp [GapStep, GapProgram.next, hd] at h
        · cases hs : P.act q a with
          | none => simp [GapStep, GapProgram.next, hd, hs, List.getLast?_append] at h
          | some ab =>
            rcases ab with ⟨p, b⟩
            simp only [List.concat_eq_append] at h ⊢
            have h' := gap_left (P := P) l r hd hs
            have he := Option.some.inj (h'.symm.trans h)
            rw [← he]
            exact .left l r ⟨hd, hs⟩
  · intro h
    cases h with
    | right l r h => exact gap_right l r h.1 h.2
    | left l r h => exact gap_left l r h.1 h.2

private inductive GapPhase (Q : Type) where
  | run (q : Q)
  | edit (q : Q)
  | back (q : Q)
  deriving DecidableEq

private noncomputable instance {Q : Type} [Fintype Q] : Fintype (GapPhase Q) := by
  classical
  exact Fintype.ofList (Finset.univ.toList.flatMap fun q => [.run q, .edit q, .back q])
    (by intro p; cases p <;> simp)

private inductive GapAct {A Q : Type} (R : Q → A → Bool → Q → A → Prop) :
    GapPhase Q → A → Bool → GapPhase Q → A → Prop
  | right {q a p b} : R q a true p b → GapAct R (.run q) a true (.run p) b
  | seek (q : Q) (a : A) : GapAct R (.run q) a false (.edit q) a
  | edit {q a p b} : R q a false p b → GapAct R (.edit q) a true (.back p) b
  | back (q : Q) (a : A) : GapAct R (.back q) a false (.run q) a

private def compileGap {A Q : Type} (c : Config A Q) : Config A (GapPhase Q) :=
  ⟨c.before, .run c.state, c.after⟩

private def acceptGap {Q : Type} (F : Q → Prop) : GapPhase Q → Prop
  | .run q => F q
  | .edit _ | .back _ => False

private abbrev GapSafeMove {A Q : Type} (R : Q → A → Bool → Q → A → Prop)
    (c d : Config A Q) :=
  GapMove R c d ∧ c.after ≠ []

private theorem compile_gap_move {A Q : Type} {R : Q → A → Bool → Q → A → Prop}
    {c d : Config A Q} (h : GapSafeMove R c d) :
    ∃ k ≤ 3, Path (Move (GapAct R)) (compileGap c) k (compileGap d) := by
  obtain ⟨h, hn⟩ := h
  cases h with
  | @right l r q a p b hop =>
    exact ⟨1, by omega, .single (Move.right l r (GapAct.right hop))⟩
  | @left l r q a p b hop =>
    obtain ⟨z, zs, rfl⟩ := List.ne_nil_iff_exists_cons.mp hn
    have hs₁ := Move.left l zs a (GapAct.seek (R := R) q z)
    have hs₂ := Move.right l (z :: zs) (GapAct.edit hop)
    have hs₃ := Move.left l zs b (GapAct.back (R := R) p z)
    exact ⟨3, le_rfl, ((Path.single hs₁).snoc hs₂).snoc hs₃⟩

private theorem compile_gap_path {A Q : Type} {R : Q → A → Bool → Q → A → Prop}
    {c d : Config A Q} {n : ℕ} (h : Path (GapSafeMove R) c n d) :
    ∃ k ≤ 3 * n, Path (Move (GapAct R)) (compileGap c) k (compileGap d) := by
  induction h with
  | nil => exact ⟨0, by omega, .nil⟩
  | snoc _ hs ih =>
    obtain ⟨i, hi, hp⟩ := ih
    obtain ⟨j, hj, hq⟩ := compile_gap_move hs
    exact ⟨i + j, by omega, hp.trans hq⟩

private theorem move_decompose {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {c d : Config A Q} (h : Move δ c d) :
    (∃ a b r p, c.after = a :: r ∧ δ c.state a true p b ∧ d = ⟨c.before ++ [b], p, r⟩) ∨
    (∃ l a b z r p, c.before = l ++ [z] ∧ c.after = a :: r ∧ δ c.state a false p b ∧
      d = ⟨l, p, z :: b :: r⟩) := by
  cases h with
  | right l r hop => exact Or.inl ⟨_, _, r, _, rfl, hop, rfl⟩
  | left l r z hop => exact Or.inr ⟨l, _, _, z, r, _, rfl, rfl, hop, rfl⟩

private inductive GapView {A Q : Type} (R : Q → A → Bool → Q → A → Prop)
    (c : Config A Q) (fuel : ℕ) : Config A (GapPhase Q) → Prop
  | run {d : Config A Q} {n : ℕ} :
      Path (GapSafeMove R) c n d → n ≤ fuel → GapView R c fuel (compileGap d)
  | edit {l r : List A} {q : Q} {a z : A} {n : ℕ} :
      Path (GapSafeMove R) c n ⟨l ++ [a], q, z :: r⟩ → n ≤ fuel →
        GapView R c fuel ⟨l, .edit q, a :: z :: r⟩
  | back {l r : List A} {q : Q} {a z : A} {n : ℕ} :
      Path (GapSafeMove R) c n ⟨l, q, a :: z :: r⟩ → n ≤ fuel →
        GapView R c fuel ⟨l ++ [a], .back q, z :: r⟩

private theorem gap_view_step {A Q : Type} {R : Q → A → Bool → Q → A → Prop}
    {c : Config A Q} {d e : Config A (GapPhase Q)} {fuel : ℕ}
    (hv : GapView R c fuel d) (he : Move (GapAct R) d e) :
    GapView R c (fuel + 1) e := by
  cases hv with
  | @run d n hp hle =>
    rcases d with ⟨l, q, r⟩
    rcases move_decompose he with ⟨a, b, t, p, hr, hact, rfl⟩ |
      ⟨u, a, b, z, t, p, hl, hr, hact, rfl⟩
    · change r = a :: t at hr
      subst r
      change GapAct R (.run q) a true p b at hact
      cases hact with
      | right hop =>
        exact .run (hp.snoc ⟨GapMove.right l t hop, List.cons_ne_nil _ _⟩) (by omega)
    · change r = a :: t at hr
      change l = u ++ [z] at hl
      subst r
      subst l
      change GapAct R (.run q) a false p b at hact
      cases hact with
      | seek => exact .edit hp (by omega)
  | @edit l r q f z n hp hle =>
    rcases move_decompose he with ⟨a, b, t, p, hr, hact, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, hact, _⟩
    · change f :: z :: r = a :: t at hr
      obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      cases hact with
      | edit hop =>
        exact .back (hp.snoc ⟨GapMove.left l (z :: r) hop, List.cons_ne_nil _ _⟩) (by omega)
    · cases hact
  | @back l r q f x n hp hle =>
    rcases move_decompose he with ⟨_, _, _, _, _, hact, _⟩ |
      ⟨u, a, b, z, t, p, hl, hr, hact, rfl⟩
    · cases hact
    · change x :: r = a :: t at hr
      change l ++ [f] = u ++ [z] at hl
      obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      obtain ⟨rfl, hz⟩ := List.append_inj' hl rfl
      obtain ⟨rfl, _⟩ := List.cons.inj hz
      cases hact with
      | back => exact .run hp (by omega)

private theorem compile_gap_sound {A Q : Type} {R : Q → A → Bool → Q → A → Prop}
    {F : Q → Prop} {c : Config A Q} {d : Config A (GapPhase Q)} {n : ℕ}
    (h : Path (Move (GapAct R)) (compileGap c) n d) (ha : acceptGap F d.state) :
    ∃ k ≤ n, ∃ e, Path (GapSafeMove R) c k e ∧ F e.state ∧ d = compileGap e := by
  have hw : GapView R c n d := by
    clear ha
    induction h with
    | nil => exact .run .nil (by omega)
    | snoc _ he ih => exact gap_view_step ih he
  cases hw with
  | run hp hle => exact ⟨_, hle, _, hp, ha, rfl⟩
  | edit => exact ha.elim
  | back => exact ha.elim

private def extendRight {A Q : Type} (a : A) (c : Config A Q) : Config A Q :=
  { c with after := c.after ++ [a] }

private theorem gap_move_extend {A Q : Type} {R : Q → A → Bool → Q → A → Prop}
    {c d : Config A Q} (h : GapMove R c d) (a : A) :
    GapSafeMove R (extendRight a c) (extendRight a d) := by
  refine ⟨?_, by simp [extendRight]⟩
  cases h with
  | right l r hop => exact .right l (r ++ [a]) hop
  | left l r hop => exact .left l (r ++ [a]) hop

private theorem compile_gap_program_path {A Q : Type} {P : GapProgram A Q} {c d : Config A Q}
    {n : ℕ} (h : Path (GapStep P) c n d) (pad : A) :
    ∃ k ≤ 3 * n, Path (Move (GapAct P.rules)) (compileGap (extendRight pad c)) k
      (compileGap (extendRight pad d)) := by
  have hp : Path (GapSafeMove P.rules) (extendRight pad c) n (extendRight pad d) :=
    h.map (extendRight pad) fun u v hv => gap_move_extend ((gap_step_iff_move P u v).mp hv) pad
  exact compile_gap_path hp

private theorem compare_move_path {A : Type} (l gap r : List (CompareCell A))
    (h₁ : .leftStart ∉ gap) (h₂ : .leftEnd ∉ gap) (h₃ : .rightStart ∉ gap)
    (x y : ℕ) (pad : CompareCell A) :
    ∃ k ≤ 3 * ((x + 1) * (2 * compareWidth gap 0 x y)),
      Path (Move (GapAct (compareProgram A).rules))
        (compileGap (compareStart l gap (r ++ [pad]) 0 x y)) k
        (compileGap (compareResult l gap (r ++ [pad]) x y (decide (x = y)))) := by
  obtain ⟨n, hn, hp⟩ := compare_path l gap r h₁ h₂ h₃ 0 x y
  obtain ⟨k, hk, hq⟩ := compile_gap_program_path hp pad
  refine ⟨k, hk.trans (Nat.mul_le_mul_left 3 hn), ?_⟩
  simpa only [extendRight, compareStart, compareResult, Nat.zero_add, List.append_assoc,
    List.cons_append, compileGap] using hq

private theorem compare_move_sound {A : Type} (l gap r : List (CompareCell A))
    (h₁ : .leftStart ∉ gap) (h₂ : .leftEnd ∉ gap) (h₃ : .rightStart ∉ gap)
    (x y : ℕ) {k : ℕ} {d : Config (CompareCell A) (GapPhase CompareState)} {b : Bool}
    (hp : Path (Move (GapAct (compareProgram A).rules))
      (compileGap (compareStart l gap r 0 x y)) k d)
    (hd : d.state = .run (.done b)) :
    d = compileGap (compareResult l gap r x y (decide (x = y))) := by
  let F : CompareState → Prop := fun q => q = .done b
  have ha : acceptGap F d.state := by rw [hd]; rfl
  obtain ⟨n, _, e, he, hfinish, rfl⟩ := compile_gap_sound hp ha
  have hq : Path (GapStep (compareProgram A)) (compareStart l gap r 0 x y) n e :=
    he.map id fun u v h => (gap_step_iff_move (compareProgram A) u v).mpr h.1
  have hs := compare_result_unique l gap r h₁ h₂ h₃ 0 x y n hq hfinish
  rw [hs, Nat.zero_add, Nat.zero_add]

-- A sweep reads a bank of data cells after an anchor. It can update either
-- the first selected cell or its predecessor and returns to the anchor.
private inductive SweepEdit (A Q : Type) where
  | current (q : Q) (value : A)
  | previous (q : Q)

private inductive SweepState (Q : Type) where
  | enter
  | seek
  | rewind (q : Q)
  | edit (q : Q)
  | returnTo (q : Q)
  | done (q : Q)
  deriving DecidableEq

private noncomputable instance {Q : Type} [Fintype Q] : Fintype (SweepState Q) := by
  classical
  exact Fintype.ofList ([.enter, .seek] ++
    Finset.univ.toList.flatMap fun q => [.rewind q, .edit q, .returnTo q, .done q])
    (by intro s; cases s <;> simp)

private def sweepProgram {A Q : Type} (choose : A → Option (SweepEdit A Q))
    (changePrevious : Q → A → A) : GapProgram (Option A) (SweepState Q) where
  right
    | .enter | .seek => true
    | _ => false
  act
    | .enter, none => some (.seek, none)
    | .seek, some a =>
      match choose a with
      | none => some (.seek, some a)
      | some (.current q b) => some (.returnTo q, some b)
      | some (.previous q) => some (.rewind q, some a)
    | .rewind q, some a => some (.edit q, some a)
    | .edit q, some a => some (.returnTo q, some (changePrevious q a))
    | .returnTo q, some a => some (.returnTo q, some a)
    | .returnTo q, none => some (.done q, none)
    | _, _ => none

private theorem sweep_seek {A Q : Type} (select : A → Option (SweepEdit A Q))
    (edit : Q → A → A) (l : List A) (r : List (Option A))
    (h : ∀ a ∈ l, select a = none) :
    Path (GapStep (sweepProgram select edit)) ⟨[], .enter, none :: (l.map some ++ r)⟩
      (l.length + 1) ⟨none :: l.map some, .seek, r⟩ := by
  have hs := gap_right (P := sweepProgram select edit) (q := .enter) (a := none)
    [] (l.map some ++ r) rfl rfl
  have ht := gap_skip_right (P := sweepProgram select edit) (q := .seek) rfl
    [none] (l.map some) r (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      simp [sweepProgram, h a ha])
  simpa only [List.nil_append, List.singleton_append, List.length_map, Nat.add_comm]
    using (Path.single hs).trans ht

private theorem sweep_return {A Q : Type} (select : A → Option (SweepEdit A Q))
    (edit : Q → A → A) (q : Q) (l : List A) (r : List (Option A)) :
    Path (GapStep (sweepProgram select edit)) ⟨none :: l.map some, .returnTo q, r⟩
      (l.length + 1) ⟨[], .done q, none :: (l.map some ++ r)⟩ := by
  have hs := gap_skip_left (P := sweepProgram select edit) (q := .returnTo q) rfl
    [none] (l.map some) r (by
      intro v hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      rfl)
  have ht := gap_left (P := sweepProgram select edit) (q := .returnTo q) (a := none)
    [] (l.map some ++ r) rfl rfl
  simpa only [List.nil_append, List.singleton_append, List.length_map] using hs.snoc ht

private theorem sweep_current {A Q : Type} (select : A → Option (SweepEdit A Q))
    (edit : Q → A → A) (l : List A) (r : List (Option A)) {a b : A} {q : Q}
    (h : ∀ a ∈ l, select a = none) (ha : select a = some (.current q b)) :
    Path (GapStep (sweepProgram select edit))
      ⟨[], .enter, none :: (l.map some ++ some a :: r)⟩
      (2 * (l.length + 2)) ⟨[], .done q, none :: (l.map some ++ some b :: r)⟩ := by
  have hs := sweep_seek select edit l (some a :: r) h
  have ht := gap_right (P := sweepProgram select edit) (q := .seek) (a := some a)
    (p := .returnTo q) (b := some b) (none :: l.map some) r rfl (by simp [sweepProgram, ha])
  have hu := sweep_return select edit q (l ++ [b]) r
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
    at hu
  have hv := (hs.snoc ht).trans hu
  rw [show l.length + 1 + 1 + (l.length + 1 + 1) = 2 * (l.length + 2) by omega] at hv
  simpa only [List.append_assoc, List.singleton_append] using hv

private theorem sweep_previous {A Q : Type} (select : A → Option (SweepEdit A Q))
    (edit : Q → A → A) (l : List A) (r : List (Option A)) {a b : A} {q : Q}
    (h : ∀ a ∈ l ++ [b], select a = none) (ha : select a = some (.previous q)) :
    Path (GapStep (sweepProgram select edit))
      ⟨[], .enter, none :: ((l ++ [b]).map some ++ some a :: r)⟩
      (2 * (l.length + 3)) ⟨[], .done q, none :: (l.map some ++ some (edit q b) :: some a :: r)⟩ := by
  have hs := sweep_seek select edit (l ++ [b]) (some a :: r) h
  have ht := gap_right (P := sweepProgram select edit) (q := .seek) (a := some a)
    (p := .rewind q) (b := some a) (none :: (l ++ [b]).map some) r rfl (by simp [sweepProgram, ha])
  have hu := gap_left (P := sweepProgram select edit) (q := .rewind q) (a := some a)
    (none :: (l ++ [b]).map some) r rfl rfl
  have hv := gap_left (P := sweepProgram select edit) (q := .edit q) (a := some b)
    (none :: l.map some) (some a :: r) rfl rfl
  have hw := sweep_return select edit q l (some (edit q b) :: some a :: r)
  have he : none :: (l ++ [b]).map some = (none :: l.map some) ++ [some b] := by
    simp
  rw [← he] at hv
  have hp := ((hs.snoc ht).snoc hu).snoc hv
  have hpath := hp.trans hw
  rw [show (l ++ [b]).length + 1 + 1 + 1 + 1 + (l.length + 1) =
    2 * (l.length + 3) by simp; omega] at hpath
  exact hpath

private theorem sweep_halts {A Q : Type} (select : A → Option (SweepEdit A Q))
    (edit : Q → A → A) {c : Config (Option A) (SweepState Q)} {q : Q}
    (h : c.state = .done q) : (sweepProgram select edit).next c = none := by
  cases hc : c.before.getLast? <;> simp [GapProgram.next, sweepProgram, h, hc]

private abbrev BankCell (A I : Type) := A × (I → Bool)

private def bankCell {A I : Type} (reg : I → ℕ) (n : ℕ) (a : A) : BankCell A I :=
  (a, fun k => decide (n < reg k))

private def bankCells {A I : Type} (reg : I → ℕ) (n : ℕ) :
    List A → List (BankCell A I)
  | [] => []
  | a :: l => bankCell reg n a :: bankCells reg (n + 1) l

private theorem bankCells_length {A I : Type} (reg : I → ℕ) (n : ℕ) (l : List A) :
    (bankCells reg n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [bankCells, ih]

private theorem bankCells_append {A I : Type} (reg : I → ℕ) (n : ℕ) (l r : List A) :
    bankCells reg n (l ++ r) = bankCells reg n l ++ bankCells reg (n + l.length) r := by
  induction l generalizing n with
  | nil => simp [bankCells]
  | cons a l ih =>
    have he : n + 1 + l.length = n + (l.length + 1) := by omega
    simp only [List.cons_append, List.length_cons, bankCells, ih, he]

private theorem bankCells_set_bit {A I : Type} (reg : I → ℕ) (n : ℕ) (l : List A) (k : I)
    (hb : n + l.length ≤ reg k) {a : BankCell A I} (ha : a ∈ bankCells reg n l) :
    a.2 k = true := by
  induction l generalizing n with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
    simp only [bankCells, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact decide_eq_true (by simp at hb; omega : n < reg k)
    · exact ih (n + 1) (by simp at hb; omega) ha

private def bankTape {A I : Type} (reg : I → ℕ) (l : List A) : List (Option (BankCell A I)) :=
  none :: (bankCells reg 0 l).map some

private def bankDataSelect {A I Q : Type} (k : I) (update : A → Q × A)
    (a : BankCell A I) : Option (SweepEdit (BankCell A I) Q) :=
  if a.2 k then none else
    let (q, b) := update a.1
    some (.current q (b, a.2))

private theorem bank_data_edit {A I Q : Type} (reg : I → ℕ) (k : I) (pre post : List A)
    (update : A → Q × A) {a b : A} {q : Q}
    (hk : reg k = pre.length) (hu : update a = (q, b)) :
    Path (GapStep (sweepProgram (bankDataSelect k update) (fun _ v => v)))
      ⟨[], .enter, bankTape reg (pre ++ a :: post)⟩ (2 * (pre.length + 2))
      ⟨[], .done q, bankTape reg (pre ++ b :: post)⟩ := by
  have hp := sweep_current (bankDataSelect k update) (fun _ v => v) (bankCells reg 0 pre)
    ((bankCells reg (pre.length + 1) post).map some)
    (a := bankCell reg pre.length a) (b := bankCell reg pre.length b) (q := q)
    (by
      intro v hv
      have ht := bankCells_set_bit reg 0 pre k (by simp [hk]) hv
      simp [bankDataSelect, ht])
    (by simp [bankDataSelect, bankCell, hk, hu])
  simpa only [bankTape, bankCells_append, bankCells_length, Nat.zero_add, bankCells,
    List.map_append, List.map_cons] using hp

private theorem bankCells_congr {A I : Type} (reg next : I → ℕ) (n : ℕ) (l : List A)
    (h : ∀ i < l.length, ∀ k, n + i < reg k ↔ n + i < next k) :
    bankCells reg n l = bankCells next n l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [bankCells, List.cons.injEq]
    refine ⟨Prod.ext rfl ?_, ih (n + 1) ?_⟩
    · funext k
      exact Bool.decide_congr (by simpa using h 0 (by simp) k)
    · intro i hi k
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using
        h (i + 1) (by simpa using hi) k

private def bankIncSelect {A I Q : Type} [DecidableEq I] (k : I) (q : Q) (a : BankCell A I) :
    Option (SweepEdit (BankCell A I) Q) :=
  if a.2 k then none else some (.current q (a.1, Function.update a.2 k true))

private theorem bank_increment {A I Q : Type} [DecidableEq I] (reg : I → ℕ) (k : I) (q : Q)
    (pre post : List A) (a : A) (hk : reg k = pre.length) :
    let next := Function.update reg k (reg k + 1)
    Path (GapStep (sweepProgram (bankIncSelect k q) (fun _ v => v)))
      ⟨[], .enter, bankTape reg (pre ++ a :: post)⟩ (2 * (pre.length + 2))
      ⟨[], .done q, bankTape next (pre ++ a :: post)⟩ := by
  let next := Function.update reg k (reg k + 1)
  have hpre : bankCells reg 0 pre = bankCells next 0 pre := by
    apply bankCells_congr
    intro i hi j
    by_cases hj : j = k
    · subst j
      simp only [Nat.zero_add, next, Function.update_self, hk]
      omega
    · simp [next, Function.update_of_ne hj]
  have hpost : bankCells reg (pre.length + 1) post =
      bankCells next (pre.length + 1) post := by
    apply bankCells_congr
    intro i hi j
    by_cases hj : j = k
    · subst j
      simp only [next, Function.update_self, hk]
      omega
    · simp [next, Function.update_of_ne hj]
  have hcell : Function.update (bankCell reg pre.length a).2 k true =
      (bankCell next pre.length a).2 := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [bankCell, next, hk]
    · simp [bankCell, next, Function.update_of_ne hj]
  have hp := sweep_current (bankIncSelect k q) (fun _ v => v) (bankCells reg 0 pre)
    ((bankCells reg (pre.length + 1) post).map some)
    (a := bankCell reg pre.length a) (b := bankCell next pre.length a) (q := q)
    (by
      intro v hv
      have ht := bankCells_set_bit reg 0 pre k (by simp [hk]) hv
      simp [bankIncSelect, ht])
    (by
      have ht : (bankCell reg pre.length a).2 k = false := by simp [bankCell, hk]
      simp only [bankIncSelect, ht, Bool.false_eq_true, if_false, hcell]
      rfl)
  change Path (GapStep (sweepProgram (bankIncSelect k q) (fun _ v => v))) _ _
    ⟨[], .done q, bankTape next (pre ++ a :: post)⟩
  simpa only [bankTape, bankCells_append, bankCells_length, Nat.zero_add, bankCells,
    List.map_append, List.map_cons, ← hpre, ← hpost] using hp

private def bankDecSelect {A I Q : Type} (k : I) (q : Q) (a : BankCell A I) :
    Option (SweepEdit (BankCell A I) Q) :=
  if a.2 k then none else some (.previous q)

private def bankClear {A I : Type} [DecidableEq I] (k : I) (a : BankCell A I) : BankCell A I :=
  (a.1, Function.update a.2 k false)

private theorem bank_decrement {A I Q : Type} [DecidableEq I] (reg : I → ℕ) (k : I) (q : Q)
    (pre post : List A) (b a : A) (hk : reg k = pre.length + 1) :
    let next := Function.update reg k pre.length
    Path (GapStep (sweepProgram (bankDecSelect k q) (fun _ => bankClear k)))
      ⟨[], .enter, bankTape reg (pre ++ b :: a :: post)⟩ (2 * (pre.length + 3))
      ⟨[], .done q, bankTape next (pre ++ b :: a :: post)⟩ := by
  let next := Function.update reg k pre.length
  have hpre : bankCells reg 0 pre = bankCells next 0 pre := by
    apply bankCells_congr
    intro i hi j
    by_cases hj : j = k
    · subst j
      simp only [Nat.zero_add, next, Function.update_self, hk]
      omega
    · simp [next, Function.update_of_ne hj]
  have htail : bankCells reg (pre.length + 1) (a :: post) =
      bankCells next (pre.length + 1) (a :: post) := by
    apply bankCells_congr
    intro i hi j
    by_cases hj : j = k
    · subst j
      simp only [next, Function.update_self, hk]
      omega
    · simp [next, Function.update_of_ne hj]
  have hcell : bankClear k (bankCell reg pre.length b) = bankCell next pre.length b := by
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = k
      · subst j
        simp [bankClear, bankCell, next]
      · simp [bankClear, bankCell, next, Function.update_of_ne hj]
  have hp := sweep_previous (bankDecSelect k q) (fun _ => bankClear k)
    (bankCells reg 0 pre) ((bankCells reg (pre.length + 1 + 1) post).map some)
    (a := bankCell reg (pre.length + 1) a) (b := bankCell reg pre.length b) (q := q)
    (by
      intro v hv
      have hm : v ∈ bankCells reg 0 (pre ++ [b]) := by
        simpa only [bankCells_append, Nat.zero_add, bankCells] using hv
      have ht := bankCells_set_bit reg 0 (pre ++ [b]) k (by simp [hk]) hm
      simp [bankDecSelect, ht])
    (by simp [bankDecSelect, bankCell, hk])
  have hh := congrArg (List.map some) htail
  simp only [bankCells, List.map_cons] at hh
  change Path (GapStep (sweepProgram (bankDecSelect k q) (fun _ => bankClear k))) _ _
    ⟨[], .done q, bankTape next (pre ++ b :: a :: post)⟩
  simpa only [bankTape, bankCells_append, Nat.zero_add, bankCells, bankCells_length,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, ← hpre, ← hh, hcell] using hp

private def bankCompareSelect {A I Q : Type} (j k : I) (next : Bool → Q)
    (a : BankCell A I) : Option (SweepEdit (BankCell A I) Q) :=
  if a.2 j && a.2 k then none else some (.current (next (a.2 j == a.2 k)) a)

private theorem bank_compare {A I Q : Type} (reg : I → ℕ) (j k : I) (next : Bool → Q)
    (pre post : List A) (a : A) (hk : min (reg j) (reg k) = pre.length) :
    Path (GapStep (sweepProgram (bankCompareSelect j k next) (fun _ v => v)))
      ⟨[], .enter, bankTape reg (pre ++ a :: post)⟩ (2 * (pre.length + 2))
      ⟨[], .done (next (decide (reg j = reg k))), bankTape reg (pre ++ a :: post)⟩ := by
  have hp := sweep_current (bankCompareSelect j k next) (fun _ v => v) (bankCells reg 0 pre)
    ((bankCells reg (pre.length + 1) post).map some)
    (a := bankCell reg pre.length a) (b := bankCell reg pre.length a)
    (q := next (decide (reg j = reg k)))
    (by
      intro v hv
      have hj := bankCells_set_bit reg 0 pre j (by
        rw [Nat.zero_add, ← hk]
        exact min_le_left _ _) hv
      have hk' := bankCells_set_bit reg 0 pre k (by
        rw [Nat.zero_add, ← hk]
        exact min_le_right _ _) hv
      simp [bankCompareSelect, hj, hk'])
    (by
      rw [← hk]
      rcases lt_trichotomy (reg j) (reg k) with h | h | h
      · simp [bankCompareSelect, bankCell, min_eq_left h.le, h, h.ne]
      · simp [bankCompareSelect, bankCell, h]
      · simp [bankCompareSelect, bankCell, min_eq_right h.le, h, h.ne.symm])
  simpa only [bankTape, bankCells_append, Nat.zero_add, bankCells, bankCells_length,
    List.map_append, List.map_cons] using hp

private structure SweepCommand (A Q : Type) where
  select : A → Option (SweepEdit A Q)
  edit : Q → A → A

private def SweepCommand.program {A Q : Type} (cmd : SweepCommand A Q) :=
  sweepProgram cmd.select cmd.edit

private inductive SweepControl (Q M : Type) where
  | ready (label : Q)
  | active (label : Q) (mode : M) (state : SweepState Q)

private noncomputable instance {Q M : Type} [Fintype Q] [Fintype M] :
    Fintype (SweepControl Q M) := by
  classical
  exact Fintype.ofList (Finset.univ.toList.map SweepControl.ready ++
    (Finset.univ : Finset (Q × M × SweepState Q)).toList.map
      (fun (q, m, s) => SweepControl.active q m s)) (by
        intro s
        cases s <;> simp)

private def sweepControlState {Q M : Type} (q : Q) (mode : M) :
    SweepState Q → SweepControl Q M
  | .enter => .ready q
  | .done next => .ready next
  | state => .active q mode state

private def lowerSweep {A Q M : Type} (q : Q) (mode : M) (c : Config A (SweepState Q)) :
    Config A (SweepControl Q M) :=
  ⟨c.before, sweepControlState q mode c.state, c.after⟩

private def sweepControlRules {A Q M : Type} (commands : Q → M → SweepCommand A Q)
    (enabled : Q → M → Prop) (q : SweepControl Q M) (a : Option A) (dir : Bool)
    (p : SweepControl Q M) (b : Option A) : Prop :=
  ∃ label mode src dst, enabled label mode ∧
    sweepControlState label mode src = q ∧ sweepControlState label mode dst = p ∧
    (commands label mode).program.rules src a dir dst b

private theorem sweep_control_lift {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {label : Q} {mode : M} (hm : enabled label mode)
    {u v : Config (Option A) (SweepState Q)}
    (h : GapStep (commands label mode).program u v) :
    GapMove (sweepControlRules commands enabled) (lowerSweep label mode u)
      (lowerSweep label mode v) := by
  have he := (gap_step_iff_move (commands label mode).program u v).mp h
  cases he with
  | right l r hr => exact .right l r ⟨label, mode, _, _, hm, rfl, rfl, hr⟩
  | left l r hr => exact .left l r ⟨label, mode, _, _, hm, rfl, rfl, hr⟩

private theorem sweep_control_factor {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {u v : Config (Option A) (SweepControl Q M)}
    (h : GapMove (sweepControlRules commands enabled) u v) :
    ∃ label mode c d, enabled label mode ∧ u = lowerSweep label mode c ∧
      v = lowerSweep label mode d ∧ GapStep (commands label mode).program c d := by
  cases h with
  | right l r he =>
    obtain ⟨label, mode, src, dst, hm, rfl, rfl, hop⟩ := he
    exact ⟨label, mode, _, _, hm, rfl, rfl, gap_right l r hop.1 hop.2⟩
  | left l r he =>
    obtain ⟨label, mode, src, dst, hm, rfl, rfl, hop⟩ := he
    exact ⟨label, mode, _, _, hm, rfl, rfl, gap_left l r hop.1 hop.2⟩

private theorem sweep_control_path {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {label : Q} {mode : M} (hm : enabled label mode)
    {u v : Config (Option A) (SweepState Q)} {n : ℕ}
    (h : Path (GapStep (commands label mode).program) u n v) :
    Path (GapMove (sweepControlRules commands enabled)) (lowerSweep label mode u) n
      (lowerSweep label mode v) := by
  induction h with
  | nil => exact .nil
  | snoc _ he ih => exact ih.snoc (sweep_control_lift hm he)

private theorem sweep_control_move_path {A Q M : Type}
    {commands : Q → M → SweepCommand A Q} {enabled : Q → M → Prop}
    {label : Q} {mode : M} (hm : enabled label mode)
    {u v : Config (Option A) (SweepState Q)} {n : ℕ}
    (h : Path (GapStep (commands label mode).program) u n v) (pad : Option A) :
    ∃ k ≤ 3 * n, Path (Move (GapAct (sweepControlRules commands enabled)))
      (compileGap (extendRight pad (lowerSweep label mode u))) k
      (compileGap (extendRight pad (lowerSweep label mode v))) := by
  apply compile_gap_path
  exact (sweep_control_path hm h).map (extendRight pad) (fun _ _ he => gap_move_extend he pad)

private theorem sweep_done_no_step {A Q : Type} (cmd : SweepCommand A Q)
    {u v : Config (Option A) (SweepState Q)} {q : Q} (hq : u.state = .done q) :
    ¬ GapStep cmd.program u v := by
  intro h
  have hp := (gap_step_iff_move cmd.program u v).mp h
  cases hp <;> simp_all [SweepCommand.program, GapProgram.rules, sweepProgram]

private theorem sweep_step_not_enter {A Q : Type} (cmd : SweepCommand A Q)
    {u v : Config (Option A) (SweepState Q)} (h : GapStep cmd.program u v) :
    v.state ≠ .enter := by
  intro he
  have hp := (gap_step_iff_move cmd.program u v).mp h
  cases hp with
  | right l r hr =>
    simp only at he
    subst he
    rename_i q a b
    cases q <;> cases a <;> simp [SweepCommand.program, GapProgram.rules, sweepProgram] at hr
    split at hr <;> simp_all
  | left l r hr =>
    simp only at he
    subst he
    rename_i q a b
    cases q <;> cases a <;> simp [SweepCommand.program, GapProgram.rules, sweepProgram] at hr

private def SweepCall {A Q M : Type} (commands : Q → M → SweepCommand A Q)
    (enabled : Q → M → Prop) (u v : Config (Option A) (SweepControl Q M)) : Prop :=
  ∃ label mode c d n q, enabled label mode ∧ c.state = .enter ∧ d.state = .done q ∧
    u = lowerSweep label mode c ∧ v = lowerSweep label mode d ∧
    Path (GapStep (commands label mode).program) c n d

private inductive SweepFrame {A Q M : Type} (commands : Q → M → SweepCommand A Q)
    (enabled : Q → M → Prop) (u : Config (Option A) (SweepControl Q M)) :
    Config (Option A) (SweepControl Q M) → Prop
  | ready {w : Config (Option A) (SweepControl Q M)} {q : Q} :
      Relation.ReflTransGen (SweepCall commands enabled) u w → w.state = .ready q →
      SweepFrame commands enabled u w
  | active {label mode c d n s} : enabled label mode →
      Relation.ReflTransGen (SweepCall commands enabled) u (lowerSweep label mode c) →
      c.state = .enter → sweepControlState label mode d.state = .active label mode s →
      Path (GapStep (commands label mode).program) c n d →
      SweepFrame commands enabled u (lowerSweep label mode d)

private theorem lowerSweep_active_eq {A Q M : Type}
    {label label' : Q} {mode mode' : M} {u v : Config A (SweepState Q)} {s : SweepState Q}
    (hu : sweepControlState label mode u.state = .active label mode s)
    (h : lowerSweep label mode u = lowerSweep label' mode' v) :
    label = label' ∧ mode = mode' ∧ u = v := by
  have hv := congrArg Config.state h
  have hb := congrArg Config.before h
  have ha := congrArg Config.after h
  cases u with
  | mk ul us ur =>
    cases v with
    | mk vl vs vr =>
      change ul = vl at hb
      change ur = vr at ha
      subst vl
      subst vr
      change sweepControlState label mode us = .active label mode s at hu
      change sweepControlState label mode us = sweepControlState label' mode' vs at hv
      rw [hu] at hv
      cases us <;> cases vs <;> simp_all [sweepControlState]

private theorem sweep_frame_finish {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {u : Config (Option A) (SweepControl Q M)}
    {label mode c d n} (hm : enabled label mode)
    (hp : Relation.ReflTransGen (SweepCall commands enabled) u (lowerSweep label mode c))
    (hc : c.state = .enter) (h : Path (GapStep (commands label mode).program) c n d)
    (hd : d.state ≠ .enter) : SweepFrame commands enabled u (lowerSweep label mode d) := by
  cases hs : d.state with
  | enter => exact (hd hs).elim
  | done q =>
    exact .ready (q := q) (hp.tail ⟨label, mode, c, d, n, q, hm, hc, hs, rfl, rfl, h⟩)
      (by simp [lowerSweep, hs, sweepControlState])
  | seek => exact .active (s := .seek) hm hp hc (by simp [hs, sweepControlState]) h
  | rewind q => exact .active (s := .rewind q) hm hp hc (by simp [hs, sweepControlState]) h
  | edit q => exact .active (s := .edit q) hm hp hc (by simp [hs, sweepControlState]) h
  | returnTo q => exact .active (s := .returnTo q) hm hp hc (by simp [hs, sweepControlState]) h

private theorem sweep_frame_step {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {u v w : Config (Option A) (SweepControl Q M)}
    (hf : SweepFrame commands enabled u v) (h : GapMove (sweepControlRules commands enabled) v w) :
    SweepFrame commands enabled u w := by
  obtain ⟨label, mode, c, d, hm, hv, rfl, he⟩ := sweep_control_factor h
  cases hf with
  | ready hp hq =>
    have hr : sweepControlState label mode c.state = .ready _ := hv ▸ hq
    cases hs : c.state <;> simp [hs, sweepControlState] at hr
    · subst v
      exact sweep_frame_finish hm hp hs (Path.nil.snoc he) (sweep_step_not_enter _ he)
    · exact (sweep_done_no_step _ hs he).elim
  | active hm0 hp hstart hstate hpath =>
    obtain ⟨rfl, rfl, rfl⟩ := lowerSweep_active_eq hstate hv
    exact sweep_frame_finish hm0 hp hstart (hpath.snoc he) (sweep_step_not_enter _ he)

private theorem sweep_control_sound {A Q M : Type} {commands : Q → M → SweepCommand A Q}
    {enabled : Q → M → Prop} {u v : Config (Option A) (SweepControl Q M)} {n : ℕ} {q p : Q}
    (hu : u.state = .ready q) (hv : v.state = .ready p)
    (h : Path (GapMove (sweepControlRules commands enabled)) u n v) :
    Relation.ReflTransGen (SweepCall commands enabled) u v := by
  have hf : SweepFrame commands enabled u v := by
    clear hv
    induction h with
    | nil => exact .ready .refl hu
    | snoc _ he ih => exact sweep_frame_step ih he
  cases hf with
  | ready hp _ => exact hp
  | active _ _ _ hs _ =>
    change sweepControlState _ _ _ = .ready p at hv
    rw [hs] at hv
    contradiction

private def sweepAccept {Q M : Type} (F : Q → Prop) : SweepControl Q M → Prop
  | .ready q => F q
  | .active _ _ _ => False

private theorem sweep_control_move_sound {A Q M : Type}
    {commands : Q → M → SweepCommand A Q} {enabled : Q → M → Prop}
    {F : Q → Prop} {u : Config (Option A) (SweepControl Q M)} {q : Q}
    {v : Config (Option A) (GapPhase (SweepControl Q M))} {n : ℕ}
    (hu : u.state = .ready q)
    (h : Path (Move (GapAct (sweepControlRules commands enabled))) (compileGap u) n v)
    (ha : acceptGap (sweepAccept F) v.state) :
    ∃ w, Relation.ReflTransGen (SweepCall commands enabled) u w ∧
      sweepAccept F w.state ∧ v = compileGap w := by
  obtain ⟨k, _, w, hp, hw, rfl⟩ := compile_gap_sound h ha
  refine ⟨w, ?_, hw, rfl⟩
  cases hs : w.state with
  | ready p => exact sweep_control_sound hu hs (hp.map id (fun _ _ he => he.1))
  | active l m s => exact (by simpa [hs, sweepAccept] using hw : False).elim

private inductive BankOp (A I Q : Type) where
  | data (index : I) (update : A → Q × A)
  | inc (index : I) (next : Q)
  | dec (index : I) (next : Q)
  | cmp (left right : I) (next : Bool → Q)

private def BankOp.command {A I Q : Type} [DecidableEq I] :
    BankOp A I Q → SweepCommand (BankCell A I) Q
  | .data i f => ⟨bankDataSelect i f, fun _ a => a⟩
  | .inc i q => ⟨bankIncSelect i q, fun _ a => a⟩
  | .dec i q => ⟨bankDecSelect i q, fun _ => bankClear i⟩
  | .cmp i j f => ⟨bankCompareSelect i j f, fun _ a => a⟩

private structure BankConfig (A I Q : Type) where
  label : Q
  regs : I → ℕ
  data : List A

private def BankOp.run {A I Q : Type} [DecidableEq I] (r : I → ℕ) (l : List A) :
    BankOp A I Q → Option (BankConfig A I Q)
  | .data i f => l[r i]?.map fun a => ⟨(f a).1, r, l.set (r i) (f a).2⟩
  | .inc i q =>
    if r i < l.length then some ⟨q, Function.update r i (r i + 1), l⟩ else none
  | .dec i q =>
    if 0 < r i ∧ r i < l.length then some ⟨q, Function.update r i (r i - 1), l⟩ else none
  | .cmp i j f =>
    if min (r i) (r j) < l.length then some ⟨f (decide (r i = r j)), r, l⟩ else none

private def sweepResult {A I Q : Type} (d : BankConfig A I Q) :
    Config (Option (BankCell A I)) (SweepState Q) :=
  ⟨[], .done d.label, bankTape d.regs d.data⟩

private theorem sweep_none_at_end {A Q : Type} (cmd : SweepCommand A Q) (l : List A)
    (h : ∀ a ∈ l, cmd.select a = none) :
    Path (GapStep cmd.program) ⟨[], .enter, none :: l.map some⟩ (l.length + 1)
      ⟨[none] ++ l.map some, .seek, []⟩ := by
  have hs := sweep_seek cmd.select cmd.edit l [] h
  simpa [SweepCommand.program] using hs

private theorem bank_at_end {A I Q : Type} (cmd : SweepCommand (BankCell A I) Q)
    (r : I → ℕ) (l : List A) (h : ∀ a ∈ bankCells r 0 l, cmd.select a = none) :
    ∃ n d, Path (GapStep cmd.program) ⟨[], .enter, bankTape r l⟩ n d ∧
      cmd.program.next d = none ∧ (∀ q, d.state ≠ .done q) ∧ d.state ≠ .enter := by
  refine ⟨_, _, sweep_none_at_end cmd _ h, ?_, ?_, ?_⟩
  · rfl
  · intro q he
    cases he
  · intro he
    cases he

private theorem bank_dec_zero {A I Q : Type} [DecidableEq I] (r : I → ℕ) (i : I) (q : Q)
    (a : A) (l : List A) (h : r i = 0) :
    let cmd := (BankOp.dec (A := A) i q).command
    ∃ n d, Path (GapStep cmd.program) ⟨[], .enter, bankTape r (a :: l)⟩ n d ∧
      cmd.program.next d = none ∧ (∀ p, d.state ≠ .done p) ∧ d.state ≠ .enter := by
  let cmd := (BankOp.dec (A := A) i q).command
  let b := bankCell r 0 a
  let w := (bankCells r 1 l).map some
  have hb : cmd.select b = some (.previous q) := by
    simp [cmd, b, BankOp.command, bankDecSelect, bankCell, h]
  have h₁ : GapStep cmd.program ⟨[], .enter, none :: some b :: w⟩
      ⟨[none], .seek, some b :: w⟩ := gap_right [] _ rfl rfl
  have h₂ : GapStep cmd.program ⟨[none], .seek, some b :: w⟩
      ⟨[none, some b], .rewind q, w⟩ :=
    gap_right _ _ rfl (by simp [SweepCommand.program, sweepProgram, hb])
  have h₃ : GapStep cmd.program ⟨[none, some b], .rewind q, w⟩
      ⟨[none], .edit q, some b :: w⟩ := gap_left [none] w rfl rfl
  exact ⟨3, _, (h₁ |> Path.single).snoc h₂ |>.snoc h₃, rfl, (by intro p he; cases he), by intro he; cases he⟩

private theorem list_split_index {A : Type} (l : List A) {i : ℕ} (h : i < l.length) :
    ∃ pre a post, l = pre ++ a :: post ∧ pre.length = i := by
  refine ⟨l.take i, l[i], l.drop (i + 1), ?_, by simp [Nat.min_eq_left h.le]⟩
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

private theorem bank_run_success {A I Q : Type} [DecidableEq I]
    (op : BankOp A I Q) (r : I → ℕ) (l : List A) {d : BankConfig A I Q}
    (h : op.run r l = some d) :
    ∃ n ≤ 2 * (l.length + 2),
      Path (GapStep op.command.program) ⟨[], .enter, bankTape r l⟩ n (sweepResult d) := by
  cases op with
  | data i f =>
    by_cases hi : r i < l.length
    · obtain ⟨pre, a, post, rfl, hp⟩ := list_split_index l hi
      have ha : (pre ++ a :: post)[r i]? = some a := by
        rw [← hp]
        simp
      simp only [BankOp.run, ha, Option.map_some, Option.some.injEq] at h
      subst d
      have hset : (pre ++ a :: post).set (r i) (f a).2 = pre ++ (f a).2 :: post := by
        rw [← hp, List.set_append_right _ _ (Nat.le_refl _)]
        simp
      rw [show sweepResult ⟨(f a).1, r, (pre ++ a :: post).set (r i) (f a).2⟩ =
        ⟨[], .done (f a).1, bankTape r (pre ++ (f a).2 :: post)⟩ by simp [sweepResult, hset]]
      exact ⟨_, by simp, bank_data_edit r i pre post f hp.symm (Prod.eta _).symm⟩
    · simp [BankOp.run, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h
  | inc i q =>
    by_cases hi : r i < l.length
    · simp only [BankOp.run, if_pos hi, Option.some.injEq] at h
      subst d
      obtain ⟨pre, a, post, rfl, hp⟩ := list_split_index l hi
      exact ⟨_, by simp, bank_increment r i q pre post a hp.symm⟩
    · simp [BankOp.run, hi] at h
  | dec i q =>
    by_cases hi : 0 < r i ∧ r i < l.length
    · simp only [BankOp.run, if_pos hi, Option.some.injEq] at h
      subst d
      obtain ⟨pre, b, tail, rfl, hp⟩ := list_split_index l (i := r i - 1) (by omega)
      cases tail with
      | nil =>
        simp at hi
        omega
      | cons a post =>
        have he : r i = pre.length + 1 := by omega
        rw [show r i - 1 = pre.length by omega]
        exact ⟨_, by simp, bank_decrement r i q pre post b a he⟩
    · simp [BankOp.run, hi] at h
  | cmp i j f =>
    by_cases hi : min (r i) (r j) < l.length
    · simp only [BankOp.run, if_pos hi, Option.some.injEq] at h
      subst d
      obtain ⟨pre, a, post, rfl, hp⟩ := list_split_index l hi
      exact ⟨_, by simp, bank_compare r i j f pre post a hp.symm⟩
    · simp [BankOp.run, hi] at h

private theorem bank_run_failure {A I Q : Type} [DecidableEq I]
    (op : BankOp A I Q) (r : I → ℕ) (l : List A) (h : op.run r l = none) :
    ∃ n d, Path (GapStep op.command.program) ⟨[], .enter, bankTape r l⟩ n d ∧
      op.command.program.next d = none ∧ (∀ q, d.state ≠ .done q) ∧ d.state ≠ .enter := by
  have bits (i : I) (hi : l.length ≤ r i) : ∀ a ∈ bankCells r 0 l, a.2 i = true :=
    fun a ha => bankCells_set_bit r 0 l i (by simpa using hi) ha
  cases op with
  | data i f =>
    have hi : l.length ≤ r i := by
      by_contra! hi
      simp [BankOp.run, List.getElem?_eq_getElem hi] at h
    exact bank_at_end _ r l (fun a ha => by simp [BankOp.command, bankDataSelect, bits i hi a ha])
  | inc i q =>
    have hi : l.length ≤ r i := by simpa [BankOp.run, Nat.not_lt] using h
    exact bank_at_end _ r l (fun a ha => by simp [BankOp.command, bankIncSelect, bits i hi a ha])
  | dec i q =>
    by_cases hi : l.length ≤ r i
    · exact bank_at_end _ r l (fun a ha => by simp [BankOp.command, bankDecSelect, bits i hi a ha])
    · have hz : r i = 0 := by
        by_contra he
        simp [BankOp.run, Nat.pos_of_ne_zero he, Nat.lt_of_not_ge hi] at h
      cases l with
      | nil => simp at hi
      | cons a l => exact bank_dec_zero r i q a l hz
  | cmp i j f =>
    have hi : l.length ≤ min (r i) (r j) := by simpa [BankOp.run, Nat.not_lt] using h
    exact bank_at_end _ r l (fun a ha => by
      simp [BankOp.command, bankCompareSelect, bits i (hi.trans (min_le_left _ _)) a ha,
        bits j (hi.trans (min_le_right _ _)) a ha])

private theorem bank_run_length {A I Q : Type} [DecidableEq I]
    {op : BankOp A I Q} {r : I → ℕ} {l : List A} {d : BankConfig A I Q}
    (h : op.run r l = some d) : d.data.length = l.length := by
  cases op with
  | data i f =>
    cases hi : l[r i]? <;> simp [BankOp.run, hi] at h
    subst d
    simp
  | inc i q =>
    simp only [BankOp.run] at h
    split at h <;> simp at h
    subst d
    rfl
  | dec i q =>
    simp only [BankOp.run] at h
    split at h <;> simp at h
    subst d
    rfl
  | cmp i j f =>
    simp only [BankOp.run] at h
    split at h <;> simp at h
    subst d
    rfl

private def appendRight {A Q : Type} (r : List A) (c : Config A Q) : Config A Q :=
  { c with after := c.after ++ r }

private theorem gap_step_appendRight {A Q : Type} {P : GapProgram A Q}
    {u v : Config A Q} (h : GapStep P u v) (r : List A) :
    GapStep P (appendRight r u) (appendRight r v) := by
  have hp := (gap_step_iff_move _ _ _).mp h
  apply (gap_step_iff_move _ _ _).mpr
  cases hp with
  | right l t hm => exact .right l (t ++ r) hm
  | left l t hm => exact .left l (t ++ r) hm

private theorem move_appendRight {A Q : Type} {δ : Q → A → Bool → Q → A → Prop}
    {u v : Config A Q} (h : Move δ u v) (r : List A) :
    Move δ (appendRight r u) (appendRight r v) := by
  cases h with
  | right l t hm => exact .right l (t ++ r) hm
  | left l t z hm => exact .left l (t ++ r) z hm

private theorem sweep_halt_appendRight {A Q : Type} (cmd : SweepCommand A Q)
    {d : Config (Option A) (SweepState Q)} (tail : List (Option A))
    (h : cmd.program.next d = none) (he : d.state ≠ .enter) :
    cmd.program.next (appendRight (none :: tail) d) = none := by
  cases ds : d.state <;> try contradiction
  · cases da : d.after with
    | nil => simp [appendRight, GapProgram.next, SweepCommand.program, sweepProgram, ds, da]
    | cons a l =>
      cases ha : cmd.program.act .seek a with
      | none =>
        simpa [appendRight, GapProgram.next, SweepCommand.program, sweepProgram, ds, da] using ha
      | some v =>
        have hr : cmd.program.right .seek = true := rfl
        simp [GapProgram.next, ds, hr, da, ha] at h
  all_goals
    have hr : cmd.program.right d.state = false := by rw [ds]; rfl
    cases hb : d.before.getLast? <;> cases ha : cmd.program.act d.state (d.before.getLast?.getD none) <;>
      simp_all [GapProgram.next, appendRight]

private def readyBank {A I Q M : Type} (d : BankConfig A I Q) (tail : List (Option (BankCell A I))) :
    Config (Option (BankCell A I)) (SweepControl Q M) :=
  ⟨[], .ready d.label, bankTape d.regs d.data ++ none :: tail⟩

private def BankStep {A I Q M : Type} [DecidableEq I]
    (ops : Q → M → BankOp A I Q) (enabled : Q → M → Prop)
    (c d : BankConfig A I Q) : Prop :=
  ∃ mode, enabled c.label mode ∧ (ops c.label mode).run c.regs c.data = some d

private theorem bank_call_sound {A I Q M : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop}
    {u : BankConfig A I Q} {v : Config (Option (BankCell A I)) (SweepControl Q M)}
    {tail : List (Option (BankCell A I))}
    (h : SweepCall (fun q m => (ops q m).command) enabled (readyBank u tail) v) :
    ∃ w, BankStep ops enabled u w ∧ v = readyBank w tail := by
  obtain ⟨q, m, c, d, n, p, hm, hc, hd, hu, rfl, hp⟩ := h
  have hq : u.label = q := by
    simpa [readyBank, lowerSweep, hc, sweepControlState] using congrArg Config.state hu
  subst q
  have he : c = appendRight (none :: tail) ⟨[], .enter, bankTape u.regs u.data⟩ := by
    cases c with
    | mk l t r =>
      change t = .enter at hc
      subst t
      simp [readyBank, lowerSweep, sweepControlState] at hu
      obtain ⟨hl, hr⟩ := hu
      simp [appendRight, ← hl, ← hr]
  subst c
  let op := ops u.label m
  change Path (GapStep op.command.program) _ _ _ at hp
  have halted : op.command.program.next d = none := sweep_halts _ _ hd
  cases hh : op.run u.regs u.data with
  | none =>
    obtain ⟨k, t, ht, ht₀, ht₁, ht₂⟩ := bank_run_failure op u.regs u.data hh
    have hpath := ht.map (appendRight (none :: tail)) (fun _ _ hs => gap_step_appendRight hs _)
    have he := hp.terminal_unique halted hpath (sweep_halt_appendRight _ tail ht₀ ht₂)
    exact (ht₁ p (by simpa only [he, appendRight] using hd)).elim
  | some w =>
    obtain ⟨k, _, hw⟩ := bank_run_success op u.regs u.data hh
    have hpath := hw.map (appendRight (none :: tail)) (fun _ _ hs => gap_step_appendRight hs _)
    have he := hp.terminal_unique halted hpath (sweep_halts _ _ rfl)
    exact ⟨w, ⟨m, hm, hh⟩, by simp [he, readyBank, lowerSweep, appendRight,
      sweepResult, sweepControlState]⟩

private def bankRules {A I Q M : Type} [DecidableEq I]
    (ops : Q → M → BankOp A I Q) (enabled : Q → M → Prop) :=
  GapAct (sweepControlRules (fun q m => (ops q m).command) enabled)

private theorem bank_step_complete {A I Q M : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop} {u v : BankConfig A I Q}
    (h : BankStep ops enabled u v) (tail : List (Option (BankCell A I))) :
    ∃ n ≤ 6 * (u.data.length + 2), Path (Move (bankRules ops enabled))
      (compileGap (readyBank (M := M) u tail)) n (compileGap (readyBank (M := M) v tail)) := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨k, hk, hp⟩ := bank_run_success (ops u.label m) u.regs u.data he
  obtain ⟨n, hn, hpath⟩ := sweep_control_move_path (commands := fun q m => (ops q m).command) hm hp none
  refine ⟨n, by omega, ?_⟩
  simpa [bankRules, appendRight, compileGap, readyBank, extendRight, lowerSweep, sweepResult,
    sweepControlState, List.append_assoc] using
      hpath.map (appendRight tail) (fun _ _ hs => move_appendRight hs tail)

private theorem bank_path_length {A I Q M : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop} {u v : BankConfig A I Q}
    {n : ℕ} (h : Path (BankStep ops enabled) u n v) : v.data.length = u.data.length := by
  induction h with
  | nil => rfl
  | snoc _ he ih =>
    obtain ⟨m, _, hh⟩ := he
    exact (bank_run_length hh).trans ih

private theorem bank_path_complete {A I Q M : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop} {u v : BankConfig A I Q} {n : ℕ}
    (h : Path (BankStep ops enabled) u n v) (tail : List (Option (BankCell A I))) :
    ∃ k ≤ n * (6 * (u.data.length + 2)), Path (Move (bankRules ops enabled))
      (compileGap (readyBank (M := M) u tail)) k (compileGap (readyBank (M := M) v tail)) := by
  induction h with
  | nil => exact ⟨0, by simp, .nil⟩
  | snoc hp he ih =>
    obtain ⟨k, hk, h₁⟩ := ih
    obtain ⟨j, hj, h₂⟩ := bank_step_complete he tail
    rw [bank_path_length hp] at hj
    exact ⟨k + j, by rw [Nat.succ_mul]; exact Nat.add_le_add hk hj, h₁.trans h₂⟩

private theorem bank_accept_sound {A I Q M : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop} {F : Q → Prop}
    {u : BankConfig A I Q} {n : ℕ} {tail : List (Option (BankCell A I))}
    (h : Accepted (bankRules ops enabled) (acceptGap (sweepAccept F))
      (compileGap (readyBank (M := M) u tail)) n) :
    ∃ k v, Path (BankStep ops enabled) u k v ∧ F v.label := by
  obtain ⟨j, _, t, hp, ht⟩ := h
  obtain ⟨s, hs, ha, _⟩ := sweep_control_move_sound (q := u.label) rfl hp ht
  have lift {s} (h : Relation.ReflTransGen
      (SweepCall (fun q m => (ops q m).command) enabled) (readyBank u tail) s) :
      ∃ k v, Path (BankStep ops enabled) u k v ∧ s = readyBank v tail := by
    induction h with
    | refl => exact ⟨0, u, .nil, rfl⟩
    | tail _ he ih =>
      obtain ⟨k, v, hv, rfl⟩ := ih
      obtain ⟨w, hw, rfl⟩ := bank_call_sound he
      exact ⟨k + 1, w, hv.snoc hw, rfl⟩
  obtain ⟨k, v, hv, rfl⟩ := lift hs
  exact ⟨k, v, hv, ha⟩
private abbrev BitStmt (K L : Type) :=
  Turing.TM2.Stmt (fun _ : K => Bool) L (Option Bool)

private def redirectStmt {K L L' : Type} (enter : L → L') (exit : Option L') :
    BitStmt K L → BitStmt K L'
  | .push k f p => .push k f (redirectStmt enter exit p)
  | .peek k f p => .peek k f (redirectStmt enter exit p)
  | .pop k f p => .pop k f (redirectStmt enter exit p)
  | .load f p => .load f (redirectStmt enter exit p)
  | .branch f p q => .branch f (redirectStmt enter exit p) (redirectStmt enter exit q)
  | .goto f => .goto (enter ∘ f)
  | .halt => match exit with
    | none => .halt
    | some l => .goto (fun _ => l)

private def redirectCfg {K L L' : Type} (enter : L → L') (exit : Option L')
    (c : Turing.TM2.Cfg (fun _ : K => Bool) L (Option Bool)) :
    Turing.TM2.Cfg (fun _ : K => Bool) L' (Option Bool) :=
  ⟨c.l.elim exit (fun l => some (enter l)), c.var, c.stk⟩

private theorem redirect_stepAux {K L L' : Type} [DecidableEq K]
    (enter : L → L') (exit : Option L') (p : BitStmt K L) (v : Option Bool) (s : K → Word) :
    Turing.TM2.stepAux (redirectStmt enter exit p) v s =
      redirectCfg enter exit (Turing.TM2.stepAux p v s) := by
  induction p generalizing v s with
  | push k f p ih | peek k f p ih | pop k f p ih | load f p ih =>
    exact ih _ _
  | branch f p q ihp ihq =>
    cases h : f v <;> simp [Turing.TM2.stepAux, redirectStmt, h, ihp, ihq]
  | goto f => rfl
  | halt => cases exit <;> rfl

private structure BitRoutine (K : Type) where
  L : Type
  labels : Fintype L
  entry : L
  code : L → BitStmt K L

private def BitRoutine.cfg {K : Type} (p : BitRoutine K) (l : Option p.L)
    (v : Option Bool) (s : K → Word) :
    Turing.TM2.Cfg (fun _ : K => Bool) p.L (Option Bool) :=
  ⟨l, v, s⟩

private abbrev BitRoutine.step {K : Type} [DecidableEq K] (p : BitRoutine K) :=
  Turing.TM2.step p.code

private def BitRoutine.Runs {K : Type} [DecidableEq K] (p : BitRoutine K) (n : ℕ)
    (v : Option Bool) (s : K → Word) (v' : Option Bool) (s' : K → Word) : Prop :=
  Path (fun a b => p.step a = some b) (p.cfg (some p.entry) v s) n (p.cfg none v' s')

private theorem redirect_path {K : Type} [DecidableEq K] {p q : BitRoutine K}
    (enter : p.L → q.L) (exit : Option q.L)
    (hcode : ∀ l, q.code (enter l) = redirectStmt enter exit (p.code l))
    {u w : Turing.TM2.Cfg (fun _ : K => Bool) p.L (Option Bool)} {n : ℕ}
    (h : Path (fun a b => p.step a = some b) u n w) :
    Path (fun a b => q.step a = some b) (redirectCfg enter exit u) n
      (redirectCfg enter exit w) := by
  apply h.map
  rintro ⟨l, v, s⟩ b hb
  cases l with
  | none => simp [BitRoutine.step, Turing.TM2.step] at hb
  | some l =>
    change some (Turing.TM2.stepAux (p.code l) v s) = some b at hb
    cases Option.some.inj hb
    change some (Turing.TM2.stepAux (q.code (enter l)) v s) = _
    rw [hcode, redirect_stepAux]

private def BitRoutine.seq {K : Type} (p q : BitRoutine K) : BitRoutine K :=
  letI := p.labels
  letI := q.labels
  { L := p.L ⊕ q.L
    labels := inferInstance
    entry := .inl p.entry
    code := fun
      | .inl l => redirectStmt Sum.inl (some (.inr q.entry)) (p.code l)
      | .inr l => redirectStmt Sum.inr none (q.code l) }

private theorem BitRoutine.runs_seq {K : Type} [DecidableEq K] {p q : BitRoutine K}
    {m n : ℕ} {v w z : Option Bool} {s t u : K → Word}
    (hp : p.Runs m v s w t) (hq : q.Runs n w t z u) :
    (p.seq q).Runs (m + n) v s z u := by
  have h₁ := redirect_path (q := p.seq q) Sum.inl (some (.inr q.entry)) (fun _ => rfl) hp
  have h₂ := redirect_path (q := p.seq q) Sum.inr none (fun _ => rfl) hq
  exact h₁.trans h₂

private def BitRoutine.atom {K : Type}
    (emit : BitStmt K Unit → BitStmt K Unit) : BitRoutine K where
  L := Unit
  labels := inferInstance
  entry := ()
  code := fun _ => emit .halt

private def BitRoutine.push {K : Type} (k : K) (w : Word) : BitRoutine K :=
  .atom (emitStack k w)

private theorem BitRoutine.runs_push {K : Type} [DecidableEq K] (k : K) (w : Word)
    (v : Option Bool) (s : K → Word) :
    (BitRoutine.push k w).Runs 1 v s v (Function.update s k (w ++ s k)) := by
  apply Path.single
  change some (Turing.TM2.stepAux (emitStack k w .halt) v s) = _
  rw [stepAux_emitStack]
  rfl

private def BitRoutine.drain {K : Type} (src : K) (p q : BitRoutine K) : BitRoutine K :=
  letI := p.labels
  letI := q.labels
  { L := Unit ⊕ (p.L ⊕ q.L)
    labels := inferInstance
    entry := .inl ()
    code := fun
      | .inl _ =>
        .pop src (fun _ a => a)
          (.branch Option.isSome (.goto fun a => if a.getD false then
              .inr (.inr q.entry) else .inr (.inl p.entry)) .halt)
      | .inr (.inl l) =>
        redirectStmt (fun a => .inr (.inl a)) (some (.inl ())) (p.code l)
      | .inr (.inr l) =>
        redirectStmt (fun a => .inr (.inr a)) (some (.inl ())) (q.code l) }

private theorem BitRoutine.runs_drain_nil {K : Type} [DecidableEq K] {src : K}
    {p q : BitRoutine K} {v : Option Bool} {s : K → Word} (h : s src = []) :
    (BitRoutine.drain src p q).Runs 1 v s none s := by
  apply Path.single
  change some (Turing.TM2.stepAux ((BitRoutine.drain src p q).code (.inl ())) v s) = _
  simp only [BitRoutine.drain, Turing.TM2.stepAux, h, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, BitRoutine.cfg]
  rw [← h, Function.update_eq_self]

private theorem BitRoutine.runs_drain_cons {K : Type} [DecidableEq K] {src : K}
    {p q : BitRoutine K} {v w z : Option Bool} {s t u : K → Word} {b : Bool} {l : Word}
    {m n : ℕ} (h : s src = b :: l)
    (hp : (if b then q else p).Runs m (some b) (Function.update s src l) w t)
    (hq : (BitRoutine.drain src p q).Runs n w t z u) :
    (BitRoutine.drain src p q).Runs (1 + m + n) v s z u := by
  let r := BitRoutine.drain src p q
  cases b with
  | false =>
    change p.Runs m (some false) _ w t at hp
    have h₁ : r.step (r.cfg (some r.entry) v s) =
        some (r.cfg (some (.inr (.inl p.entry))) (some false) (Function.update s src l)) := by
      change some (Turing.TM2.stepAux (r.code r.entry) v s) = _
      simp [r, BitRoutine.drain, Turing.TM2.stepAux, h, BitRoutine.cfg]
    have h₂ := redirect_path (q := r) (fun a => .inr (.inl a)) (some (.inl ())) (fun _ => rfl) hp
    exact ((Path.single (step := fun a b => r.step a = some b) h₁).trans h₂).trans hq
  | true =>
    change q.Runs m (some true) _ w t at hp
    have h₁ : r.step (r.cfg (some r.entry) v s) =
        some (r.cfg (some (.inr (.inr q.entry))) (some true) (Function.update s src l)) := by
      change some (Turing.TM2.stepAux (r.code r.entry) v s) = _
      simp [r, BitRoutine.drain, Turing.TM2.stepAux, h, BitRoutine.cfg]
    have h₂ := redirect_path (q := r) (fun a => .inr (.inr a)) (some (.inl ())) (fun _ => rfl) hp
    exact ((Path.single (step := fun a b => r.step a = some b) h₁).trans h₂).trans hq

private theorem Path.iterate_eq {C : Type} {step : C → Option C} {u v : C} {n : ℕ}
    (p : Path (fun a b => step a = some b) u n v) :
    (fun a : Option C => a.bind step)^[n] (some u) = some v := by
  induction p with
  | nil => rfl
  | snoc _ h ih => rw [Function.iterate_succ_apply', ih]; exact h

private def BitRoutine.emitTwo {K : Type} (i j : K) (u w : Word) : BitRoutine K :=
  .atom (fun q => emitStack i u (emitStack j w q))

private theorem BitRoutine.runs_emitTwo {K : Type} [DecidableEq K]
    (i j : K) (hij : i ≠ j) (u w : Word) (v : Option Bool) (s : K → Word) :
    (BitRoutine.emitTwo i j u w).Runs 1 v s v
      (Function.update (Function.update s i (u ++ s i)) j (w ++ s j)) := by
  apply Path.single
  change some (Turing.TM2.stepAux (emitStack i u (emitStack j w .halt)) v s) = _
  rw [stepAux_emitStack, stepAux_emitStack, Function.update_of_ne hij.symm]
  rfl

private def BitRoutine.transfer {K : Type} (src i j : K) (f g : Bool → Word) : BitRoutine K :=
  .drain src (.emitTwo i j (f false) (g false)) (.emitTwo i j (f true) (g true))

private def transferResult {K : Type} [DecidableEq K] (src i j : K) (f g : Bool → Word)
    (s : K → Word) : K → Word :=
  Function.update (Function.update (Function.update s src [])
    i ((s src).reverse.flatMap f ++ s i)) j ((s src).reverse.flatMap g ++ s j)

private theorem BitRoutine.runs_transfer {K : Type} [DecidableEq K] {src i j : K}
    (hsi : src ≠ i) (hsj : src ≠ j) (hij : i ≠ j)
    (f g : Bool → Word) (v : Option Bool) (s : K → Word) :
    (BitRoutine.transfer src i j f g).Runs (2 * (s src).length + 1) v s none
      (transferResult src i j f g s) := by
  generalize h : s src = l
  induction l generalizing v s with
  | nil =>
    have he : transferResult src i j f g s = s := by
      simp only [transferResult, h, List.reverse_nil, List.flatMap_nil, List.nil_append]
      have hs : Function.update s src [] = s := h ▸ Function.update_eq_self src s
      rw [hs, Function.update_eq_self, Function.update_eq_self]
    rw [he]
    exact BitRoutine.runs_drain_nil h
  | cons b l ih =>
    let t := Function.update (Function.update (Function.update s src l)
      i (f b ++ s i)) j (g b ++ s j)
    have ht : t src = l := by simp [t, Function.update_of_ne hsi, Function.update_of_ne hsj]
    have hp : (if b then BitRoutine.emitTwo i j (f true) (g true)
        else BitRoutine.emitTwo i j (f false) (g false)).Runs 1 (some b)
        (Function.update s src l) (some b) t := by
      cases b <;> simpa [t, Function.update_of_ne hsi.symm, Function.update_of_ne hsj.symm] using
        BitRoutine.runs_emitTwo i j hij (f _) (g _) (some _) (Function.update s src l)
    have hq := ih (some b) t ht
    have he : transferResult src i j f g t = transferResult src i j f g s := by
      have hi : t i = f b ++ s i := by simp [t, Function.update_of_ne hij]
      have hj : t j = g b ++ s j := by simp [t]
      funext k
      by_cases hkj : k = j
      · subst k
        simp [transferResult, ht, hj, h, List.append_assoc]
      by_cases hki : k = i
      · subst k
        simp [transferResult, ht, hi, h, List.append_assoc, Function.update_of_ne hij]
      by_cases hks : k = src
      · subst k
        simp [transferResult, Function.update_of_ne hsi, Function.update_of_ne hsj]
      simp [transferResult, t, Function.update_of_ne hki, Function.update_of_ne hkj,
        Function.update_of_ne hks]
    have hr := BitRoutine.runs_drain_cons (v := v) h hp hq
    change (BitRoutine.transfer src i j f g).Runs _ _ _ _ _ at hr
    rw [he, show 1 + 1 + (2 * l.length + 1) = 2 * (b :: l).length + 1 by simp; omega] at hr
    exact hr

private theorem BitRoutine.runs_drain_inv {K : Type} [DecidableEq K] {src : K}
    {p q : BitRoutine K} (inv : Word → (K → Word) → Prop) (cost : ℕ)
    (hsrc : ∀ l s, inv l s → s src = l)
    (hstep : ∀ b l s, inv (b :: l) s →
      ∃ n ≤ cost, ∃ v t, (if b then q else p).Runs n (some b) (Function.update s src l) v t ∧
        inv l t)
    {v : Option Bool} {l : Word} {s : K → Word} (hs : inv l s) :
    ∃ n ≤ (cost + 1) * l.length + 1, ∃ t,
      (BitRoutine.drain src p q).Runs n v s none t ∧ inv [] t := by
  induction l generalizing v s with
  | nil => exact ⟨1, by simp, s, BitRoutine.runs_drain_nil (hsrc _ _ hs), hs⟩
  | cons b l ih =>
    obtain ⟨m, hm, w, t, hp, ht⟩ := hstep b l s hs
    obtain ⟨n, hn, u, hq, hu⟩ := ih ht (v := w)
    refine ⟨1 + m + n, ?_, u, BitRoutine.runs_drain_cons (hsrc _ _ hs) hp hq, hu⟩
    rw [List.length_cons, Nat.mul_succ]
    omega

private inductive LoadStack where
  | input | output | buffer | length | count | scratch | work | total
  deriving DecidableEq

private instance : Fintype LoadStack :=
  Fintype.ofList [.input, .output, .buffer, .length, .count, .scratch, .work, .total]
    (by intro k; cases k <;> simp)

private structure LoadData where
  input : Word := []
  output : Word := []
  buffer : Word := []
  length : ℕ := 0
  count : ℕ := 0
  scratch : ℕ := 0
  work : ℕ := 0
  total : ℕ := 0

private def LoadData.stacks (d : LoadData) : LoadStack → Word
  | .input => d.input
  | .output => d.output
  | .buffer => d.buffer
  | .length => List.replicate d.length true
  | .count => List.replicate d.count true
  | .scratch => List.replicate d.scratch true
  | .work => List.replicate d.work true
  | .total => List.replicate d.total true

private def loadMark (_ : Bool) : Word := [true]

private def loadSkip (_ : Bool) : Word := []

private def addLength : BitRoutine LoadStack :=
  (BitRoutine.transfer .length .scratch .work loadMark loadMark).seq
    (BitRoutine.transfer .scratch .length .work loadMark loadSkip)

private theorem addLength_runs (d : LoadData) (v : Option Bool) (hs : d.scratch = 0) :
    addLength.Runs (4 * d.length + 2) v d.stacks none
      { d with work := d.length + d.work }.stacks := by
  let t := { d with length := 0, scratch := d.length, work := d.length + d.work }
  have ht : transferResult .length .scratch .work loadMark loadMark d.stacks = t.stacks := by
    funext k
    cases k <;> simp [transferResult, t, LoadData.stacks, loadMark, hs,
      List.flatMap_replicate, Function.update_apply]
  have hu : transferResult .scratch .length .work loadMark loadSkip t.stacks =
      { d with work := d.length + d.work }.stacks := by
    funext k
    cases k <;> simp [transferResult, t, LoadData.stacks, loadMark, loadSkip, hs,
      List.flatMap_replicate, Function.update_apply]
  have hp := BitRoutine.runs_transfer (src := LoadStack.length) (i := .scratch) (j := .work)
    (by decide) (by decide) (by decide) loadMark loadMark v d.stacks
  have hq := BitRoutine.runs_transfer (src := LoadStack.scratch) (i := .length) (j := .work)
    (by decide) (by decide) (by decide) loadMark loadSkip none t.stacks
  rw [ht, show (d.stacks .length).length = d.length by simp [LoadData.stacks]] at hp
  rw [hu, show (t.stacks .scratch).length = d.length by simp [t, LoadData.stacks]] at hq
  simpa only [addLength, show (2 * d.length + 1) + (2 * d.length + 1) = 4 * d.length + 2 by omega]
    using BitRoutine.runs_seq hp hq

private theorem load_drain_count (m : ℕ) (d : LoadData) (v : Option Bool) (hs : d.scratch = 0) :
    (BitRoutine.drain .count addLength addLength).Runs ((4 * d.length + 3) * m + 1)
      v { d with count := m }.stacks none { d with count := 0, work := m * d.length + d.work }.stacks := by
  induction m generalizing d v with
  | zero =>
    simpa using BitRoutine.runs_drain_nil (src := LoadStack.count) (p := addLength) (q := addLength)
      (v := v) (s := {d with count := 0}.stacks) rfl
  | succ m ih =>
    let t := { d with count := m }
    let u := { t with work := d.length + d.work }
    have hstack :
        Function.update (β := fun _ : LoadStack => Word) { d with count := m + 1 }.stacks .count (List.replicate m true) =
          t.stacks := by
      funext k
      cases k <;> simp [t, LoadData.stacks, Function.update_apply]
    have hp := addLength_runs t (some true) hs
    have hq := ih u none hs
    have hl : { d with count := m + 1 }.stacks .count = true :: List.replicate m true := by
      simp [LoadData.stacks, List.replicate_succ]
    have hp' : (if true then addLength else addLength).Runs (4 * d.length + 2) (some true)
        (Function.update (β := fun _ : LoadStack => Word) { d with count := m + 1 }.stacks .count (List.replicate m true))
        none u.stacks := by
      rw [hstack]
      exact hp
    have h := BitRoutine.runs_drain_cons (v := v) hl hp' hq
    have hcost : 1 + (4 * d.length + 2) + ((4 * d.length + 3) * m + 1) =
        (4 * d.length + 3) * (m + 1) + 1 := by rw [Nat.mul_succ]; omega
    have hwork : m * d.length + (d.length + d.work) = (m + 1) * d.length + d.work := by
      rw [Nat.succ_mul]
      omega
    simpa only [u, t, hcost, hwork] using h

private def multiplyCount : BitRoutine LoadStack :=
  (BitRoutine.drain .count addLength addLength).seq
    (BitRoutine.transfer .work .count .scratch loadMark loadSkip)

private theorem multiplyCount_runs (d : LoadData) (v : Option Bool)
    (hs : d.scratch = 0) (hw : d.work = 0) :
    multiplyCount.Runs ((6 * d.length + 3) * d.count + 2) v d.stacks none
      { d with count := d.count * d.length }.stacks := by
  let t := { d with count := 0, work := d.count * d.length }
  have ht : transferResult .work .count .scratch loadMark loadSkip t.stacks =
      { d with count := d.count * d.length }.stacks := by
    funext k
    cases k <;> simp [transferResult, t, LoadData.stacks, loadMark, loadSkip, hw,
      List.flatMap_replicate, Function.update_apply]
  have hp : (BitRoutine.drain .count addLength addLength).Runs ((4 * d.length + 3) * d.count + 1) v d.stacks none t.stacks := by
    have hd := load_drain_count d.count d v hs
    have he' : {d with count := 0, work := d.count * d.length + d.work} = t := by
      simp [t, hw]
    rw [← he']
    exact hd
  have hq := BitRoutine.runs_transfer (src := LoadStack.work) (i := .count) (j := .scratch)
    (by decide) (by decide) (by decide) loadMark loadSkip none t.stacks
  rw [ht, show (t.stacks .work).length = d.count * d.length by simp [t, LoadData.stacks]] at hq
  have hcost : (4 * d.length + 3) * d.count + 1 + (2 * (d.count * d.length) + 1) =
      (6 * d.length + 3) * d.count + 2 := by
    ring
  simpa only [multiplyCount, hcost] using BitRoutine.runs_seq hp hq

private def countPower : ℕ → BitRoutine LoadStack
  | 0 => BitRoutine.push .count []
  | n + 1 => (countPower n).seq multiplyCount

private noncomputable def countPowerTime (a : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 => countPowerTime a n +
      ((6 * Polynomial.X + 3) * (Polynomial.C a * Polynomial.X ^ n) + 2)

private theorem countPower_runs (n a : ℕ) (d : LoadData) (v : Option Bool)
    (hc : d.count = a) (hs : d.scratch = 0) (hw : d.work = 0) :
    ∃ w, (countPower n).Runs ((countPowerTime a n).eval d.length) v d.stacks w
      { d with count := a * d.length ^ n }.stacks := by
  induction n with
  | zero =>
    refine ⟨v, ?_⟩
    have he : { d with count := a }.stacks = d.stacks := by rw [← hc]
    simpa only [countPower, countPowerTime, Polynomial.eval_one, pow_zero, Nat.mul_one, he,
      List.nil_append, Function.update_eq_self] using
      BitRoutine.runs_push LoadStack.count [] v d.stacks
  | succ n ih =>
    obtain ⟨w, hp⟩ := ih
    have hq := multiplyCount_runs { d with count := a * d.length ^ n } w hs hw
    refine ⟨none, ?_⟩
    simpa [countPower, countPowerTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, pow_succ, Nat.mul_assoc] using BitRoutine.runs_seq hp hq

private theorem computeCount (p : Polynomial ℕ) :
    ∃ (code : BitRoutine LoadStack) (time : Polynomial ℕ),
      ∀ (d : LoadData) (v : Option Bool), d.count = 0 → d.scratch = 0 → d.work = 0 →
        ∃ n ≤ time.eval d.length, ∃ w,
          code.Runs n v d.stacks w { d with total := p.eval d.length + d.total }.stacks := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨pc, pt, hp⟩ := ihp
    obtain ⟨qc, qt, hq⟩ := ihq
    refine ⟨pc.seq qc, pt + qt, ?_⟩
    intro d v hc hs hw
    obtain ⟨n, hn, w, hr⟩ := hp d v hc hs hw
    obtain ⟨m, hm, z, ht⟩ := hq {d with total := p.eval d.length + d.total} w hc hs hw
    refine ⟨n + m, by simpa only [Polynomial.eval_add] using Nat.add_le_add hn hm, z, ?_⟩
    simpa only [Polynomial.eval_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      BitRoutine.runs_seq hr ht
  | monomial k a =>
    refine ⟨((BitRoutine.push .count (List.replicate a true)).seq (countPower k)).seq
      (BitRoutine.transfer .count .total .scratch loadMark loadSkip),
      1 + countPowerTime a k + (2 * (Polynomial.C a * Polynomial.X ^ k) + 1), ?_⟩
    intro d v hc hs hw
    let t := {d with count := a}
    let u := {t with count := a * d.length ^ k}
    have ht : Function.update d.stacks .count (List.replicate a true ++ d.stacks .count) =
        t.stacks := by
      funext j
      cases j <;> simp [t, LoadData.stacks, hc, Function.update_apply]
    have hr := BitRoutine.runs_push LoadStack.count (List.replicate a true) v d.stacks
    rw [ht] at hr
    obtain ⟨w, hp⟩ := countPower_runs k a t v rfl hs hw
    have hu : transferResult .count .total .scratch loadMark loadSkip u.stacks =
        {d with total := (Polynomial.monomial k a).eval d.length + d.total}.stacks := by
      funext j
      cases j <;> simp [u, t, LoadData.stacks, transferResult, loadMark, loadSkip, hc,
        List.flatMap_replicate, Function.update_apply, Polynomial.eval_monomial]
    have hq := BitRoutine.runs_transfer (src := LoadStack.count) (i := .total) (j := .scratch)
      (by decide) (by decide) (by decide) loadMark loadSkip w u.stacks
    rw [hu, show (u.stacks .count).length = a * d.length ^ k by simp [u, LoadData.stacks]] at hq
    refine ⟨1 + (countPowerTime a k).eval d.length + (2 * (a * d.length ^ k) + 1), ?_, none, ?_⟩
    · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    · exact BitRoutine.runs_seq (BitRoutine.runs_seq hr hp) hq

private def blocks (n : ℕ) (u : Word) : Word := (List.replicate n u).flatten

private theorem blocks_add (n m : ℕ) (u : Word) :
    blocks (n + m) u = blocks n u ++ blocks m u := by
  unfold blocks
  rw [List.replicate_add, List.flatten_append]

private theorem blocks_twice (m : ℕ) (u : Word) : blocks m (u ++ u) = blocks (m + m) u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + (1 + 1) by omega, blocks_add, blocks_add]
    simpa [blocks, List.replicate_succ', List.append_assoc] using
      congrArg (· ++ u ++ u) ih

private theorem length_blocks (n : ℕ) (u : Word) : (blocks n u).length = n * u.length := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    change (u ++ blocks n u).length = (n + 1) * u.length
    rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem flatMap_length_le {A B : Type} (f : A → List B) (l : List A) (C : ℕ)
    (h : ∀ a, (f a).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h a) ih).trans_eq (Nat.add_comm _ _)

private def loadPrefix (p s : Word) (tag : Bool → Word) : BitRoutine LoadStack :=
  ((BitRoutine.push .buffer p.reverse).seq
    (BitRoutine.transfer .input .length .buffer loadMark (fun b => (tag b).reverse))).seq
    (BitRoutine.push .buffer s.reverse)

private theorem loadPrefix_runs (p s x : Word) (tag : Bool → Word) :
    (loadPrefix p s tag).Runs (2 * x.length + 3) none { input := x : LoadData }.stacks none
      { length := x.length, buffer := (p ++ x.flatMap tag ++ s).reverse : LoadData }.stacks := by
  let d : LoadData := { input := x }
  let t := { d with buffer := p.reverse }
  let u : LoadData := { length := x.length, buffer := (p ++ x.flatMap tag).reverse }
  have ht : Function.update d.stacks LoadStack.buffer (p.reverse ++ d.stacks .buffer) = t.stacks := by
    funext k
    cases k <;> simp [d, t, LoadData.stacks]
  have hu : transferResult .input .length .buffer loadMark (fun b => (tag b).reverse) t.stacks =
      u.stacks := by
    have hx : x.reverse.flatMap loadMark = List.replicate x.length true := by
      have all (l : Word) : l.flatMap loadMark = List.replicate l.length true := by
        induction l with
        | nil => rfl
        | cons b l ih => simp [loadMark, ih, List.replicate_succ]
      simpa using all x.reverse
    funext k
    cases k <;> simp [t, u, d, LoadData.stacks, transferResult, hx, List.reverse_flatMap,
      Function.comp_def]
  have he : Function.update u.stacks LoadStack.buffer (s.reverse ++ u.stacks .buffer) =
      { length := x.length, buffer := (p ++ x.flatMap tag ++ s).reverse : LoadData }.stacks := by
    funext k
    cases k <;> simp [u, LoadData.stacks]
  have hp := BitRoutine.runs_push LoadStack.buffer p.reverse none d.stacks
  rw [ht] at hp
  have hq := BitRoutine.runs_transfer (src := LoadStack.input) (i := .length) (j := .buffer)
    (by decide) (by decide) (by decide) loadMark (fun b => (tag b).reverse) none t.stacks
  rw [hu] at hq
  have hr := BitRoutine.runs_push LoadStack.buffer s.reverse none u.stacks
  rw [he] at hr
  have hcost : 1 + (2 * (t.stacks .input).length + 1) + 1 = 2 * x.length + 3 := by
    simp [t, d, LoadData.stacks]
    omega
  simpa only [loadPrefix, hcost] using BitRoutine.runs_seq (BitRoutine.runs_seq hp hq) hr

private def loadTail (blank fuel win : Word) (c : ℕ) : BitRoutine LoadStack :=
  (((((BitRoutine.transfer .total .scratch .buffer loadMark (fun _ => blank.reverse)).seq
      (BitRoutine.transfer .scratch .total .buffer loadMark (fun _ => fuel.reverse))).seq
      (BitRoutine.push .buffer [false])).seq
      (BitRoutine.transfer .total .buffer .scratch (fun _ => (win ++ win).reverse) loadSkip)).seq
      (BitRoutine.transfer .length .buffer .scratch (fun _ => win.reverse) loadSkip)).seq
      (BitRoutine.push .buffer (blocks c win).reverse)

private theorem loadTail_runs (blank fuel win buf : Word) (c m n : ℕ) (v : Option Bool) :
    (loadTail blank fuel win c).Runs (6 * m + 2 * n + 6)
      v { buffer := buf.reverse, length := n, total := m : LoadData }.stacks none
      { buffer := (buf ++ blocks m blank ++ blocks m fuel ++ [false] ++
          blocks (c + n + 2 * m) win).reverse : LoadData }.stacks := by
  let b₁ := buf ++ blocks m blank
  let b₂ := b₁ ++ blocks m fuel
  let b₃ := b₂ ++ [false]
  let b₄ := b₃ ++ blocks m (win ++ win)
  let b₅ := b₄ ++ blocks n win
  let d : LoadData := { buffer := buf.reverse, length := n, total := m }
  let d₁ : LoadData := { buffer := b₁.reverse, length := n, scratch := m }
  let d₂ : LoadData := { buffer := b₂.reverse, length := n, total := m }
  let d₃ : LoadData := { buffer := b₃.reverse, length := n, total := m }
  let d₄ : LoadData := { buffer := b₄.reverse, length := n }
  let d₅ : LoadData := { buffer := b₅.reverse }
  let d₆ : LoadData := { buffer := (b₃ ++ blocks (c + n + 2 * m) win).reverse }
  have h₁ : transferResult .total .scratch .buffer loadMark (fun _ => blank.reverse) d.stacks =
      d₁.stacks := by
    funext k
    cases k <;> simp [transferResult, d, d₁, b₁, LoadData.stacks, loadMark,
      List.flatMap_replicate, List.reverse_flatten, blocks]
  have h₂ : transferResult .scratch .total .buffer loadMark (fun _ => fuel.reverse) d₁.stacks =
      d₂.stacks := by
    funext k
    cases k <;> simp [transferResult, d₁, d₂, b₂, LoadData.stacks, loadMark,
      List.flatMap_replicate, List.reverse_flatten, blocks]
  have h₃ : Function.update d₂.stacks LoadStack.buffer ([false] ++ d₂.stacks .buffer) =
      d₃.stacks := by
    funext k
    cases k <;> simp [d₂, d₃, b₃, LoadData.stacks]
  have h₄ : transferResult .total .buffer .scratch (fun _ => (win ++ win).reverse) loadSkip d₃.stacks =
      d₄.stacks := by
    funext k
    cases k <;> simp [transferResult, d₃, d₄, b₄, LoadData.stacks, loadSkip,
      List.flatMap_replicate, List.reverse_flatten, blocks]
  have h₅ : transferResult .length .buffer .scratch (fun _ => win.reverse) loadSkip d₄.stacks =
      d₅.stacks := by
    funext k
    cases k <;> simp [transferResult, d₄, d₅, b₅, LoadData.stacks, loadSkip,
      List.flatMap_replicate, List.reverse_flatten, blocks]
  have h₆ : Function.update d₅.stacks LoadStack.buffer ((blocks c win).reverse ++ d₅.stacks .buffer) =
      d₆.stacks := by
    have hl : b₅ ++ blocks c win = b₃ ++ blocks (c + n + 2 * m) win := by
      rw [show c + n + 2 * m = m + m + n + c by omega, blocks_add, blocks_add, ← blocks_twice]
      simp [b₅, b₄, List.append_assoc]
    funext k
    cases k <;> simp [d₅, d₆, LoadData.stacks, ← hl]
  have hp₁ := BitRoutine.runs_transfer (src := LoadStack.total) (i := .scratch) (j := .buffer)
    (by decide) (by decide) (by decide) loadMark (fun _ => blank.reverse) v d.stacks
  have hp₂ := BitRoutine.runs_transfer (src := LoadStack.scratch) (i := .total) (j := .buffer)
    (by decide) (by decide) (by decide) loadMark (fun _ => fuel.reverse) none d₁.stacks
  have hp₃ := BitRoutine.runs_push LoadStack.buffer [false] none d₂.stacks
  have hp₄ := BitRoutine.runs_transfer (src := LoadStack.total) (i := .buffer) (j := .scratch)
    (by decide) (by decide) (by decide) (fun _ => (win ++ win).reverse) loadSkip none d₃.stacks
  have hp₅ := BitRoutine.runs_transfer (src := LoadStack.length) (i := .buffer) (j := .scratch)
    (by decide) (by decide) (by decide) (fun _ => win.reverse) loadSkip none d₄.stacks
  have hp₆ := BitRoutine.runs_push LoadStack.buffer (blocks c win).reverse none d₅.stacks
  rw [h₁] at hp₁
  rw [h₂] at hp₂
  rw [h₃] at hp₃
  rw [h₄] at hp₄
  rw [h₅] at hp₅
  rw [h₆] at hp₆
  have h := BitRoutine.runs_seq
    (BitRoutine.runs_seq (BitRoutine.runs_seq (BitRoutine.runs_seq (BitRoutine.runs_seq hp₁ hp₂) hp₃) hp₄) hp₅)
    hp₆
  have hcost : 2 * (d.stacks .total).length + 1 + (2 * (d₁.stacks .scratch).length + 1) + 1 +
      (2 * (d₃.stacks .total).length + 1) + (2 * (d₄.stacks .length).length + 1) + 1 =
      6 * m + 2 * n + 6 := by
    simp [d, d₁, d₃, d₄, LoadData.stacks]
    omega
  simpa only [loadTail, hcost, d, d₆, b₁, b₂, b₃] using h

private def loadReverse : BitRoutine LoadStack :=
  BitRoutine.transfer .buffer .output .scratch (fun b => [b]) loadSkip

private theorem loadReverse_runs (w : Word) :
    loadReverse.Runs (2 * w.length + 1) none { buffer := w.reverse : LoadData }.stacks none
      { output := w : LoadData }.stacks := by
  let d : LoadData := { buffer := w.reverse }
  have h : transferResult .buffer .output .scratch (fun b => [b]) loadSkip d.stacks =
      { output := w : LoadData }.stacks := by
    funext k
    cases k <;> simp [d, LoadData.stacks, transferResult, loadSkip]
  have hp := BitRoutine.runs_transfer (src := LoadStack.buffer) (i := .output) (j := .scratch)
    (by decide) (by decide) (by decide) (fun b => [b]) loadSkip none d.stacks
  rw [h] at hp
  simpa [d, LoadData.stacks, loadReverse] using hp

private noncomputable def loadStream (lead suffix : Word) (tag : Bool → Word)
    (blank fuel win : Word) (base : ℕ) (budget : Polynomial ℕ) (x : Word) : Word :=
  let m := budget.eval x.length
  lead ++ x.flatMap tag ++ suffix ++ blocks m blank ++ blocks m fuel ++ [false] ++
    blocks (base + x.length + 2 * m) win

private def BitRoutine.machine (code : BitRoutine LoadStack) : Turing.FinTM2 :=
  { K := LoadStack
    k₀ := .input
    k₁ := .output
    Γ := fun _ => Bool
    Λ := code.L
    ΛFin := code.labels
    main := code.entry
    σ := Option Bool
    initialState := none
    m := code.code }

private theorem BitRoutine.machine_init (code : BitRoutine LoadStack) (x : Word) :
    Turing.initList code.machine x = code.cfg (some code.entry) none { input := x : LoadData }.stacks := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem BitRoutine.machine_halt (code : BitRoutine LoadStack) (w : Word) :
    Turing.haltList code.machine w = code.cfg none none { output := w : LoadData }.stacks := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem stream_polytime (lead suffix : Word) (tag : Bool → Word)
    (blank fuel win : Word) (base : ℕ) (budget : Polynomial ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (loadStream lead suffix tag blank fuel win base budget)) := by
  obtain ⟨poly, time, hpoly⟩ := computeCount budget
  let code := (((loadPrefix lead suffix tag).seq poly).seq (loadTail blank fuel win base)).seq
    loadReverse
  let S := max (tag false).length (tag true).length
  let width : Polynomial ℕ := Polynomial.C (lead.length + suffix.length + 1) +
    Polynomial.C S * Polynomial.X + Polynomial.C (blank.length + fuel.length) * budget +
    Polynomial.C win.length * (Polynomial.C base + Polynomial.X + 2 * budget)
  let bound : Polynomial ℕ := time + 4 * Polynomial.X + 6 * budget + 2 * width + 10
  have runs (x : Word) : ∃ n ≤ bound.eval x.length,
      code.Runs n none { input := x : LoadData }.stacks none
        { output := loadStream lead suffix tag blank fuel win base budget x : LoadData }.stacks := by
    let pre := lead ++ x.flatMap tag ++ suffix
    let d : LoadData := { length := x.length, buffer := pre.reverse }
    let m := budget.eval x.length
    let w := loadStream lead suffix tag blank fuel win base budget x
    obtain ⟨n, hn, v, hp⟩ := hpoly d none rfl rfl rfl
    have hd : {d with total := budget.eval d.length + d.total}.stacks =
        { buffer := pre.reverse, length := x.length, total := m : LoadData }.stacks := by
      simp [m, d]
    rw [hd] at hp
    have h₁ := loadPrefix_runs lead suffix x tag
    have h₂ := loadTail_runs blank fuel win pre base m x.length v
    change (loadTail blank fuel win base).Runs _ v
      { buffer := pre.reverse, length := x.length, total := m : LoadData }.stacks none
      { buffer := w.reverse : LoadData }.stacks at h₂
    have h₃ := loadReverse_runs w
    have hr : code.Runs (2 * x.length + 3 + n + (6 * m + 2 * x.length + 6) + (2 * w.length + 1))
        none { input := x : LoadData }.stacks none { output := w : LoadData }.stacks :=
      BitRoutine.runs_seq (BitRoutine.runs_seq (BitRoutine.runs_seq h₁ hp) h₂) h₃
    have htag : (x.flatMap tag).length ≤ x.length * S := by
      apply flatMap_length_le
      intro b
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hwidth : w.length ≤ width.eval x.length := by
      have hsum :
          lead.length + x.length * S + suffix.length + m * blank.length + m * fuel.length +
            1 + (base + x.length + 2 * m) * win.length = width.eval x.length := by
        simp [width, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, m]
        ring
      rw [← hsum]
      simp only [w, loadStream, List.length_append, length_blocks, List.length_singleton]
      change lead.length + (x.flatMap tag).length + suffix.length + m * blank.length +
        m * fuel.length + 1 + (base + x.length + 2 * m) * win.length ≤ _
      omega
    refine ⟨_, ?_, hr⟩
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    change n ≤ time.eval x.length at hn
    change 2 * x.length + 3 + n + (6 * m + 2 * x.length + 6) + (2 * w.length + 1) ≤ _
    omega
  refine ⟨⟨⟨code.machine, Equiv.refl Bool, Equiv.refl Bool⟩, bound, ?_⟩⟩
  intro x
  let w := loadStream lead suffix tag blank fuel win base budget x
  have hx : List.map (id : Bool → Bool) x = x := List.map_id x
  have hw : List.map (id : Bool → Bool) w = w := List.map_id w
  have result : Turing.TM2OutputsInTime code.machine x (some w) (bound.eval x.length) := by
    refine ⟨⟨(runs x).choose, ?_⟩, (runs x).choose_spec.1⟩
    change (fun a : Option code.machine.Cfg => a.bind code.machine.step)^[ _ ]
      (some (Turing.initList code.machine x)) = some (Turing.haltList code.machine _)
    rw [BitRoutine.machine_init, BitRoutine.machine_halt]
    exact Path.iterate_eq (runs x).choose_spec.2
  change Turing.TM2OutputsInTime code.machine (List.map (id : Bool → Bool) x)
    (some (List.map (id : Bool → Bool) w)) (bound.eval x.length)
  exact hx.symm ▸ hw.symm ▸ result

private theorem loadPair_polytime (A Q : Type) (N : ℕ) (e : Letter A Q ≃ Fin N)
    (start : Q) (tag : Bool → A) (separator blank : A) (header : List A)
    (budget : Polynomial ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (loadPair e start tag separator blank header budget)) := by
  let b := fun a => block (e a)
  let lead := pairPrefix (b (.ready start) ++ coded e (header.map Letter.cell))
  let tags := fun bit => pairPrefix (b (.cell (tag bit)))
  let suffix := pairPrefix (b (.cell separator))
  let a := pairPrefix (b (.cell blank))
  let f := pairPrefix (b .fuel)
  let win := b .win
  have he : loadPair e start tag separator blank header budget =
      loadStream lead suffix tags a f win (header.length + 2) budget := by
    funext x
    rw [loadPair_stream]
    have hn : header.length + x.length + 2 + 2 * budget.eval x.length =
        header.length + 2 + x.length + 2 * budget.eval x.length := by omega
    simp only [loadStream, blocks, lead, suffix, tags, a, f, win, b, List.append_assoc, hn]
  rw [he]
  exact stream_polytime _ _ _ _ _ _ _ _
-- Clearing and copying counters preserve every register except the destination.
private inductive CopyLabel where
  | clear | decrement | copy | increment | done
  deriving DecidableEq

private instance : Fintype CopyLabel :=
  Fintype.ofList [.clear, .decrement, .copy, .increment, .done] (by intro q; cases q <;> simp)

private def copyOps {A I : Type} (zero src dst : I) :
    CopyLabel → Unit → BankOp A I CopyLabel
  | .clear, _ => .cmp dst zero fun eq => if eq then .copy else .decrement
  | .decrement, _ => .dec dst .clear
  | .copy, _ => .cmp dst src fun eq => if eq then .done else .increment
  | .increment, _ => .inc dst .copy
  | .done, _ => .cmp zero zero fun _ => .done

private def copyEnabled (q : CopyLabel) (_ : Unit) : Prop := q ≠ .done

private theorem copy_clear_loop {A I : Type} [DecidableEq I]
    (zero src dst : I) (rz : zero ≠ dst)
    (r : I → ℕ) (l : List A) (hz : r zero = 0) (hn : 0 < l.length) (n : ℕ)
    (hb : n < l.length) :
    Path (BankStep (copyOps zero src dst) copyEnabled)
      ⟨.clear, Function.update r dst n, l⟩ (2 * n + 1)
      ⟨.copy, Function.update r dst 0, l⟩ := by
  have hzero (m : ℕ) : Function.update r dst m zero = 0 := by
    simp [Function.update_of_ne rz, hz]
  induction n with
  | zero =>
    apply Path.single
    refine ⟨(), by simp [copyEnabled], ?_⟩
    simp [copyOps, BankOp.run, hzero, hn]
  | succ n ih =>
    let t : I → ℕ := Function.update r dst (n + 1)
    have h₁ : BankStep (copyOps zero src dst) copyEnabled
        ⟨.clear, t, l⟩ ⟨.decrement, t, l⟩ := by
      refine ⟨(), by simp [copyEnabled], ?_⟩
      simp [copyOps, BankOp.run, t, hzero, hn]
    have h₂ : BankStep (copyOps zero src dst) copyEnabled
        ⟨.decrement, t, l⟩ ⟨.clear, Function.update r dst n, l⟩ := by
      refine ⟨(), by simp [copyEnabled], ?_⟩
      simp [copyOps, BankOp.run, t, hb, Function.update_idem]
    have h := ((Path.single h₁).snoc h₂).trans (ih (by omega))
    simpa only [t, show 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 by omega] using h

private theorem copy_increment_loop {A I : Type} [DecidableEq I]
    (zero src dst : I) (rs : src ≠ dst)
    (r : I → ℕ) (l : List A) (hb : r src < l.length) (n m : ℕ)
    (hm : m + n = r src) :
    Path (BankStep (copyOps zero src dst) copyEnabled)
      ⟨.copy, Function.update r dst m, l⟩ (2 * n + 1)
      ⟨.done, Function.update r dst (r src), l⟩ := by
  have hsrc (k : ℕ) : Function.update r dst k src = r src :=
    Function.update_of_ne rs _ _
  induction n generalizing m with
  | zero =>
    have he : m = r src := by omega
    subst m
    apply Path.single
    refine ⟨(), by simp [copyEnabled], ?_⟩
    simp [copyOps, BankOp.run, hsrc, hb]
  | succ n ih =>
    let t : I → ℕ := Function.update r dst m
    have hlt : m < l.length := by omega
    have hne : m ≠ r src := by omega
    have hmin : min m (r src) = m := min_eq_left (by omega)
    have h₁ : BankStep (copyOps zero src dst) copyEnabled
        ⟨.copy, t, l⟩ ⟨.increment, t, l⟩ := by
      refine ⟨(), by simp [copyEnabled], ?_⟩
      simp [copyOps, BankOp.run, t, hsrc, hne, hmin, hlt]
    have h₂ : BankStep (copyOps zero src dst) copyEnabled
        ⟨.increment, t, l⟩ ⟨.copy, Function.update r dst (m + 1), l⟩ := by
      refine ⟨(), by simp [copyEnabled], ?_⟩
      simp [copyOps, BankOp.run, t, hlt, Function.update_idem]
    have h := ((Path.single h₁).snoc h₂).trans (ih (m + 1) (by omega))
    simpa only [t, show 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 by omega] using h

private theorem bank_copy {A I : Type} [DecidableEq I]
    (zero src dst : I) (rz : zero ≠ dst) (rs : src ≠ dst)
    (r : I → ℕ) (l : List A) (hz : r zero = 0)
    (hs : r src < l.length) (hd : r dst < l.length) :
    Path (BankStep (copyOps zero src dst) copyEnabled)
      ⟨.clear, r, l⟩ (2 * (r dst + r src + 1))
      ⟨.done, Function.update r dst (r src), l⟩ := by
  have h₁ := copy_clear_loop zero src dst rz r l hz (by omega) (r dst) hd
  have h₂ := copy_increment_loop zero src dst rs r l hs (r src) 0 (by simp)
  have he : (2 * r dst + 1) + (2 * r src + 1) = 2 * (r dst + r src + 1) := by omega
  simpa only [he, Function.update_eq_self] using h₁.trans h₂

private theorem bank_unit_terminal {A I Q : Type} [DecidableEq I]
    {ops : Q → Unit → BankOp A I Q} {enabled : Q → Unit → Prop}
    {u v w : BankConfig A I Q} {m n : ℕ}
    (hv : Path (BankStep ops enabled) u m v) (vw : Path (BankStep ops enabled) u n w)
    (hv' : ¬ enabled v.label ()) (hw' : ¬ enabled w.label ()) : v = w := by
  classical
  let next (c : BankConfig A I Q) : Option (BankConfig A I Q) :=
    if enabled c.label () then (ops c.label ()).run c.regs c.data else none
  have hstep (c d : BankConfig A I Q) (h : BankStep ops enabled c d) :
      next c = some d := by
    obtain ⟨⟨⟩, he, ho⟩ := h
    simp [next, he, ho]
  exact (hv.map id hstep).terminal_unique (by simp [next, hv'])
    (vw.map id hstep) (by simp [next, hw'])

private theorem bank_copy_sound {A I : Type} [DecidableEq I]
    (zero src dst : I) (rz : zero ≠ dst) (rs : src ≠ dst)
    (r : I → ℕ) (l : List A) (hz : r zero = 0)
    (hs : r src < l.length) (hd : r dst < l.length)
    {u : BankConfig A I CopyLabel} {n : ℕ}
    (h : Path (BankStep (copyOps zero src dst) copyEnabled) ⟨.clear, r, l⟩ n u)
    (hu : u.label = .done) :
    u = ⟨.done, Function.update r dst (r src), l⟩ := by
  apply bank_unit_terminal h (bank_copy zero src dst rz rs r l hz hs hd)
  · simp [copyEnabled, hu]
  · simp [copyEnabled]

-- Reading a unary field leaves the tape fixed and the address at the delimiter.
private inductive UnaryLabel where
  | read | advance | count | done
  deriving DecidableEq

private instance : Fintype UnaryLabel :=
  Fintype.ofList [.read, .advance, .count, .done] (by intro q; cases q <;> simp)

private def unaryOps {A I : Type} (marked : A → Bool) (addr size : I) :
    UnaryLabel → Unit → BankOp A I UnaryLabel
  | .read, _ => .data addr fun a => (if marked a then .advance else .done, a)
  | .advance, _ => .inc addr .count
  | .count, _ => .inc size .read
  | .done, _ => .data addr fun a => (.done, a)

private def unaryEnabled (q : UnaryLabel) (_ : Unit) : Prop := q ≠ .done

private theorem bank_increment_register {A I Q : Type} [DecidableEq I]
    (r : I → ℕ) (l : List A) (i : I) (q : Q) (h : r i < l.length) :
    (BankOp.inc (A := A) i q).run r l = some ⟨q, Function.update r i (r i + 1), l⟩ := by
  simp [BankOp.run, h]

private theorem bank_read_register {A I Q : Type} [DecidableEq I]
    (r : I → ℕ) (l : List A) (i : I) (q : A → Q) (a : A) (h : l[r i]? = some a) :
    (BankOp.data i (fun b => (q b, b))).run r l = some ⟨q a, r, l⟩ := by
  have hb := List.getElem?_eq_some_iff.mp h
  obtain ⟨hi, ha⟩ := hb
  simp [BankOp.run, h, ← ha, List.set_getElem_self]

private theorem unary_scan {A I : Type} [DecidableEq I]
    (marked : A → Bool) (addr size : I) (distinct : addr ≠ size)
    (a b : A) (ha : marked a = true) (hb : marked b = false)
    (n : ℕ) (pre post : List A) (r : I → ℕ) (hp : r addr = pre.length)
    (hs : r size + n < (pre ++ List.replicate n a ++ b :: post).length) :
    let l := pre ++ List.replicate n a ++ b :: post
    Path (BankStep (unaryOps marked addr size) unaryEnabled)
      ⟨.read, r, l⟩ (3 * n + 1)
      ⟨.done, Function.update (Function.update r addr (pre.length + n)) size (r size + n), l⟩ := by
  dsimp only
  induction n generalizing pre r with
  | zero =>
    have he : (pre ++ List.replicate 0 a ++ b :: post)[r addr]? = some b := by
      simp [hp, List.getElem?_append_right]
    apply Path.single
    refine ⟨(), by simp [unaryEnabled], ?_⟩
    simpa [unaryOps, hb, ← hp, Function.update_eq_self] using
      bank_read_register r (pre ++ List.replicate 0 a ++ b :: post) addr
        (fun c => if marked c then UnaryLabel.advance else .done) b he
  | succ n ih =>
    let l := pre ++ List.replicate (n + 1) a ++ b :: post
    change r size + (n + 1) < l.length at hs
    let r₁ : I → ℕ := Function.update r addr (r addr + 1)
    let r₂ : I → ℕ := Function.update r₁ size (r₁ size + 1)
    have he : l[r addr]? = some a := by
      simp [l, hp, List.append_assoc, List.replicate_succ, List.getElem?_append_right]
    have h₁ : BankStep (unaryOps marked addr size) unaryEnabled
        ⟨.read, r, l⟩ ⟨.advance, r, l⟩ := by
      refine ⟨(), by simp [unaryEnabled], ?_⟩
      simpa [unaryOps, ha] using
        bank_read_register r l addr (fun c => if marked c then UnaryLabel.advance else .done) a he
    have h₂ : BankStep (unaryOps marked addr size) unaryEnabled
        ⟨.advance, r, l⟩ ⟨.count, r₁, l⟩ := by
      refine ⟨(), by simp [unaryEnabled], ?_⟩
      exact bank_increment_register r l addr UnaryLabel.count (List.getElem?_eq_some_iff.mp he).choose
    have hrs : r₁ size = r size := Function.update_of_ne (Ne.symm distinct) _ _
    have h₃ : BankStep (unaryOps marked addr size) unaryEnabled
        ⟨.count, r₁, l⟩ ⟨.read, r₂, l⟩ := by
      refine ⟨(), by simp [unaryEnabled], ?_⟩
      exact bank_increment_register r₁ l size UnaryLabel.read (by rw [hrs]; omega)
    have hp₂ : r₂ addr = (pre ++ [a]).length := by
      simp [r₂, r₁, hp, Function.update_of_ne distinct]
    have hs₂ : r₂ size = r size + 1 := by simp [r₂, hrs]
    have hl : (pre ++ [a]) ++ List.replicate n a ++ b :: post = l := by
      simp [l, List.replicate_succ, List.append_assoc]
    have h₄ := ih (pre ++ [a]) r₂ hp₂ (by rw [hl, hs₂]; omega)
    rw [hl] at h₄
    have hregs :
        Function.update (Function.update r₂ addr ((pre ++ [a]).length + n)) size (r₂ size + n) =
          Function.update (Function.update r addr (pre.length + (n + 1))) size (r size + (n + 1)) := by
      funext k
      by_cases ksize : k = size
      · subst k
        simp [hs₂]
        omega
      by_cases kaddr : k = addr
      · subst k
        simp [Function.update_of_ne distinct]
        omega
      · simp [r₂, r₁, Function.update_of_ne ksize, Function.update_of_ne kaddr]
    rw [hregs] at h₄
    have ht := (((Path.single h₁).snoc h₂).snoc h₃).trans h₄
    simpa only [l, show 1 + 1 + 1 + (3 * n + 1) = 3 * (n + 1) + 1 by omega] using ht

private theorem unary_scan_sound {A I : Type} [DecidableEq I]
    (marked : A → Bool) (addr size : I) (distinct : addr ≠ size)
    (a b : A) (ha : marked a = true) (hb : marked b = false)
    (n : ℕ) (pre post : List A) (r : I → ℕ) (hp : r addr = pre.length)
    (hs : r size + n < (pre ++ List.replicate n a ++ b :: post).length)
    {t : BankConfig A I UnaryLabel} {k : ℕ}
    (h : Path (BankStep (unaryOps marked addr size) unaryEnabled)
      ⟨.read, r, pre ++ List.replicate n a ++ b :: post⟩ k t)
    (ht : t.label = .done) :
    t = ⟨.done, Function.update (Function.update r addr (pre.length + n)) size (r size + n),
      pre ++ List.replicate n a ++ b :: post⟩ := by
  apply bank_unit_terminal h (unary_scan marked addr size distinct a b ha hb n pre post r hp hs)
  · simp [unaryEnabled, ht]
  · simp [unaryEnabled]

-- The state records the rule suffixes still needed after reading a zipped prefix.
private abbrev Zipped := List (Bool × Bool)

private def diagonalWord (w : Zipped) : Prop :=
  ∀ a ∈ w, a.1 = a.2

private theorem diagonal_cons (a : Bool × Bool) (w : Zipped) :
    diagonalWord (a :: w) ↔ a.1 = a.2 ∧ diagonalWord w := by
  simp [diagonalWord]

private theorem diagonal_map (w : Zipped) :
    diagonalWord w ↔ ∃ u : Word, w = u.map (fun a => (a, a)) := by
  induction w with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ a h => nomatch h⟩
  | cons a w ih =>
    rw [diagonal_cons, ih]
    constructor
    · rintro ⟨h, u, rfl⟩
      exact ⟨a.1 :: u, by cases a; simp_all⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil => simp at hu
      | cons b u =>
        simp only [List.map_cons, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨rfl, u, rfl⟩

private def ruleWords (R : Rules) : Finset Zipped :=
  R.image fun p => p.1.zip p.2

private def ruleTails (R : Rules) : Finset Zipped :=
  insert [] ((ruleWords R).biUnion fun w => w.tails.toFinset)

private theorem mem_ruleTails {R : Rules} {w : Zipped} (h : w ∈ ruleWords R) :
    w ∈ ruleTails R := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨w, h, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr (List.suffix_refl _))⟩

private theorem ruleTails_tail {R : Rules} {a : Bool × Bool} {w : Zipped}
    (h : a :: w ∈ ruleTails R) : w ∈ ruleTails R := by
  simp only [ruleTails, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
    List.mem_toFinset, List.mem_tails] at h
  obtain ⟨v, hv, ht⟩ := h
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨v, hv, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr ?_)⟩
  exact (show w <:+ a :: w from ⟨[a], rfl⟩).trans ht

private def rowSuffix (P : Set Zipped) (w : Zipped) : Prop :=
  ∃ p ∈ P, ∃ t, diagonalWord t ∧ w = p ++ t

private def rowLanguage (R : Rules) (w : Zipped) : Prop :=
  ∃ pre t, diagonalWord pre ∧ w = pre ++ t ∧ rowSuffix (ruleWords R) t

private theorem rowSuffix_nil (P : Set Zipped) :
    rowSuffix P [] ↔ [] ∈ P := by
  constructor
  · rintro ⟨p, hp, t, _, h⟩
    have he := List.append_eq_nil_iff.mp h.symm
    simpa [he.1] using hp
  · exact fun h => ⟨[], h, [], by simp [diagonalWord], rfl⟩

private theorem rowLanguage_nil (R : Rules) : rowLanguage R [] ↔ [] ∈ ruleWords R := by
  constructor
  · rintro ⟨pre, t, _, h, ht⟩
    rw [(List.append_eq_nil_iff.mp h.symm).2] at ht
    exact (rowSuffix_nil _).mp ht
  · exact fun h => ⟨[], [], by simp [diagonalWord], rfl, (rowSuffix_nil _).mpr h⟩

private theorem rowSuffix_cons (P : Set Zipped) (a : Bool × Bool) (w : Zipped) :
    rowSuffix P (a :: w) ↔
      rowSuffix {p | a :: p ∈ P ∨ p = [] ∧ [] ∈ P ∧ a.1 = a.2} w := by
  constructor
  · rintro ⟨p, hp, t, hd, he⟩
    cases p with
    | nil =>
      simp only [List.nil_append] at he
      subst t
      obtain ⟨ha, hw⟩ := (diagonal_cons a w).mp hd
      exact ⟨[], Or.inr ⟨rfl, hp, ha⟩, w, hw, rfl⟩
    | cons b p =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨p, Or.inl hp, t, hd, rfl⟩
  · rintro ⟨p, hp, t, hd, rfl⟩
    rcases hp with he | ⟨rfl, he, ha⟩
    · exact ⟨a :: p, he, t, hd, rfl⟩
    · exact ⟨[], he, a :: t, (diagonal_cons a t).mpr ⟨ha, hd⟩, rfl⟩

private theorem rowLanguage_cons (R : Rules) (a : Bool × Bool) (w : Zipped) :
    rowLanguage R (a :: w) ↔
      rowSuffix (ruleWords R) (a :: w) ∨ a.1 = a.2 ∧ rowLanguage R w := by
  constructor
  · rintro ⟨p, t, hp, he, ht⟩
    cases p with
    | nil => exact Or.inl (he.symm ▸ ht)
    | cons b p =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ha, hp⟩ := (diagonal_cons a p).mp hp
      exact Or.inr ⟨ha, p, t, hp, rfl, ht⟩
  · rintro (h | ⟨ha, p, t, hp, rfl, ht⟩)
    · exact ⟨[], a :: w, by simp [diagonalWord], rfl, h⟩
    · exact ⟨a :: p, t, (diagonal_cons a p).mpr ⟨ha, hp⟩, rfl, ht⟩

private abbrev RowState (R : Rules) := Bool × Set {p // p ∈ ruleTails R}

private def rowPending (R : Rules) (s : RowState R) : Set Zipped :=
  fun p => ∃ h, (⟨p, h⟩ : {p // p ∈ ruleTails R}) ∈ s.2

private def rowActive (R : Rules) (s : RowState R) : Set Zipped :=
  rowPending R s ∪ {p | s.1 = true ∧ p ∈ ruleWords R}

private noncomputable def rowDFA (R : Rules) : DFA (Bool × Bool) (RowState R) where
  start := (true, ∅)
  step s a := (s.1 && (a.1 == a.2),
    {p | a :: p.val ∈ rowActive R s ∨ p.val = [] ∧ [] ∈ rowActive R s ∧ a.1 = a.2})
  accept := {s | [] ∈ rowActive R s}

private theorem rowPending_next (R : Rules) (s : RowState R) (a : Bool × Bool) :
    rowPending R ((rowDFA R).step s a) =
      {p | a :: p ∈ rowActive R s ∨ p = [] ∧ [] ∈ rowActive R s ∧ a.1 = a.2} := by
  ext p
  constructor
  · rintro ⟨h, hp⟩
    exact hp
  · intro hp
    refine ⟨?_, hp⟩
    rcases hp with h | ⟨rfl, _, _⟩
    · apply ruleTails_tail (a := a)
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact mem_ruleTails h
    · simp [ruleTails]

private theorem rowDFA_eval (R : Rules) (s : RowState R) (w : Zipped) :
    (rowDFA R).evalFrom s w ∈ (rowDFA R).accept ↔
      rowSuffix (rowPending R s) w ∨ s.1 = true ∧ rowLanguage R w := by
  induction w generalizing s with
  | nil =>
    simp [rowDFA, rowActive, rowSuffix_nil, rowLanguage_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, rowPending_next, ← rowSuffix_cons, rowLanguage_cons]
    have he :
        rowSuffix (rowActive R s) (a :: w) ↔
          rowSuffix (rowPending R s) (a :: w) ∨ s.1 = true ∧ rowSuffix (ruleWords R) (a :: w) := by
      simp only [rowSuffix, rowActive, Set.mem_union, Set.mem_ofPred_eq]
      aesop
    rw [he]
    have hb : ((rowDFA R).step s a).1 = true ↔ s.1 = true ∧ a.1 = a.2 := by
      simp [rowDFA, Bool.and_eq_true]
    rw [hb]
    tauto

private theorem rowDFA_accepts (R : Rules) (w : Zipped) :
    w ∈ (rowDFA R).accepts ↔ rowLanguage R w := by
  change (rowDFA R).evalFrom (rowDFA R).start w ∈ (rowDFA R).accept ↔ _
  rw [rowDFA_eval]
  have h : rowPending R (true, ∅) = ∅ := by
    ext p
    change (∃ hp : p ∈ ruleTails R, (⟨p, hp⟩ : {q // q ∈ ruleTails R}) ∈
      (∅ : Set {q // q ∈ ruleTails R})) ↔ False
    simp
  change rowSuffix (rowPending R (true, ∅)) w ∨ true = true ∧ rowLanguage R w ↔ _
  simp [h, rowSuffix]

private theorem stepCheck_dfa {R : Rules}
    (hr : ∀ r ∈ R, r.1.length = r.2.length) {u v : Word} (h : u.length = v.length) :
    stepCheck R u v = true ↔ u.zip v ∈ (rowDFA R).accepts := by
  rw [stepCheck_spec, zip_rewrite hr h, rowDFA_accepts]
  constructor
  · rintro ⟨x, y, l, r, hxy, he⟩
    refine ⟨l.map (fun b => (b, b)), x.zip y ++ r.map (fun b => (b, b)),
      (diagonal_map _).mpr ⟨l, rfl⟩, by simpa [List.append_assoc] using he, ?_⟩
    exact ⟨x.zip y, Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩, _, (diagonal_map _).mpr ⟨r, rfl⟩, rfl⟩
  · rintro ⟨pre, t, hd, he, p, hp, tail, ht, rfl⟩
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l, rfl⟩ := (diagonal_map _).mp hd
    obtain ⟨r, rfl⟩ := (diagonal_map _).mp ht
    exact ⟨x, y, l, r, hxy, by simpa [List.append_assoc] using he⟩

-- Consume one zipped row and save its second component in reverse order.
private noncomputable def zipRoutine {K S : Type} [Fintype S]
    (D : DFA (Bool × Bool) S) (prev src buf : K) : BitRoutine K := by
  classical
  let next (q : S) (a : Bool) : BitStmt K S :=
    .pop src (fun _ b => b) (.branch Option.isSome
      (.push buf (fun b => b.getD false) (.goto fun b => D.step q (a, b.getD false)))
      (.load (fun _ => some false) .halt))
  exact
    { L := S
      labels := inferInstance
      entry := D.start
      code := fun q => .pop prev (fun _ a => a) (.branch Option.isSome
        (.branch (fun a => a.getD false) (next q true) (next q false))
        (.load (fun _ => some (decide (q ∈ D.accept))) .halt)) }

private def zipStacks {K : Type} [DecidableEq K] (prev src buf : K)
    (s : K → Word) (u v t : Word) : K → Word :=
  Function.update (Function.update (Function.update s prev u) src v) buf t

private theorem zipRoutine_scan {K S : Type} [DecidableEq K] [Fintype S]
    (D : DFA (Bool × Bool) S) (prev src buf : K)
    (h₁ : prev ≠ src) (h₂ : prev ≠ buf) (h₃ : src ≠ buf)
    (s : K → Word) (u v left right : Word) (he : u.length = v.length) (q : S) (init : Option Bool)
    (hp : s prev = u ++ left) (hs : s src = v ++ right) :
    let p := zipRoutine D prev src buf
    Path (fun a b => p.step a = some b) (p.cfg (some q) init s) u.length
      (p.cfg (some (D.evalFrom q (u.zip v))) (if v = [] then init else v.getLast?)
        (zipStacks prev src buf s left right (v.reverse ++ s buf))) := by
  dsimp only
  induction u generalizing v q init s with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp (by simpa using he.symm)
    subst v
    simp only [List.nil_append] at hp hs
    have ht : zipStacks prev src buf s left right ([].reverse ++ s buf) = s := by
      simp [zipStacks, ← hp, ← hs, Function.update_eq_self]
    rw [ht]
    exact .nil
  | cons a u ih =>
    cases v with
    | nil => simp at he
    | cons b v =>
      let p := zipRoutine D prev src buf
      let t := zipStacks prev src buf s (u ++ left) (v ++ right) (b :: s buf)
      have hstep : p.step (p.cfg (some q) init s) =
          some (p.cfg (some (D.step q (a, b))) (some b) t) := by
        change some (Turing.TM2.stepAux (p.code q) init s) = _
        cases a <;>
          simp [p, zipRoutine, BitRoutine.cfg, Turing.TM2.stepAux, hp, hs, t, zipStacks,
            Function.update_of_ne h₁.symm, Function.update_of_ne h₂.symm, Function.update_of_ne h₃.symm]
      have hv : u.length = v.length := by simpa using he
      have ht₁ : t prev = u ++ left := by
        simp [t, zipStacks, Function.update_of_ne h₁, Function.update_of_ne h₂]
      have ht₂ : t src = v ++ right := by
        simp [t, zipStacks, Function.update_of_ne h₃]
      have ht₃ : t buf = b :: s buf := by simp [t, zipStacks]
      have htail := ih t v hv (D.step q (a, b)) (some b) ht₁ ht₂
      have hs' : zipStacks prev src buf t left right (v.reverse ++ t buf) =
          zipStacks prev src buf s left right ((b :: v).reverse ++ s buf) := by
        funext k
        by_cases kb : k = buf
        · subst k
          simp [zipStacks, ht₃, List.reverse_cons, List.append_assoc]
        by_cases ks : k = src
        · subst k
          simp [zipStacks, Function.update_of_ne h₃]
        by_cases kp : k = prev
        · subst k
          simp [zipStacks, Function.update_of_ne h₁, Function.update_of_ne h₂]
        · simp [t, zipStacks, Function.update_of_ne kb, Function.update_of_ne ks, Function.update_of_ne kp]
      have hv' : (if v = [] then some b else v.getLast?) =
          (if b :: v = [] then init else (b :: v).getLast?) := by
        cases v <;> simp
      rw [hs', hv'] at htail
      have hpath := (Path.single (step := fun a b => p.step a = some b) hstep).trans htail
      simpa only [List.length_cons, List.zip_cons_cons, DFA.evalFrom_cons, Nat.one_add] using hpath

private theorem zipRoutine_complete {K S : Type} [DecidableEq K] [Fintype S]
    (D : DFA (Bool × Bool) S) (prev src buf : K)
    (h₁ : prev ≠ src) (h₂ : prev ≠ buf) (h₃ : src ≠ buf)
    (s : K → Word) (u v right : Word) (he : u.length = v.length) (init : Option Bool)
    (hp : s prev = u) (hs : s src = v ++ right) :
    ∃ bit : Bool,
      (bit = true ↔ u.zip v ∈ D.accepts) ∧
      (zipRoutine D prev src buf).Runs (u.length + 1) init s (some bit)
        (zipStacks prev src buf s [] right (v.reverse ++ s buf)) := by
  classical
  let p := zipRoutine D prev src buf
  let q := D.eval (u.zip v)
  let t := zipStacks prev src buf s [] right (v.reverse ++ s buf)
  let vis := if v = [] then init else v.getLast?
  have hpath := zipRoutine_scan D prev src buf h₁ h₂ h₃ s u v [] right he D.start init
    (by simpa using hp) hs
  have htp : t prev = [] := by
    simp [t, zipStacks, Function.update_of_ne h₁, Function.update_of_ne h₂]
  refine ⟨decide (q ∈ D.accept), by simp [q, DFA.mem_accepts], ?_⟩
  have hstep : p.step (p.cfg (some q) vis t) =
      some (p.cfg none (some (decide (q ∈ D.accept))) t) := by
    change some (Turing.TM2.stepAux (p.code q) vis t) = _
    simp [p, zipRoutine, BitRoutine.cfg, Turing.TM2.stepAux, htp]
  exact hpath.snoc hstep

private theorem zipRoutine_truncated {K S : Type} [DecidableEq K] [Fintype S]
    (D : DFA (Bool × Bool) S) (prev src buf : K)
    (h₁ : prev ≠ src) (h₂ : prev ≠ buf) (h₃ : src ≠ buf)
    (s : K → Word) (u v tail : Word) (a : Bool) (he : u.length = v.length)
    (init : Option Bool) (hp : s prev = u ++ a :: tail) (hs : s src = v) :
    (zipRoutine D prev src buf).Runs (v.length + 1) init s (some false)
      (zipStacks prev src buf s tail [] (v.reverse ++ s buf)) := by
  let p := zipRoutine D prev src buf
  let q := D.eval (u.zip v)
  let t := zipStacks prev src buf s (a :: tail) [] (v.reverse ++ s buf)
  let vis := if v = [] then init else v.getLast?
  have hpath := zipRoutine_scan D prev src buf h₁ h₂ h₃ s u v (a :: tail) [] he D.start init
    hp (by simpa using hs)
  have htp : t prev = a :: tail := by
    simp [t, zipStacks, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hts : t src = [] := by
    simp [t, zipStacks, Function.update_of_ne h₃]
  have hstep : p.step (p.cfg (some q) vis t) =
      some (p.cfg none (some false) (zipStacks prev src buf s tail [] (v.reverse ++ s buf))) := by
    change some (Turing.TM2.stepAux (p.code q) vis t) = _
    have ht' : Function.update t prev tail = zipStacks prev src buf s tail [] (v.reverse ++ s buf) := by
      funext k
      by_cases h : k = prev
      · subst k
        simp [zipStacks, Function.update_of_ne h₁, Function.update_of_ne h₂]
      · by_cases hb : k = buf
        · subst k
          simp [t, zipStacks, Function.update_of_ne h]
        by_cases hs' : k = src
        · subst k
          simp [t, zipStacks, Function.update_of_ne h, Function.update_of_ne h₃]
        · simp [t, zipStacks, Function.update_of_ne h, Function.update_of_ne hb, Function.update_of_ne hs']
    cases a <;>
      simp [p, zipRoutine, BitRoutine.cfg, Turing.TM2.stepAux, htp, hts,
        Function.update_of_ne h₁.symm, Function.update_of_ne h₃, ht', zipStacks]
  have hh := hpath.snoc hstep
  rw [← he]
  exact hh

-- Parse the escaped first component of an encoded pair into a separate stack.
private def decodeRoutine {K : Type} (src dst : K) : BitRoutine K where
  L := Unit
  labels := inferInstance
  entry := ()
  code := fun _ =>
    .pop src (fun _ h => h) (.branch Option.isSome
      (.branch (fun h => h.getD false)
        (.pop src (fun _ a => a) (.branch Option.isSome
          (.push dst (fun a => a.getD false) (.goto fun _ => ()))
          (.load (fun _ => some false) .halt)))
        (.load (fun _ => some true) .halt))
      (.load (fun _ => some false) .halt))

private theorem decodeRoutine_valid {K : Type} [DecidableEq K]
    (src dst : K) (ne : src ≠ dst) (s : K → Word) (u v : Word) (init : Option Bool)
    (hs : s src = encodePair (u, v)) :
    (decodeRoutine src dst).Runs (u.length + 1) init s (some true)
      (Function.update (Function.update s src v) dst (u.reverse ++ s dst)) := by
  let p := decodeRoutine src dst
  induction u generalizing s init with
  | nil =>
    have he : s src = false :: v := hs
    apply Path.single
    change some (Turing.TM2.stepAux (p.code ()) init s) = _
    simp [p, decodeRoutine, BitRoutine.cfg, Turing.TM2.stepAux, he,
      Function.update_of_ne ne.symm, Function.update_eq_self]
  | cons b u ih =>
    let t := Function.update (Function.update s src (encodePair (u, v))) dst (b :: s dst)
    have he : s src = true :: b :: encodePair (u, v) := hs
    have hstep : p.step (p.cfg (some ()) init s) = some (p.cfg (some ()) (some b) t) := by
      change some (Turing.TM2.stepAux (p.code ()) init s) = _
      simp [p, decodeRoutine, BitRoutine.cfg, Turing.TM2.stepAux, he, t,
        Function.update_idem, Function.update_of_ne ne.symm]
    have hsrc : t src = encodePair (u, v) := by simp [t, Function.update_of_ne ne]
    have htail := ih t (some b) hsrc
    have hh : Function.update (Function.update t src v) dst (u.reverse ++ t dst) =
        Function.update (Function.update s src v) dst ((b :: u).reverse ++ s dst) := by
      funext k
      by_cases hd : k = dst
      · subst k
        simp [t, List.reverse_cons, List.append_assoc]
      by_cases hb : k = src
      · subst k
        simp [Function.update_of_ne ne]
      · simp [t, Function.update_of_ne hb, Function.update_of_ne hd]
    rw [hh] at htail
    have hh := (Path.single (step := fun a b => p.step a = some b) hstep).trans htail
    change Path (fun a b => p.step a = some b) (p.cfg (some ()) init s)
      ((b :: u).length + 1) _
    rw [show (b :: u).length + 1 = 1 + (u.length + 1) by simp; omega]
    exact hh

private def WordCap {K : Type} (cap : ℕ) (s : K → Word) : Prop :=
  ∀ k, (s k).length ≤ cap

private theorem WordCap.update {K : Type} [DecidableEq K] {cap : ℕ} {s : K → Word}
    (h : WordCap cap s) (k : K) {w : Word} (hw : w.length ≤ cap) :
    WordCap cap (Function.update s k w) := by
  intro i
  by_cases hi : i = k
  · simpa [hi] using hw
  · simpa [Function.update_of_ne hi] using h i

private theorem WordCap.mono {K : Type} {cap cap' : ℕ} {s : K → Word}
    (h : WordCap cap s) (hn : cap ≤ cap') : WordCap cap' s :=
  fun k => (h k).trans hn

private theorem decodeRoutine_invalid {K : Type} [DecidableEq K]
    (src dst : K) (ne : src ≠ dst) (s : K → Word) (w : Word) (init : Option Bool)
    (hs : s src = w) (bad : parsePair w = none) {cap : ℕ} (hc : WordCap cap s)
    (hd : (s dst).length + w.length ≤ cap) :
    ∃ n ≤ w.length + 1, ∃ t,
      (decodeRoutine src dst).Runs n init s (some false) t ∧ WordCap cap t := by
  let p := decodeRoutine src dst
  induction w using parsePair.induct generalizing s init with
  | case1 =>
    refine ⟨1, by simp, Function.update s src [], Path.single ?_, hc.update src (by simp)⟩
    change some (Turing.TM2.stepAux (p.code ()) init s) = _
    simp [p, decodeRoutine, BitRoutine.cfg, Turing.TM2.stepAux, hs]
  | case2 w => simp [parsePair] at bad
  | case3 =>
    refine ⟨1, by simp, Function.update s src [], Path.single ?_, hc.update src (by simp)⟩
    change some (Turing.TM2.stepAux (p.code ()) init s) = _
    simp [p, decodeRoutine, BitRoutine.cfg, Turing.TM2.stepAux, hs, Function.update_idem]
  | case4 b w ih =>
    have hb : parsePair w = none := by
      cases he : parsePair w with
      | none => rfl
      | some ab => rcases ab with ⟨u, v⟩; simp [parsePair, he] at bad
    let t := Function.update (Function.update s src w) dst (b :: s dst)
    have hstep : p.step (p.cfg (some ()) init s) = some (p.cfg (some ()) (some b) t) := by
      change some (Turing.TM2.stepAux (p.code ()) init s) = _
      simp [p, decodeRoutine, BitRoutine.cfg, Turing.TM2.stepAux, hs, t,
        Function.update_idem, Function.update_of_ne ne.symm]
    have hsrc : t src = w := by simp [t, Function.update_of_ne ne]
    have htd : (t dst).length + w.length ≤ cap := by
      simp only [t, Function.update_self, List.length_cons] at *
      omega
    have htc : WordCap cap t := (hc.update src (by
      simp only [List.length_cons] at hd
      omega)).update dst (by
      simp only [List.length_cons] at *
      omega)
    obtain ⟨n, hn, z, htail, hz⟩ := ih t (some b) hsrc hb htc htd
    refine ⟨1 + n, by simp at *; omega, z, ?_, hz⟩
    exact (Path.single (step := fun a b => p.step a = some b) hstep).trans htail

private def BankConfig.map {A I Q P : Type} (f : Q → P) (c : BankConfig A I Q) :
    BankConfig A I P :=
  ⟨f c.label, c.regs, c.data⟩

private def BankOp.map {A I Q P : Type} (f : Q → P) :
    BankOp A I Q → BankOp A I P
  | .data i g => .data i fun a => (f (g a).1, (g a).2)
  | .inc i q => .inc i (f q)
  | .dec i q => .dec i (f q)
  | .cmp i j g => .cmp i j (f ∘ g)

private theorem BankOp.run_map {A I Q P : Type} [DecidableEq I]
    (f : Q → P) (op : BankOp A I Q) (r : I → ℕ) (l : List A) :
    (op.map f).run r l = (op.run r l).map (BankConfig.map f) := by
  cases op with
  | data i g =>
    cases h : l[r i]? <;> simp [BankOp.map, BankOp.run, h, BankConfig.map]
  | inc i q =>
    by_cases h : r i < l.length <;> simp [BankOp.map, BankOp.run, h, BankConfig.map]
  | dec i q =>
    by_cases h : 0 < r i ∧ r i < l.length <;> simp [BankOp.map, BankOp.run, h, BankConfig.map]
  | cmp i j g =>
    by_cases h : min (r i) (r j) < l.length <;> simp [BankOp.map, BankOp.run, h, BankConfig.map]

private theorem bank_path_map {A I Q P M N : Type} [DecidableEq I]
    {ops : Q → M → BankOp A I Q} {enabled : Q → M → Prop}
    {ops' : P → N → BankOp A I P} {enabled' : P → N → Prop}
    (f : Q → P) (g : M → N)
    (commands : ∀ q m, enabled q m → ops' (f q) (g m) = (ops q m).map f)
    (valid : ∀ q m, enabled q m → enabled' (f q) (g m))
    {u v : BankConfig A I Q} {n : ℕ}
    (path : Path (BankStep ops enabled) u n v) :
    Path (BankStep ops' enabled') (u.map f) n (v.map f) := by
  apply path.map (BankConfig.map f)
  intro c d h
  obtain ⟨m, hm, he⟩ := h
  refine ⟨g m, valid _ _ hm, ?_⟩
  change (ops' (f c.label) (g m)).run c.regs c.data = some (d.map f)
  simp only [commands _ _ hm, BankOp.run_map, he, Option.map_some]

private def unmarkedCell {A I : Type} (a : A) : Option (BankCell A I) :=
  some (a, fun _ => false)

private theorem bankTape_zero {A I : Type} (l : List A) :
    bankTape (fun _ : I => 0) l = none :: l.map unmarkedCell := by
  have h (n : ℕ) : (bankCells (fun _ : I => 0) n l).map some = l.map unmarkedCell := by
    induction l generalizing n with
    | nil => rfl
    | cons a l ih => simp [bankCells, bankCell, unmarkedCell, ih]
  exact congrArg (none :: ·) (h 0)

private theorem loadConfig_bankTape {A I Q : Type} (start : Q) (tag : Bool → A)
    (separator : A) (header : List A) (budget : Polynomial ℕ) (x : Word) :
    loadConfig start (unmarkedCell ∘ tag) (unmarkedCell separator) none
      (none :: header.map (unmarkedCell (I := I))) budget x =
      ⟨[], start, bankTape (fun _ : I => 0) (header ++ x.map tag ++ [separator]) ++
        List.replicate (budget.eval x.length) none⟩ := by
  simp [loadConfig, bankTape_zero, List.map_map, List.append_assoc]

private def BitRoutine.select {K : Type} (test : Option Bool → Bool)
    (yes no : BitRoutine K) : BitRoutine K :=
  letI := yes.labels
  letI := no.labels
  { L := Unit ⊕ (yes.L ⊕ no.L)
    labels := inferInstance
    entry := .inl ()
    code := fun
      | .inl _ => .goto fun v => .inr (if test v then .inl yes.entry else .inr no.entry)
      | .inr (.inl l) => redirectStmt (Sum.inr ∘ Sum.inl) none (yes.code l)
      | .inr (.inr l) => redirectStmt (Sum.inr ∘ Sum.inr) none (no.code l) }

private theorem BitRoutine.runs_select_true {K : Type} [DecidableEq K]
    {test : Option Bool → Bool} {yes no : BitRoutine K} {v w : Option Bool}
    {s t : K → Word} {n : ℕ} (h : test v = true) (hr : yes.Runs n v s w t) :
    (BitRoutine.select test yes no).Runs (1 + n) v s w t := by
  let p := BitRoutine.select test yes no
  have hs : p.step (p.cfg (some p.entry) v s) =
      some (p.cfg (some (.inr (.inl yes.entry))) v s) := by
    simp [p, BitRoutine.select, BitRoutine.cfg, Turing.TM2.step, Turing.TM2.stepAux, h]
  exact (Path.single (step := fun a b => p.step a = some b) hs).trans
    (redirect_path (q := p) (Sum.inr ∘ Sum.inl) none (fun _ => rfl) hr)

private theorem BitRoutine.runs_select_false {K : Type} [DecidableEq K]
    {test : Option Bool → Bool} {yes no : BitRoutine K} {v w : Option Bool}
    {s t : K → Word} {n : ℕ} (h : test v = false) (hr : no.Runs n v s w t) :
    (BitRoutine.select test yes no).Runs (1 + n) v s w t := by
  let p := BitRoutine.select test yes no
  have hs : p.step (p.cfg (some p.entry) v s) =
      some (p.cfg (some (.inr (.inr no.entry))) v s) := by
    simp [p, BitRoutine.select, BitRoutine.cfg, Turing.TM2.step, Turing.TM2.stepAux, h]
  exact (Path.single (step := fun a b => p.step a = some b) hs).trans
    (redirect_path (q := p) (Sum.inr ∘ Sum.inr) none (fun _ => rfl) hr)

private def BitRoutine.repeatUnlessSome {K : Type} (body : BitRoutine K) : BitRoutine K :=
  letI := body.labels
  { L := Unit ⊕ body.L
    labels := inferInstance
    entry := .inr body.entry
    code := fun
      | .inl _ => .branch Option.isSome .halt (.goto fun _ => .inr body.entry)
      | .inr l => redirectStmt Sum.inr (some (.inl ())) (body.code l) }

private theorem BitRoutine.runs_repeat_stop {K : Type} [DecidableEq K]
    {body : BitRoutine K} {v : Option Bool} {b : Bool} {s t : K → Word} {n : ℕ}
    (h : body.Runs n v s (some b) t) :
    body.repeatUnlessSome.Runs (n + 1) v s (some b) t := by
  let p := body.repeatUnlessSome
  exact (redirect_path (q := p) Sum.inr (some (.inl ())) (fun _ => rfl) h).snoc rfl

private theorem BitRoutine.runs_repeat_next {K : Type} [DecidableEq K]
    {body : BitRoutine K} {v w : Option Bool} {s t u : K → Word} {n m : ℕ}
    (h : body.Runs n v s none t) (h' : body.repeatUnlessSome.Runs m none t w u) :
    body.repeatUnlessSome.Runs (n + 1 + m) v s w u := by
  let p := body.repeatUnlessSome
  have hp : Path (fun a b => p.step a = some b) (p.cfg (some p.entry) v s) (n + 1)
      (p.cfg (some p.entry) none t) :=
    (redirect_path (q := p) Sum.inr (some (.inl ())) (fun _ => rfl) h).snoc rfl
  exact hp.trans h'

private def BitRoutine.testHead {K : Type} (k : K) : BitRoutine K :=
  .atom (.peek k (fun _ b => b))

private theorem BitRoutine.runs_testHead {K : Type} [DecidableEq K]
    (k : K) (v : Option Bool) (s : K → Word) :
    (BitRoutine.testHead k).Runs 1 v s (s k).head? s :=
  Path.single rfl

private def BitRoutine.setFlag {K : Type} (b : Bool) : BitRoutine K :=
  .atom (.load fun _ => some b)

private theorem BitRoutine.runs_setFlag {K : Type} [DecidableEq K]
    (b : Bool) (v : Option Bool) (s : K → Word) :
    (BitRoutine.setFlag b).Runs 1 v s (some b) s :=
  Path.single rfl

private def BitRoutine.erase {K : Type} (k : K) : BitRoutine K where
  L := Unit
  labels := inferInstance
  entry := ()
  code := fun _ => .pop k (fun _ a => a) (.branch Option.isSome (.goto fun _ => ()) .halt)

private theorem BitRoutine.runs_erase {K : Type} [DecidableEq K]
    (k : K) (v : Option Bool) (s : K → Word) :
    (BitRoutine.erase k).Runs ((s k).length + 1) v s none (Function.update s k []) := by
  generalize hs : s k = w
  induction w generalizing v s with
  | nil =>
    apply Path.single
    change some (Turing.TM2.stepAux ((BitRoutine.erase k).code ()) v s) = _
    simp [BitRoutine.erase, Turing.TM2.stepAux, BitRoutine.cfg, hs]
  | cons b w ih =>
    let p := BitRoutine.erase k
    let t := Function.update s k w
    have ht : t k = w := by simp [t]
    have hstep : p.step (p.cfg (some ()) v s) = some (p.cfg (some ()) (some b) t) := by
      simp [p, BitRoutine.erase, BitRoutine.cfg, Turing.TM2.step, Turing.TM2.stepAux, hs, t]
    have htail := ih (some b) t ht
    rw [show (b :: w).length + 1 = 1 + (w.length + 1) by simp; omega]
    simpa [t, Function.update_idem, BitRoutine.Runs, p, BitRoutine.erase] using
      (Path.single (step := fun a b => p.step a = some b) hstep).trans htail

private def BitRoutine.eraseAll {K : Type} : List K → BitRoutine K
  | [] => .atom (.load fun _ => none)
  | k :: l => (BitRoutine.erase k).seq (BitRoutine.eraseAll l)

private theorem BitRoutine.runs_eraseAll {K : Type} [DecidableEq K] (l : List K)
    {cap : ℕ} {s : K → Word} (hs : WordCap cap s) (v : Option Bool) :
    ∃ n ≤ l.length * (cap + 1) + 1, ∃ t,
      (BitRoutine.eraseAll l).Runs n v s none t ∧
        (∀ k ∈ l, t k = []) ∧ (∀ k ∉ l, t k = s k) := by
  induction l generalizing s v with
  | nil => exact ⟨1, by simp, s, Path.single rfl, by simp, by simp⟩
  | cons k l ih =>
    let s' := Function.update s k []
    obtain ⟨m, hm, t, ht, hy, hn⟩ := ih (s := s') (hs.update k (by simp)) none
    refine ⟨(s k).length + 1 + m, ?_, t,
      BitRoutine.runs_seq (BitRoutine.runs_erase k v s) ht, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      have hk := hs k
      omega
    · intro i hi
      by_cases hi' : i ∈ l
      · exact hy i hi'
      · have he : i = k := by simpa [hi'] using hi
        simpa [he, s'] using hn i hi'
    · intro i hi
      have hh : i ≠ k ∧ i ∉ l := by simpa using hi
      simpa [s', Function.update_of_ne hh.1] using hn i hh.2

private def reverseStack (src dst : LoadStack) : BitRoutine LoadStack :=
  BitRoutine.transfer src dst .count (fun b => [b]) (fun _ => [])

private theorem reverseStack_runs {src dst : LoadStack}
    (h₁ : src ≠ dst) (h₂ : src ≠ .count) (h₃ : dst ≠ .count)
    (v : Option Bool) (s : LoadStack → Word) :
    (reverseStack src dst).Runs (2 * (s src).length + 1) v s none
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  have h := BitRoutine.runs_transfer h₁ h₂ h₃ (fun b => [b]) (fun _ => []) v s
  have e (w : Word) : w.flatMap (fun _ => ([] : Word)) = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => simpa [List.flatMap_cons] using ih
  have e' (w : Word) : w.flatMap (fun b => [b]) = w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [List.flatMap_cons, ih]
  let t := Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)
  have ht : t .count = s .count := by
    simp [t, Function.update_of_ne h₂.symm, Function.update_of_ne h₃.symm]
  have he : transferResult src dst .count (fun b => [b]) (fun _ => []) s = t := by
    simp only [transferResult, e, e', List.nil_append]
    change Function.update t .count (s .count) = t
    rw [← ht, Function.update_eq_self]
  rw [he] at h
  exact h

private def compareRoutine : BitRoutine LoadStack :=
  let finish (a : Option Bool) : BitStmt LoadStack Unit :=
    .pop .scratch (fun _ b => b)
      (.branch (fun b => decide (a = b))
        (if a.isSome then .goto (fun _ => ()) else .load (fun _ => some true) .halt)
        (.load (fun _ => some false) .halt))
  { L := Unit
    labels := inferInstance
    entry := ()
    code := fun _ => .pop .buffer (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun a => a.getD false) (finish (some true)) (finish (some false)))
        (finish none)) }

private def compareCtrl (a b : Option Bool) : Option Unit × Option Bool :=
  if a = b then if a.isSome then (some (), b) else (none, some true) else (none, some false)

private theorem compare_step (s : LoadStack → Word) (u w : Word)
    (hu : s .buffer = u) (hw : s .scratch = w) (v : Option Bool) :
    compareRoutine.step (compareRoutine.cfg (some ()) v s) =
      some (compareRoutine.cfg (compareCtrl u.head? w.head?).1 (compareCtrl u.head? w.head?).2
        (Function.update (Function.update s .buffer u.tail) .scratch w.tail)) := by
  have hne : LoadStack.scratch ≠ LoadStack.buffer := by decide
  change some (Turing.TM2.stepAux (compareRoutine.code ()) v s) = _
  cases u with
  | nil =>
    cases w with
    | nil => simp [compareRoutine, compareCtrl, Turing.TM2.stepAux, BitRoutine.cfg, hu, hw, hne]
    | cons b w =>
      cases b <;> simp [compareRoutine, compareCtrl, Turing.TM2.stepAux, BitRoutine.cfg, hu, hw, hne]
  | cons a u =>
    cases w with
    | nil =>
      cases a <;> simp [compareRoutine, compareCtrl, Turing.TM2.stepAux, BitRoutine.cfg, hu, hw, hne]
    | cons b w =>
      cases a <;> cases b <;>
        simp [compareRoutine, compareCtrl, Turing.TM2.stepAux, BitRoutine.cfg, hu, hw, hne]

private theorem compare_runs {cap : ℕ} {s : LoadStack → Word} (hs : WordCap cap s)
    (u w : Word) (hu : s .buffer = u) (hw : s .scratch = w) (v : Option Bool) :
    ∃ n ≤ u.length + 1, ∃ t, compareRoutine.Runs n v s (some (decide (u = w))) t ∧
      WordCap cap t := by
  have hne : LoadStack.buffer ≠ LoadStack.scratch := by decide
  have htail (w : Word) : w.tail.length ≤ w.length := by simp [List.length_tail]
  induction u generalizing s w v with
  | nil =>
    let t := Function.update (Function.update s .buffer []) .scratch w.tail
    have ht : WordCap cap t := (hs.update .buffer (by simp)).update .scratch
      ((htail w).trans (hw ▸ hs .scratch))
    refine ⟨1, by simp, t, Path.single ?_, ht⟩
    have h := compare_step s [] w hu hw v
    cases w <;> simpa [compareCtrl, t] using! h
  | cons a u ih =>
    let t := Function.update (Function.update s .buffer u) .scratch w.tail
    have ht : WordCap cap t := (hs.update .buffer (by
      have h := hu ▸ hs .buffer
      simp at h
      omega)).update .scratch ((htail w).trans (hw ▸ hs .scratch))
    have h := compare_step s (a :: u) w hu hw v
    cases w with
    | nil =>
      exact ⟨1, by simp, t, Path.single (by simpa [compareCtrl, t] using! h), ht⟩
    | cons b w =>
      by_cases hab : a = b
      · subst b
        have he : compareRoutine.step (compareRoutine.cfg (some ()) v s) =
            some (compareRoutine.cfg (some ()) (some a) t) := by simpa [compareCtrl, t] using! h
        have htu : t .buffer = u := by simp [t, Function.update_of_ne hne]
        have htw : t .scratch = w := by simp [t]
        obtain ⟨n, hn, z, hz, hzcap⟩ := ih ht w htu htw (some a)
        refine ⟨1 + n, by simp; omega, z, ?_, hzcap⟩
        simpa [BitRoutine.Runs, compareRoutine] using! (Path.single (step := fun a b => compareRoutine.step a = some b) he).trans hz
      · refine ⟨1, by simp, t, Path.single ?_, ht⟩
        have hn : a :: u ≠ b :: w := fun hh => hab (List.cons.inj hh).1
        simpa [compareCtrl, t, hab, hn] using! h

private def verifyReject : BitRoutine LoadStack := BitRoutine.setFlag false

private noncomputable def verifyRow (R : Rules) : BitRoutine LoadStack :=
  (zipRoutine (rowDFA R) .buffer .input .total).seq
    (BitRoutine.select (fun b => b.getD false) (reverseStack .total .buffer) verifyReject)

private noncomputable def verifyTrailBody (R : Rules) : BitRoutine LoadStack :=
  (BitRoutine.testHead .input).seq
    (BitRoutine.select Option.isSome
      ((BitRoutine.testHead .buffer).seq
        (BitRoutine.select Option.isSome (verifyRow R) verifyReject))
      compareRoutine)

private noncomputable def verifyTrail (R : Rules) : BitRoutine LoadStack :=
  (verifyTrailBody R).repeatUnlessSome

private theorem verifyBody_empty {R : Rules} {cap : ℕ} {s : LoadStack → Word} (hs : WordCap cap s)
    {u w : Word} (hu : s .buffer = u) (hw : s .scratch = w) (hi : s .input = []) (v : Option Bool) :
    ∃ n ≤ u.length + 3, ∃ t,
      (verifyTrailBody R).Runs n v s (some (decide (u = w))) t ∧ WordCap cap t := by
  obtain ⟨n, hn, t, h, ht⟩ := compare_runs hs u w hu hw (s .input).head?
  have he : (s .input).head?.isSome = false := by simp [hi]
  have hb := BitRoutine.runs_select_false (yes := (BitRoutine.testHead .buffer).seq
    (BitRoutine.select Option.isSome (verifyRow R) verifyReject)) he h
  exact ⟨1 + (1 + n), by omega, t,
    BitRoutine.runs_seq (BitRoutine.runs_testHead .input v s) hb, ht⟩

private theorem verifyBody_zero {R : Rules} {s : LoadStack → Word} {b : Bool} {l : Word}
    (hu : s .buffer = []) (hi : s .input = b :: l) (v : Option Bool) :
    (verifyTrailBody R).Runs 5 v s (some false) s := by
  have he : (s .buffer).head?.isSome = false := by simp [hu]
  have hi' : (s .input).head?.isSome = true := by simp [hi]
  have hb := BitRoutine.runs_select_false (yes := verifyRow R) he
    (BitRoutine.runs_setFlag false (s .buffer).head? s)
  have ht := BitRoutine.runs_seq (BitRoutine.runs_testHead .buffer (s .input).head? s) hb
  exact BitRoutine.runs_seq (BitRoutine.runs_testHead .input v s)
    (BitRoutine.runs_select_true (no := compareRoutine) hi' ht)

private theorem verifyBody_nonempty {R : Rules} {s t : LoadStack → Word} {b a : Bool} {l u : Word}
    {n : ℕ} {flag : Option Bool} (hu : s .buffer = a :: u) (hi : s .input = b :: l)
    (h : (verifyRow R).Runs n (s .buffer).head? s flag t) (v : Option Bool) :
    (verifyTrailBody R).Runs (1 + (1 + (1 + (1 + n)))) v s flag t := by
  have he : (s .buffer).head?.isSome = true := by simp [hu]
  have hi' : (s .input).head?.isSome = true := by simp [hi]
  have hb := BitRoutine.runs_select_true (no := verifyReject) he h
  have ht := BitRoutine.runs_seq (BitRoutine.runs_testHead .buffer (s .input).head? s) hb
  exact BitRoutine.runs_seq (BitRoutine.runs_testHead .input v s)
    (BitRoutine.runs_select_true (no := compareRoutine) hi' ht)

private structure TrailState (cap : ℕ) (u w cert : Word) (s : LoadStack → Word) : Prop where
  bounded : WordCap cap s
  row : s .buffer = u
  goal : s .scratch = w
  remaining : s .input = cert
  scratch : s .total = []

private theorem verifyRow_truncated {R : Rules} {cap : ℕ} {u w cert : Word} {s : LoadStack → Word}
    (hs : TrailState cap u w cert s) (hshort : cert.length < u.length) (v : Option Bool) :
    ∃ t, (verifyRow R).Runs (cert.length + 3) v s (some false) t ∧ WordCap cap t := by
  have hdrop : u.drop cert.length ≠ [] := by
    intro hh
    have hz := congrArg List.length hh
    simp only [List.length_drop, List.length_nil] at hz
    omega
  obtain ⟨a, rest, hrest⟩ := List.exists_cons_of_ne_nil hdrop
  have hp : s .buffer = u.take cert.length ++ a :: rest := by
    rw [hs.row, ← hrest, List.take_append_drop]
  have he : (u.take cert.length).length = cert.length := by
    simp [Nat.min_eq_left (Nat.le_of_lt hshort)]
  have h := zipRoutine_truncated (rowDFA R) .buffer .input .total
    (by decide) (by decide) (by decide) s (u.take cert.length) cert rest a he v hp hs.remaining
  let t := zipStacks .buffer .input .total s rest [] (cert.reverse ++ s .total)
  have ht : WordCap cap t := by
    apply WordCap.update
    · apply WordCap.update
      · apply hs.bounded.update
        have h := hs.bounded .buffer
        rw [hp, List.length_append, List.length_cons] at h
        omega
      · simp
    · simpa [hs.scratch, ← hs.remaining] using hs.bounded .input
  have h' := BitRoutine.runs_select_false (test := fun b => b.getD false)
    (yes := reverseStack .total .buffer) rfl (BitRoutine.runs_setFlag false (some false) t)
  refine ⟨t, ?_, ht⟩
  simpa [verifyRow, verifyReject, t, Nat.add_assoc] using BitRoutine.runs_seq h h'

private theorem verifyRow_full {R : Rules}
    (hr : ∀ r ∈ R, r.1.length = r.2.length) {cap : ℕ} {u w row rest : Word}
    {s : LoadStack → Word} (hs : TrailState cap u w (row ++ rest) s)
    (he : u.length = row.length) (v : Option Bool) :
    ∃ n ≤ 3 * u.length + 4, ∃ t,
      (verifyRow R).Runs n v s (if stepCheck R u row then none else some false) t ∧
      WordCap cap t ∧ (stepCheck R u row = true → TrailState cap row w rest t) := by
  obtain ⟨bit, hb, hzip⟩ := zipRoutine_complete (rowDFA R) .buffer .input .total
    (by decide) (by decide) (by decide) s u row rest he v hs.row hs.remaining
  let t := zipStacks .buffer .input .total s [] rest (row.reverse ++ s .total)
  have ht : WordCap cap t := by
    apply WordCap.update
    · apply WordCap.update (hs.bounded.update .buffer (by simp))
      have hh := hs.bounded .input
      rw [hs.remaining, List.length_append] at hh
      omega
    · simpa [hs.scratch, ← he, ← hs.row] using hs.bounded .buffer
  have hbit : bit = true ↔ stepCheck R u row = true := hb.trans (stepCheck_dfa hr he).symm
  cases hcheck : stepCheck R u row with
  | false =>
    have hb' : bit = false := by cases bit <;> simp_all
    subst bit
    have h' := BitRoutine.runs_select_false (test := fun b => b.getD false)
      (yes := reverseStack .total .buffer) rfl (BitRoutine.runs_setFlag false (some false) t)
    exact ⟨u.length + 1 + (1 + 1), by omega, t,
      BitRoutine.runs_seq hzip h', ht, by simp⟩
  | true =>
    have hb' : bit = true := hbit.mpr hcheck
    subst bit
    have hbuf : t .buffer = [] := by
      simp [t, zipStacks, Function.update_of_ne (show LoadStack.buffer ≠ .input by decide),
        Function.update_of_ne (show LoadStack.buffer ≠ .total by decide)]
    have htotal : t .total = row.reverse := by simp [t, zipStacks, hs.scratch]
    let z := Function.update (Function.update t .total []) .buffer row
    have hz : WordCap cap z := by
      apply (ht.update .total (by simp)).update
      rw [← he, ← hs.row]
      exact hs.bounded .buffer
    have hrev := reverseStack_runs (src := .total) (dst := .buffer)
      (by decide) (by decide) (by decide) (some true) t
    rw [htotal, hbuf, List.append_nil, List.reverse_reverse, List.length_reverse] at hrev
    have h' := BitRoutine.runs_select_true (test := fun b => b.getD false)
      (no := verifyReject) rfl hrev
    refine ⟨u.length + 1 + (1 + (2 * row.length + 1)), by omega, z,
      BitRoutine.runs_seq hzip h', hz, fun _ => ⟨hz, by simp [z], ?_, ?_, ?_⟩⟩
    · have hne₁ : LoadStack.scratch ≠ .buffer := by decide
      have hne₂ : LoadStack.scratch ≠ .total := by decide
      have hne₃ : LoadStack.scratch ≠ .input := by decide
      simpa [z, t, zipStacks, Function.update_of_ne hne₁, Function.update_of_ne hne₂,
        Function.update_of_ne hne₃] using hs.goal
    · have hne₁ : LoadStack.input ≠ .buffer := by decide
      have hne₂ : LoadStack.input ≠ .total := by decide
      simp [z, t, zipStacks, Function.update_of_ne hne₁, Function.update_of_ne hne₂]
    · have hne : LoadStack.total ≠ .buffer := by decide
      simp [z, Function.update_of_ne hne]

private theorem verifyTrail_empty {R : Rules} {cap : ℕ} {u w : Word} {s : LoadStack → Word}
    (hs : TrailState cap u w [] s) (v : Option Bool) (fuel : ℕ) :
    ∃ n ≤ u.length + 4, ∃ t,
      (verifyTrail R).Runs n v s (some (trailCheck R w fuel u [])) t ∧ WordCap cap t := by
  obtain ⟨n, hn, t, ht, hc⟩ := verifyBody_empty (R := R) hs.bounded hs.row hs.goal hs.remaining v
  have he : trailCheck R w fuel u [] = decide (u = w) := by cases fuel <;> rfl
  rw [he]
  exact ⟨n + 1, by omega, t, BitRoutine.runs_repeat_stop ht, hc⟩

private theorem verifyTrail_runs {R : Rules} (hr : ∀ r ∈ R, r.1.length = r.2.length)
    {cap : ℕ} (fuel : ℕ) {u w cert : Word} {s : LoadStack → Word}
    (hs : TrailState cap u w cert s) (hf : cert.length ≤ fuel) (v : Option Bool) :
    ∃ n ≤ 12 * cert.length + u.length + 10, ∃ t,
      (verifyTrail R).Runs n v s (some (trailCheck R w fuel u cert)) t ∧ WordCap cap t := by
  induction fuel generalizing u cert s v with
  | zero =>
    have he : cert = [] := List.length_eq_zero_iff.mp (by omega)
    subst cert
    obtain ⟨n, hn, t, hh, ht⟩ := verifyTrail_empty (R := R) hs v 0
    exact ⟨n, by simp; omega, t, hh, ht⟩
  | succ fuel ih =>
    cases cert with
    | nil =>
      obtain ⟨n, hn, t, hh, ht⟩ := verifyTrail_empty (R := R) hs v (fuel + 1)
      exact ⟨n, by simp; omega, t, hh, ht⟩
    | cons b cert =>
      cases u with
      | nil =>
        have hh := BitRoutine.runs_repeat_stop (verifyBody_zero (R := R) hs.row hs.remaining v)
        exact ⟨6, by simp, s, by simpa [trailCheck, verifyTrail] using hh, hs.bounded⟩
      | cons a u =>
        by_cases hshort : (b :: cert).length < (a :: u).length
        · obtain ⟨t, ht, hc⟩ := verifyRow_truncated (R := R) hs hshort (s .buffer).head?
          have hrun := BitRoutine.runs_repeat_stop (verifyBody_nonempty hs.row hs.remaining ht v)
          have hno : ¬ (a :: u).length ≤ (b :: cert).length := by omega
          have hbad : trailCheck R w (fuel + 1) (a :: u) (b :: cert) = false := by
            simp only [trailCheck, hno, and_false, decide_false, Bool.false_and]
          rw [hbad]
          exact ⟨_, by simp only [List.length_cons]; omega, t, hrun, hc⟩
        · let row := (b :: cert).take (a :: u).length
          let rest := (b :: cert).drop (a :: u).length
          have he : (a :: u).length = row.length := by
            simp only [row, List.length_take, Nat.min_eq_left (Nat.le_of_not_gt hshort)]
          have hsplit : row ++ rest = b :: cert := List.take_append_drop ..
          have hlength : row.length + rest.length = (b :: cert).length := by
            rw [← List.length_append, hsplit]
          have hp : TrailState cap (a :: u) w (row ++ rest) s := hsplit ▸ hs
          obtain ⟨n, hn, t, hrow, hc, hnext⟩ := verifyRow_full hr hp he (s .buffer).head?
          have hstep : trailCheck R w (fuel + 1) (a :: u) (b :: cert) =
              (stepCheck R (a :: u) row && trailCheck R w fuel row rest) := by
            have hpos : 0 < (a :: u).length := by simp
            have hle : (a :: u).length ≤ (b :: cert).length := by omega
            simp only [trailCheck, hpos, hle, and_self, decide_true, Bool.true_and, row, rest]
          rw [hstep]
          cases hb : stepCheck R (a :: u) row with
          | false =>
            simp only [hb, Bool.false_eq_true, if_false] at hrow
            have hrun := BitRoutine.runs_repeat_stop
              (verifyBody_nonempty hs.row hs.remaining hrow v)
            exact ⟨_, by omega, t, hrun, hc⟩
          | true =>
            simp only [hb, if_true] at hrow
            have hft : rest.length ≤ fuel := by simp only [List.length_cons] at *; omega
            obtain ⟨m, hm, z, hz, hzcap⟩ := ih (hnext hb) hft none
            have hrun := BitRoutine.runs_repeat_next
              (verifyBody_nonempty hs.row hs.remaining hrow v) hz
            exact ⟨_, by simp only [List.length_cons] at *; omega, z, hrun, hzcap⟩

private def verifyStacks : List LoadStack :=
  [.input, .output, .buffer, .length, .count, .scratch, .work, .total]

private def verifyWrite (b : Bool) : BitRoutine LoadStack :=
  (BitRoutine.eraseAll verifyStacks).seq (BitRoutine.push .output [b])

private def verifyFinish : BitRoutine LoadStack :=
  BitRoutine.select (fun b => b.getD false) (verifyWrite true) (verifyWrite false)

private theorem verifyWrite_runs (b : Bool) {cap : ℕ} {s : LoadStack → Word}
    (hs : WordCap cap s) (v : Option Bool) :
    ∃ n ≤ 8 * (cap + 1) + 2, (verifyWrite b).Runs n v s none
      {output := [b] : LoadData}.stacks := by
  obtain ⟨n, hn, t, ht, hempty, _⟩ := BitRoutine.runs_eraseAll verifyStacks hs v
  have emp (k : LoadStack) : t k = [] := hempty k (by cases k <;> simp [verifyStacks])
  have hout : Function.update t .output ([b] ++ t .output) =
      {output := [b] : LoadData}.stacks := by
    funext k
    cases k <;> simp [LoadData.stacks, emp]
  refine ⟨n + 1, ?_, ?_⟩
  · simp [verifyStacks] at hn
    omega
  · have hpush := BitRoutine.runs_push LoadStack.output [b] none t
    rw [hout] at hpush
    exact BitRoutine.runs_seq ht hpush

private theorem verifyFinish_runs (b : Bool) {cap : ℕ} {s : LoadStack → Word}
    (hs : WordCap cap s) :
    ∃ n ≤ 8 * cap + 11, verifyFinish.Runs n (some b) s none
      {output := [b] : LoadData}.stacks := by
  obtain ⟨n, hn, h⟩ := verifyWrite_runs b hs (some b)
  refine ⟨1 + n, by omega, ?_⟩
  cases b
  · exact BitRoutine.runs_select_false (test := fun b => b.getD false) rfl h
  · exact BitRoutine.runs_select_true (test := fun b => b.getD false) rfl h

private noncomputable def verifyCore (R : Rules) : BitRoutine LoadStack :=
  (decodeRoutine .scratch .total).seq
    (BitRoutine.select (fun b => b.getD false)
      ((reverseStack .total .buffer).seq (verifyTrail R)) verifyReject)

private def verifyRead : BitRoutine LoadStack :=
  (decodeRoutine .input .work).seq (reverseStack .work .scratch)

private noncomputable def verifyCode (R : Rules) : BitRoutine LoadStack :=
  (verifyRead.seq (verifyCore R)).seq verifyFinish

private theorem verifyCore_runs {R : Rules}
    (hr : ∀ rule ∈ R, rule.1.length = rule.2.length) {cap : ℕ} {s : LoadStack → Word}
    (hs : WordCap cap s) {x cert : Word}
    (hx : s .scratch = x) (hi : s .input = cert)
    (ht : s .total = []) (hb : s .buffer = []) :
    ∃ n ≤ 17 * cap + 14, ∃ t,
      (verifyCore R).Runs n none s (some (verifier R (x, cert))) t ∧ WordCap cap t := by
  have hxl : x.length ≤ cap := hx ▸ hs .scratch
  have hcl : cert.length ≤ cap := hi ▸ hs .input
  cases h : parsePair x with
  | none =>
    obtain ⟨n, hn, t, hd, hc⟩ := decodeRoutine_invalid
      .scratch .total (by decide) s x none hx h hs (by simpa [ht] using hxl)
    have hd' := BitRoutine.runs_select_false (test := fun b => b.getD false)
      (yes := (reverseStack .total .buffer).seq (verifyTrail R)) rfl
      (BitRoutine.runs_setFlag false (some false) t)
    refine ⟨n + (1 + 1), by omega, t, ?_, hc⟩
    simpa [verifyCore, verifier, h, verifyReject] using BitRoutine.runs_seq hd hd'
  | some p =>
    obtain ⟨u, w⟩ := p
    have he := parse_some h
    have hlen : 2 * u.length + 1 + w.length = x.length := by
      rw [he, length_encodePair]
    let t := Function.update (Function.update s .scratch w) .total u.reverse
    let z := Function.update (Function.update t .total []) .buffer u
    have hd := decodeRoutine_valid .scratch .total (by decide) s u w none (hx.trans he)
    rw [ht, List.append_nil] at hd
    have htc : WordCap cap t := (hs.update .scratch (by omega)).update .total (by
      rw [List.length_reverse]
      omega)
    have hzc : WordCap cap z := (htc.update .total (by simp)).update .buffer (by omega)
    have htu : t .total = u.reverse := by simp [t]
    have htb : t .buffer = [] := by simpa [t] using hb
    have hv := reverseStack_runs (src := .total) (dst := .buffer)
      (by decide) (by decide) (by decide) (some true) t
    rw [htu, htb, List.length_reverse, List.reverse_reverse, List.append_nil] at hv
    have hstate : TrailState cap u w cert z := ⟨hzc, by simp [z],
      by simp [z, t], by simpa [z, t] using hi, by simp [z]⟩
    obtain ⟨n, hn, y, htrail, hy⟩ := verifyTrail_runs hr cert.length hstate (le_refl _) none
    have hp := BitRoutine.runs_select_true (test := fun b => b.getD false) (no := verifyReject)
      rfl (BitRoutine.runs_seq hv htrail)
    refine ⟨u.length + 1 + (1 + (2 * u.length + 1 + n)), by omega, y, ?_, hy⟩
    simpa [verifyCore, verifier, h] using BitRoutine.runs_seq hd hp

private theorem verifyCode_runs {R : Rules} (hr : ∀ rule ∈ R, rule.1.length = rule.2.length)
    (x cert : Word) :
    ∃ n ≤ 30 * (encodePair (x, cert)).length + 40,
      (verifyCode R).Runs n none {input := encodePair (x, cert) : LoadData}.stacks none
        {output := [verifier R (x, cert)] : LoadData}.stacks := by
  let input := encodePair (x, cert)
  let cap := input.length
  let s := {input := input : LoadData}.stacks
  let t := Function.update (Function.update s .input cert) .work x.reverse
  let z := Function.update (Function.update t .work []) .scratch x
  have hlen : cap = 2 * x.length + 1 + cert.length := length_encodePair x cert
  have hcap : WordCap cap s := by intro k; cases k <;> simp [s, cap, LoadData.stacks]
  have htmp : WordCap cap t :=
    (hcap.update .input (by omega)).update .work (by rw [List.length_reverse]; omega)
  have hz : WordCap cap z := (htmp.update .work (by simp)).update .scratch (by omega)
  have hdec := decodeRoutine_valid .input .work (by decide) s x cert none rfl
  have hnil : s .work = [] := rfl
  rw [hnil, List.append_nil] at hdec
  have hrev := reverseStack_runs (src := .work) (dst := .scratch)
    (by decide) (by decide) (by decide) (some true) t
  have hw : t .work = x.reverse := by simp [t]
  have hscratch : t .scratch = [] := by simp [t, s, LoadData.stacks]
  rw [hw, hscratch, List.length_reverse, List.reverse_reverse, List.append_nil] at hrev
  obtain ⟨n, hn, y, hy, hyc⟩ := verifyCore_runs hr hz (x := x) (cert := cert)
    (by simp [z]) (by simp [z, t]) (by simp [z, t, s, LoadData.stacks])
    (by simp [z, t, s, LoadData.stacks])
  obtain ⟨m, hm, hf⟩ := verifyFinish_runs (verifier R (x, cert)) hyc
  have hread : verifyRead.Runs (x.length + 1 + (2 * x.length + 1)) none s none z :=
    BitRoutine.runs_seq hdec hrev
  refine ⟨_, ?_, BitRoutine.runs_seq (BitRoutine.runs_seq hread hy) hf⟩
  change x.length + 1 + (2 * x.length + 1) + n + m ≤ 30 * cap + 40
  omega

private theorem verifier_polytime (R : Rules) (hr : ∀ rule ∈ R, rule.1.length = rule.2.length) :
    Nonempty (Turing.TM2ComputableInPolyTime encodePair (fun b => [b]) (verifier R)) := by
  let code := verifyCode R
  let bound : Polynomial ℕ := 30 * Polynomial.X + 40
  refine ⟨⟨⟨code.machine, Equiv.refl Bool, Equiv.refl Bool⟩, bound, ?_⟩⟩
  rintro ⟨x, cert⟩
  let w := encodePair (x, cert)
  let out := [verifier R (x, cert)]
  change Turing.TM2OutputsInTime code.machine (w.map id) (some (out.map id)) (bound.eval w.length)
  have hx : List.map (id : Bool → Bool) w = w := List.map_id w
  have ho : List.map (id : Bool → Bool) out = out := List.map_id out
  have result : Turing.TM2OutputsInTime code.machine w (some out) (bound.eval w.length) := by
    let run := verifyCode_runs hr x cert
    let n := run.choose
    refine ⟨⟨n, ?_⟩, ?_⟩
    · change (fun a : Option code.machine.Cfg => a.bind code.machine.step)^[n]
        (some (Turing.initList code.machine w)) = some (Turing.haltList code.machine out)
      rw [BitRoutine.machine_init, BitRoutine.machine_halt]
      exact Path.iterate_eq run.choose_spec.2
    · simpa [w, bound, Polynomial.eval_add, Polynomial.eval_mul] using run.choose_spec.1
  exact hx.symm ▸ ho.symm ▸ result

-- A bank routine returns a finite result through its terminal label.
private structure BankRoutine (A I X : Type) where
  L : Type
  labels : Fintype L
  entry : L
  code : L → BankOp A I (X ⊕ L)

private def BankRoutine.ops {A I X : Type} (p : BankRoutine A I X) :
    (X ⊕ p.L) → Unit → BankOp A I (X ⊕ p.L)
  | .inl _, _ => p.code p.entry
  | .inr l, _ => p.code l

private def BankRoutine.enabled {X L : Type} : X ⊕ L → Unit → Prop
  | .inl _, _ => False
  | .inr _, _ => True

private def BankRoutine.Runs {A I X : Type} [DecidableEq I] (p : BankRoutine A I X)
    (n : ℕ) (r : I → ℕ) (l : List A) (x : X) (t : I → ℕ) (w : List A) : Prop :=
  Path (BankStep p.ops BankRoutine.enabled) ⟨.inr p.entry, r, l⟩ n ⟨.inl x, t, w⟩

private def BankRoutine.bindExit {A I X Y : Type} {p : BankRoutine A I X}
    (q : X → BankRoutine A I Y) :
    X ⊕ p.L → Y ⊕ (p.L ⊕ (Σ x, (q x).L))
  | .inl x => .inr (.inr ⟨x, (q x).entry⟩)
  | .inr l => .inr (.inl l)

private def BankRoutine.bind {A I X Y : Type} [Fintype X]
    (p : BankRoutine A I X) (q : X → BankRoutine A I Y) : BankRoutine A I Y :=
  letI := p.labels
  letI (x : X) := (q x).labels
  { L := p.L ⊕ (Σ x, (q x).L)
    labels := inferInstance
    entry := .inl p.entry
    code := fun
      | .inl l => (p.code l).map (BankRoutine.bindExit q)
      | .inr ⟨x, l⟩ => ((q x).code l).map (Sum.map id (fun t => .inr ⟨x, t⟩)) }

private theorem BankRoutine.runs_bind {A I X Y : Type} [DecidableEq I] [Fintype X]
    {p : BankRoutine A I X} {q : X → BankRoutine A I Y}
    {r s t : I → ℕ} {l w a : List A} {x : X} {y : Y} {n m : ℕ}
    (hp : p.Runs n r l x s w) (hq : (q x).Runs m s w y t a) :
    (p.bind q).Runs (n + m) r l y t a := by
  let k := p.bind q
  let f : X ⊕ p.L → Y ⊕ k.L := BankRoutine.bindExit q
  let g : Y ⊕ (q x).L → Y ⊕ k.L := Sum.map id (fun t => .inr ⟨x, t⟩)
  have h₁ := bank_path_map (ops' := k.ops) (enabled' := BankRoutine.enabled)
    f id (by intro j u h; cases j <;> first | exact False.elim h | rfl)
    (by intro j u h; cases j <;> first | exact False.elim h | trivial) hp
  have h₂ := bank_path_map (ops' := k.ops) (enabled' := BankRoutine.enabled)
    g id (by intro j u h; cases j <;> first | exact False.elim h | rfl)
    (by intro j u h; cases j <;> first | exact False.elim h | trivial) hq
  exact h₁.trans h₂

private def BankRoutine.loopExit {A I X : Type} {p : BankRoutine A I (Option X)} :
    Option X ⊕ p.L → X ⊕ p.L
  | .inl none => .inr p.entry
  | .inl (some x) => .inl x
  | .inr l => .inr l

private def BankRoutine.loop {A I X : Type} (p : BankRoutine A I (Option X)) :
    BankRoutine A I X :=
  { L := p.L
    labels := p.labels
    entry := p.entry
    code := fun l => (p.code l).map (BankRoutine.loopExit (p := p)) }

private theorem BankRoutine.path_loop {A I X : Type} [DecidableEq I]
    {p : BankRoutine A I (Option X)} {r s : I → ℕ} {l w : List A} {x : Option X} {n : ℕ}
    (h : p.Runs n r l x s w) :
    Path (BankStep p.loop.ops BankRoutine.enabled) ⟨.inr p.entry, r, l⟩ n
      ⟨BankRoutine.loopExit (p := p) (.inl x), s, w⟩ := by
  exact bank_path_map (ops' := p.loop.ops) (enabled' := BankRoutine.enabled)
    (BankRoutine.loopExit (p := p)) id
    (by intro j u h; cases j <;> first | exact False.elim h | rfl)
    (by intro j u h; cases j <;> first | exact False.elim h | trivial) h

private theorem BankRoutine.runs_loop_stop {A I X : Type} [DecidableEq I]
    {p : BankRoutine A I (Option X)} {r s : I → ℕ} {l w : List A} {x : X} {n : ℕ}
    (h : p.Runs n r l (some x) s w) : p.loop.Runs n r l x s w :=
  BankRoutine.path_loop h

private theorem BankRoutine.runs_loop_next {A I X : Type} [DecidableEq I]
    {p : BankRoutine A I (Option X)} {r s t : I → ℕ} {l w a : List A} {x : X} {n m : ℕ}
    (h : p.Runs n r l none s w) (h' : p.loop.Runs m s w x t a) :
    p.loop.Runs (n + m) r l x t a :=
  (BankRoutine.path_loop h).trans h'

private def BankRoutine.atom {A I X : Type} (op : BankOp A I X) : BankRoutine A I X where
  L := Unit
  labels := inferInstance
  entry := ()
  code := fun _ => op.map Sum.inl

private theorem BankRoutine.runs_atom {A I X : Type} [DecidableEq I]
    {op : BankOp A I X} {r s : I → ℕ} {l w : List A} {x : X}
    (h : op.run r l = some ⟨x, s, w⟩) : (BankRoutine.atom op).Runs 1 r l x s w := by
  apply Path.single
  refine ⟨(), trivial, ?_⟩
  change (op.map (Sum.inl : X → X ⊕ Unit)).run r l = _
  rw [BankOp.run_map, h]
  rfl

private def BankRoutine.ofUnit {A I L : Type} [Fintype L]
    (ops : L → Unit → BankOp A I L) (done : L → Bool) (entry : L) : BankRoutine A I Unit where
  L := L
  labels := inferInstance
  entry := entry
  code := fun l => (ops l ()).map (fun j => if done j then .inl () else .inr j)

private theorem BankRoutine.runs_ofUnit {A I L : Type} [DecidableEq I] [Fintype L]
    {ops : L → Unit → BankOp A I L} {enabled : L → Unit → Prop} {done : L → Bool}
    {a b : L} {n : ℕ} {r s : I → ℕ} {l w : List A}
    (h : Path (BankStep ops enabled) ⟨a, r, l⟩ n ⟨b, s, w⟩)
    (hen : ∀ j, enabled j () → done j = false) (ha : done a = false) (hb : done b = true) :
    (BankRoutine.ofUnit ops done a).Runs n r l () s w := by
  let p := BankRoutine.ofUnit ops done a
  let embed : L → Unit ⊕ L := fun j => if done j then .inl () else .inr j
  have hh := bank_path_map (ops' := p.ops) (enabled' := BankRoutine.enabled)
    embed id (by
      intro j u hj
      cases u
      have h : embed j = .inr j := by simp [embed, hen _ hj]
      rw [h]
      rfl)
    (by intro j u hj; cases u; simp [embed, hen _ hj, BankRoutine.enabled]) h
  simpa only [BankConfig.map, p, embed, ha, hb, Bool.false_eq_true, if_false, if_true,
    BitRoutine.Runs, BankRoutine.Runs, BankRoutine.ofUnit] using! hh

private def copyRegister {A I : Type} (zero src dst : I) : BankRoutine A I Unit :=
  BankRoutine.ofUnit (copyOps zero src dst) (fun q => decide (q = .done)) .clear

private theorem copyRegister_runs {A I : Type} [DecidableEq I]
    {zero src dst : I} (rz : zero ≠ dst) (rs : src ≠ dst)
    (r : I → ℕ) (l : List A) (hz : r zero = 0) (hs : r src < l.length) (hd : r dst < l.length) :
    (copyRegister zero src dst).Runs (2 * (r dst + r src + 1)) r l ()
      (Function.update r dst (r src)) l := by
  exact BankRoutine.runs_ofUnit (bank_copy zero src dst rz rs r l hz hs hd)
    (fun j hj => decide_eq_false (show j ≠ CopyLabel.done from hj)) rfl rfl

private def scanUnary {A I : Type} (marked : A → Bool) (addr size : I) : BankRoutine A I Unit :=
  BankRoutine.ofUnit (unaryOps marked addr size) (fun q => decide (q = .done)) .read

private theorem scanUnary_runs {A I : Type} [DecidableEq I]
    (marked : A → Bool) (addr size : I) (distinct : addr ≠ size)
    (a b : A) (ha : marked a = true) (hb : marked b = false)
    (n : ℕ) (pre post : List A) (r : I → ℕ) (hp : r addr = pre.length)
    (hs : r size + n < (pre ++ List.replicate n a ++ b :: post).length) :
    let l := pre ++ List.replicate n a ++ b :: post
    (scanUnary marked addr size).Runs (3 * n + 1) r l ()
      (Function.update (Function.update r addr (pre.length + n)) size (r size + n)) l := by
  exact BankRoutine.runs_ofUnit (unary_scan marked addr size distinct a b ha hb n pre post r hp hs)
    (fun j hj => decide_eq_false (show j ≠ UnaryLabel.done from hj)) rfl rfl

private def readUnaryRegister {A I : Type} (marked : A → Bool) (zero addr size : I) :
    BankRoutine A I Unit :=
  (copyRegister zero zero size).bind fun _ => scanUnary marked addr size

private theorem readUnaryRegister_runs {A I : Type} [DecidableEq I]
    (marked : A → Bool) (zero addr size : I) (has : addr ≠ size) (hzs : zero ≠ size)
    (a b : A) (ha : marked a = true) (hb : marked b = false)
    (n : ℕ) (pre post : List A) (r : I → ℕ) (hp : r addr = pre.length) (hz : r zero = 0)
    (hs : r size < (pre ++ List.replicate n a ++ b :: post).length) :
    let l := pre ++ List.replicate n a ++ b :: post
    (readUnaryRegister marked zero addr size).Runs (2 * (r size + 1) + (3 * n + 1)) r l ()
      (Function.update (Function.update r addr (pre.length + n)) size n) l := by
  let l := pre ++ List.replicate n a ++ b :: post
  have hl : n < l.length := by simp [l]; omega
  have hc := copyRegister_runs hzs hzs r l hz (by omega) hs
  rw [hz, Nat.add_zero] at hc
  let t := Function.update r size 0
  have ht : t addr = pre.length := by simp [t, Function.update_of_ne has, hp]
  have hf : t size = 0 := by simp [t]
  have ht' := scanUnary_runs marked addr size has a b ha hb n pre post t ht (by rw [hf, Nat.zero_add]; exact hl)
  dsimp only at ht'
  rw [hf, Nat.zero_add] at ht'
  have he : Function.update (Function.update t addr (pre.length + n)) size n =
      Function.update (Function.update r addr (pre.length + n)) size n := by
    funext k
    by_cases hk : k = size
    · simp [hk]
    by_cases hp : k = addr
    · simp [hp, Function.update_of_ne has]
    · simp [t, Function.update_of_ne hk, Function.update_of_ne hp]
  rw [he] at ht'
  exact BankRoutine.runs_bind hc ht'

private def BankRoutine.readAt {A I X : Type} (i : I) (f : A → X) : BankRoutine A I X :=
  .atom (.data i fun a => (f a, a))

private theorem BankRoutine.runs_readAt {A I X : Type} [DecidableEq I] (i : I) (f : A → X)
    {r : I → ℕ} {l : List A} {a : A} (h : l[r i]? = some a) :
    (BankRoutine.readAt i f).Runs 1 r l (f a) r l :=
  BankRoutine.runs_atom (bank_read_register r l i f a h)

private def BankRoutine.writeAt {A I X : Type} (i : I) (a : A) (x : X) : BankRoutine A I X :=
  .atom (.data i fun _ => (x, a))

private theorem BankRoutine.runs_writeAt {A I X : Type} [DecidableEq I] (i : I) (a : A) (x : X)
    {r : I → ℕ} {l : List A} (h : r i < l.length) :
    (BankRoutine.writeAt i a x).Runs 1 r l x r (l.set (r i) a) := by
  apply BankRoutine.runs_atom
  simp [BankOp.run, List.getElem?_eq_getElem h]

private def BankRoutine.advance {A I : Type} (i : I) : BankRoutine A I Unit :=
  .atom (.inc i ())

private theorem BankRoutine.runs_advance {A I : Type} [DecidableEq I] (i : I)
    {r : I → ℕ} {l : List A} (h : r i < l.length) :
    (BankRoutine.advance i).Runs 1 r l () (Function.update r i (r i + 1)) l :=
  BankRoutine.runs_atom (bank_increment_register r l i () h)

private def BankRoutine.eqAt {A I : Type} (i j : I) : BankRoutine A I Bool :=
  .atom (.cmp i j id)

private theorem BankRoutine.runs_eqAt {A I : Type} [DecidableEq I] (i j : I)
    {r : I → ℕ} {l : List A} (h : min (r i) (r j) < l.length) :
    (BankRoutine.eqAt i j).Runs 1 r l (decide (r i = r j)) r l := by
  apply BankRoutine.runs_atom
  simp [BankOp.run, h]

private def BankRoutine.returnAt {A I X : Type} (i : I) (x : X) : BankRoutine A I X :=
  .atom (.cmp i i fun _ => x)

private theorem BankRoutine.runs_returnAt {A I X : Type} [DecidableEq I] (i : I) (x : X)
    {r : I → ℕ} {l : List A} (h : r i < l.length) :
    (BankRoutine.returnAt i x).Runs 1 r l x r l := by
  apply BankRoutine.runs_atom
  simp [BankOp.run, h]

private def readDelimited {A I : Type} (marked : A → Bool) (zero addr size : I) :
    BankRoutine A I Unit :=
  (readUnaryRegister marked zero addr size).bind fun _ => BankRoutine.advance addr

private theorem readDelimited_runs {A I : Type} [DecidableEq I]
    (marked : A → Bool) (zero addr size : I) (has : addr ≠ size) (hzs : zero ≠ size)
    (a b : A) (ha : marked a = true) (hb : marked b = false)
    (n : ℕ) (pre post : List A) (r : I → ℕ) (hp : r addr = pre.length) (hz : r zero = 0)
    (hs : r size < (pre ++ List.replicate n a ++ b :: post).length) :
    let l := pre ++ List.replicate n a ++ b :: post
    (readDelimited marked zero addr size).Runs (2 * (r size + 1) + (3 * n + 1) + 1) r l ()
      (Function.update (Function.update r addr (pre.length + n + 1)) size n) l := by
  let l := pre ++ List.replicate n a ++ b :: post
  let t := Function.update (Function.update r addr (pre.length + n)) size n
  have h := readUnaryRegister_runs marked zero addr size has hzs a b ha hb n pre post r hp hz hs
  have ht : t addr = pre.length + n := by simp [t, Function.update_of_ne has]
  have hb' : t addr < l.length := by simp [ht, l]
  have hinc := BankRoutine.runs_advance addr hb'
  rw [ht] at hinc
  have he : Function.update t addr (pre.length + n + 1) =
      Function.update (Function.update r addr (pre.length + n + 1)) size n := by
    funext k
    by_cases hk : k = addr
    · simp [hk, Function.update_of_ne has]
    by_cases hs : k = size
    · simp [hs, t, Function.update_of_ne has.symm]
    · simp [t, Function.update_of_ne hk, Function.update_of_ne hs]
  rw [he] at hinc
  exact BankRoutine.runs_bind h hinc

private inductive InterpReg where
  | zero | scan | record | key | value | field
  | root | pc | row | source | target | expected
  | stop | output | yes | program | boundary | input | low | high | bit0 | bit1
  deriving DecidableEq

private instance : Fintype InterpReg :=
  Fintype.ofList [.zero, .scan, .record, .key, .value, .field,
    .root, .pc, .row, .source, .target, .expected,
    .stop, .output, .yes, .program, .boundary, .input, .low, .high, .bit0, .bit1]
    (by intro x; cases x <;> simp)

private inductive RowKind where
  | jump | push | look (pop present : Bool)
  deriving DecidableEq

private inductive InterpCell where
  | record : StackCell → InterpCell
  | instruction : RowKind → InterpCell
  | boundary
  | bit : Bool → InterpCell
  | blank
  deriving DecidableEq

private instance : Fintype InterpCell :=
  Fintype.ofList [.record .live, .record .erased, .record .tick, .record .separator,
    .record .endRecord, .boundary, .bit false, .bit true, .blank,
    .instruction .jump, .instruction .push, .instruction (.look false false),
    .instruction (.look false true), .instruction (.look true false), .instruction (.look true true)] (by
      intro x
      cases x with
      | record c => cases c <;> simp
      | instruction op => cases op with
        | jump | push => simp
        | look pop present => cases pop <;> cases present <;> simp
      | bit b => cases b <;> simp
      | boundary | blank => simp)

private abbrev InterpRoutine := BankRoutine InterpCell InterpReg

private def logMark : InterpCell → Bool
  | .record .tick => true
  | _ => false

private def logLead (live : Bool) : InterpCell :=
  .record (if live then .live else .erased)

private def logRow (d : StackRecord) : List InterpCell := d.tape.map InterpCell.record

private theorem logRow_eq (d : StackRecord) :
    logRow d = logLead d.live :: List.replicate d.stack (.record .tick) ++
      .record .separator :: List.replicate d.symbol (.record .tick) ++ [.record .endRecord] := by
  simp [logRow, StackRecord.tape, logLead]

private def logData (L : StackLog) : List InterpCell := L.tape.map InterpCell.record

private theorem logData_cons (d : StackRecord) (L : StackLog) :
    logData (d :: L) = logRow d ++ logData L := by
  simp [logData, logRow, StackLog.tape]

private def logAction (live sameKey pop : Bool) : InterpRoutine (Option Bool) :=
  if live && sameKey then
    if pop then BankRoutine.writeAt .record (.record .erased) (some true)
    else BankRoutine.returnAt .zero (some true)
  else BankRoutine.returnAt .zero none

private def logReadRow (live pop : Bool) : InterpRoutine (Option Bool) :=
  (copyRegister .zero .scan .record).bind fun _ =>
  (BankRoutine.advance .scan).bind fun _ =>
  (readDelimited logMark .zero .scan .field).bind fun _ =>
  (readDelimited logMark .zero .scan .value).bind fun _ =>
  (BankRoutine.eqAt .key .field).bind fun sameKey =>
    logAction live sameKey pop

private def logReadBranch (pop : Bool) : InterpCell → InterpRoutine (Option Bool)
  | .record .live => logReadRow true pop
  | .record .erased => logReadRow false pop
  | _ => BankRoutine.returnAt .zero (some false)

private def logReadBody (pop : Bool) : InterpRoutine (Option Bool) :=
  (BankRoutine.readAt .scan id).bind (logReadBranch pop)

private def logRead (pop : Bool) : InterpRoutine Bool := (logReadBody pop).loop

private structure LogCursor (width position : ℕ) (r : InterpReg → ℕ) : Prop where
  zero : r .zero = 0
  scan : r .scan = position
  record_lt : r .record < width
  field_lt : r .field < width
  value_lt : r .value < width

private def LogPreserves (r t : InterpReg → ℕ) : Prop :=
  ∀ j, j ≠ .record → j ≠ .scan → j ≠ .field → j ≠ .value → t j = r j

private theorem logReadBody_row (pop : Bool) (d : StackRecord) (pre post : List InterpCell)
    (r : InterpReg → ℕ) (hr : LogCursor (pre ++ logRow d ++ post).length pre.length r) :
    let l := pre ++ logRow d ++ post
    let hit := d.live && decide (r .key = d.stack)
    ∃ n ≤ 20 * (l.length + 1), ∃ t,
      (logReadBody pop).Runs n r l (if hit then some true else none) t
        (if hit && pop then pre ++ logRow {d with live := false} ++ post else l) ∧
      LogCursor l.length (pre.length + d.width) t ∧ t .key = r .key ∧
      t .value = d.symbol ∧ LogPreserves r t ∧ t .record = pre.length := by
  let l := pre ++ logRow d ++ post
  let pre₁ := pre ++ [logLead d.live]
  let pre₂ := pre₁ ++ List.replicate d.stack (.record .tick) ++ [.record .separator]
  have hshape₁ : pre₁ ++ List.replicate d.stack (.record .tick) ++
      .record .separator :: (List.replicate d.symbol (.record .tick) ++ .record .endRecord :: post) = l := by
    simp [pre₁, l, logRow_eq, List.append_assoc]
  have hshape₂ : pre₂ ++ List.replicate d.symbol (.record .tick) ++ .record .endRecord :: post = l := by
    simp [pre₂, List.append_assoc, ← hshape₁]
  have hlen : l.length = pre.length + d.stack + d.symbol + 3 + post.length := by
    simp [l, logRow_eq]
    omega
  have hpre₁ : pre₁.length = pre.length + 1 := by simp [pre₁]
  have hpre₂ : pre₂.length = pre.length + d.stack + 2 := by
    simp [pre₂, hpre₁]
    omega
  let r₁ := Function.update r .record pre.length
  let r₂ := Function.update r₁ .scan pre₁.length
  let r₃ := Function.update (Function.update r₂ .scan pre₂.length) .field d.stack
  let r₄ := Function.update (Function.update r₃ .scan (pre.length + d.width)) .value d.symbol
  have hp : l[r .scan]? = some (logLead d.live) := by
    simp [l, hr.scan, logRow_eq, List.append_assoc, List.getElem?_append_right]
  have hlead := BankRoutine.runs_readAt (A := InterpCell) InterpReg.scan id hp
  have hc := copyRegister_runs (zero := InterpReg.zero) (src := .scan) (dst := .record)
    (by decide) (by decide) r l hr.zero (by rw [hr.scan]; omega) hr.record_lt
  rw [hr.scan] at hc
  have h₁ : r₁ .scan = pre.length := by simpa [r₁] using hr.scan
  have ha := BankRoutine.runs_advance InterpReg.scan (r := r₁) (l := l) (by rw [h₁]; omega)
  rw [h₁, ← hpre₁] at ha
  have h₂ : r₂ .scan = pre₁.length := by simp [r₂]
  have h₂z : r₂ .zero = 0 := by simpa [r₂, r₁] using hr.zero
  have h₂f : r₂ .field < l.length := by simpa [r₂, r₁, l] using hr.field_lt
  have hs := readDelimited_runs logMark InterpReg.zero .scan .field (by decide) (by decide)
    (.record .tick) (.record .separator) rfl rfl d.stack pre₁
    (List.replicate d.symbol (.record .tick) ++ .record .endRecord :: post)
    r₂ h₂ h₂z (by rw [hshape₁]; exact h₂f)
  dsimp only at hs
  rw [hshape₁, show pre₁.length + d.stack + 1 = pre₂.length by omega] at hs
  have h₃ : r₃ .scan = pre₂.length := by simp [r₃]
  have h₃z : r₃ .zero = 0 := by simpa [r₃, r₂, r₁] using hr.zero
  have h₃v : r₃ .value < l.length := by simpa [r₃, r₂, r₁, l] using hr.value_lt
  have hv := readDelimited_runs logMark InterpReg.zero .scan .value (by decide) (by decide)
    (.record .tick) (.record .endRecord) rfl rfl d.symbol pre₂ post
    r₃ h₃ h₃z (by rw [hshape₂]; exact h₃v)
  dsimp only at hv
  have hwidth : pre₂.length + d.symbol + 1 = pre.length + d.width := by
    unfold StackRecord.width
    omega
  rw [hshape₂, hwidth] at hv
  have hr₄ : LogCursor l.length (pre.length + d.width) r₄ := by
    constructor
    · simpa [r₄, r₃, r₂, r₁] using hr.zero
    · simp [r₄]
    · simp [r₄, r₃, r₂, r₁]
      omega
    · simp [r₄, r₃]
      omega
    · simp [r₄]
      omega
  have hkey : r₄ .key = r .key := by simp [r₄, r₃, r₂, r₁]
  have hfield : r₄ .field = d.stack := by simp [r₄, r₃]
  have hrec : r₄ .record = pre.length := by simp [r₄, r₃, r₂, r₁]
  have he := BankRoutine.runs_eqAt InterpReg.key .field (r := r₄) (l := l)
    ((min_le_right _ _).trans_lt hr₄.field_lt)
  rw [hkey, hfield] at he
  let sameKey := decide (r .key = d.stack)
  let hit := d.live && sameKey
  have hw : l.set (r₄ .record) (.record .erased) = pre ++ logRow {d with live := false} ++ post := by
    simp [hrec, l, logRow_eq, logLead, List.append_assoc]
  have hact : (logAction d.live sameKey pop).Runs 1 r₄ l
      (if hit then some true else none) r₄
      (if hit && pop then pre ++ logRow {d with live := false} ++ post else l) := by
    cases hh : hit
    · simpa [logAction, ← show hit = (d.live && sameKey) from rfl, hh] using!
        (BankRoutine.runs_returnAt InterpReg.zero (none : Option Bool) (r := r₄) (l := l)
          (by rw [hr₄.zero]; omega))
    · cases pop
      · simpa [logAction, ← show hit = (d.live && sameKey) from rfl, hh] using!
          (BankRoutine.runs_returnAt InterpReg.zero (some true) (r := r₄) (l := l)
            (by rw [hr₄.zero]; omega))
      · have hw' := BankRoutine.runs_writeAt InterpReg.record (InterpCell.record .erased)
          (some true) (r := r₄) (l := l) hr₄.record_lt
        rw [hw] at hw'
        simpa [logAction, ← show hit = (d.live && sameKey) from rfl, hh] using! hw'
  have hout := BankRoutine.runs_bind (q := fun b => logAction d.live b pop) he hact
  have hrow : (logReadRow d.live pop).Runs _ r l (if hit then some true else none) r₄ _ :=
    BankRoutine.runs_bind hc (BankRoutine.runs_bind ha (BankRoutine.runs_bind hs
      (BankRoutine.runs_bind hv hout)))
  have hbody : (logReadBody pop).Runs (1 +
        (2 * (r .record + pre.length + 1) + (1 +
          (2 * (r₂ .field + 1) + (3 * d.stack + 1) + 1 +
            (2 * (r₃ .value + 1) + (3 * d.symbol + 1) + 1 + (1 + 1)))))) r l
      (if hit then some true else none) r₄
      (if hit && pop then pre ++ logRow {d with live := false} ++ post else l) := by
    apply BankRoutine.runs_bind (q := logReadBranch pop) hlead
    cases h : d.live <;> simpa [logReadBranch, logLead, h] using! hrow
  refine ⟨_, ?_, r₄, hbody, hr₄, hkey, by simp [r₄], ?_, hrec⟩
  · change _ ≤ 20 * (l.length + 1)
    have h₀ : r .record < l.length := hr.record_lt
    omega
  · intro j hj₁ hj₂ hj₃ hj₄
    simp [r₄, r₃, r₂, r₁, Function.update_of_ne hj₁, Function.update_of_ne hj₂,
      Function.update_of_ne hj₃, Function.update_of_ne hj₄]

private theorem logRow_length (d : StackRecord) : (logRow d).length = d.width := by
  simp [logRow, d.tape_length]

private theorem logRead_runs (pop : Bool) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ)
    (hr : LogCursor (pre ++ logData L ++ .boundary :: post).length pre.length r) :
    let l := pre ++ logData L ++ .boundary :: post
    let result := L.scan (r .key)
    ∃ n ≤ 20 * (l.length + 1) * (L.length + 1), ∃ (found : Bool) (t : InterpReg → ℕ),
      (logRead pop).Runs n r l found t
        (pre ++ logData (if pop then result.2 else L) ++ .boundary :: post) ∧
      (if found then some (t .value) else none) = result.1 ∧
      LogCursor l.length (t .scan) t ∧ t .scan < l.length ∧ t .key = r .key ∧ LogPreserves r t ∧
      (found = true → l.set (t .record) (.record .erased) =
        pre ++ logData result.2 ++ .boundary :: post) := by
  induction L generalizing pre r with
  | nil =>
    let l := pre ++ logData [] ++ .boundary :: post
    have hn : pre.length < l.length := by simp [l, logData, StackLog.tape]
    have hp : l[r .scan]? = some InterpCell.boundary := by
      simp [l, hr.scan, logData, StackLog.tape]
    have hread := BankRoutine.runs_readAt InterpReg.scan id hp
    have hret := BankRoutine.runs_returnAt InterpReg.zero (some false) (r := r) (l := l)
      (by rw [hr.zero]; omega)
    have hb : (logReadBody pop).Runs 2 r l (some false) r l :=
      BankRoutine.runs_bind (q := logReadBranch pop) hread hret
    have hloop : (logRead pop).Runs 2 r l false r l := BankRoutine.runs_loop_stop hb
    refine ⟨2, ?_, false, r, ?_, rfl, ?_, by rw [hr.scan]; exact hn, rfl, (fun _ _ _ _ _ => rfl), by simp⟩
    · simp only [List.length_nil, Nat.zero_add, Nat.mul_one]
      change 2 ≤ 20 * (l.length + 1)
      omega
    · cases pop <;> exact hloop
    · rw [hr.scan]
      exact hr
  | cons d L ih =>
    let suffix := logData L ++ InterpCell.boundary :: post
    let l := pre ++ logData (d :: L) ++ InterpCell.boundary :: post
    have hl : pre ++ logRow d ++ suffix = l := by
      simp [l, suffix, logData_cons, List.append_assoc]
    obtain ⟨n, hn, t, ht, hcur, hkey, hval, hstable, hrec⟩ :=
      logReadBody_row pop d pre suffix r (by rw [hl]; exact hr)
    rw [hl] at hn ht hcur
    have hc : LogCursor l.length (t .scan) t := hcur.scan.symm ▸ hcur
    by_cases hhit : d.live ∧ d.stack = r .key
    · have hb : (d.live && decide (r .key = d.stack)) = true := by
        simp [hhit.1, hhit.2.symm]
      rw [hb] at ht
      simp only [if_true, Bool.true_and] at ht
      have hloop := BankRoutine.runs_loop_stop ht
      rw [StackLog.scan, if_pos hhit]
      refine ⟨n, hn.trans ?_, true, t, ?_, ?_, hc, ?_, hkey, hstable, ?_⟩
      · exact Nat.le_mul_of_pos_right _ (by omega)
      · cases pop <;> simpa [logRead, l, suffix, logData_cons, List.append_assoc] using hloop
      · simp [hval]
      · change t .scan < l.length
        rw [hcur.scan, ← hl]
        simp only [List.length_append, logRow_length, suffix, List.length_cons]
        omega
      · intro _
        simp [hrec, l, logData_cons, logRow_eq, logLead, List.append_assoc]
    · have hb : (d.live && decide (r .key = d.stack)) = false := by
        cases h : d.live
        · rfl
        · have hne : r .key ≠ d.stack := fun he => hhit ⟨h, he.symm⟩
          simp [h, hne]
      rw [hb] at ht
      simp only [Bool.false_eq_true, if_false, Bool.false_and] at ht
      have he : (pre ++ logRow d).length = pre.length + d.width := by simp [logRow_length]
      have hinput : (pre ++ logRow d) ++ logData L ++ InterpCell.boundary :: post = l := by
        simpa only [suffix, List.append_assoc] using hl
      have hcur' : LogCursor ((pre ++ logRow d) ++ logData L ++ .boundary :: post).length
          (pre ++ logRow d).length t := by
        rw [hinput, he]
        exact hcur
      obtain ⟨m, hm, found, u, hu, hout, huCur, huScan, huKey, huStable, huErase⟩ := ih (pre ++ logRow d) t hcur'
      rw [hinput] at hm hu huCur huScan huErase
      rw [hkey] at hu hout huErase
      have hloop := BankRoutine.runs_loop_next ht hu
      rw [StackLog.scan, if_neg hhit]
      refine ⟨n + m, ?_, found, u, ?_, hout, huCur, huScan, huKey.trans hkey, ?_, ?_⟩
      · change n + m ≤ 20 * (l.length + 1) * (L.length + 1 + 1)
        rw [Nat.mul_succ]
        omega
      · cases pop <;> simpa [logRead, l, logData_cons, List.append_assoc] using hloop
      · intro j hj₁ hj₂ hj₃ hj₄
        exact (huStable j hj₁ hj₂ hj₃ hj₄).trans (hstable j hj₁ hj₂ hj₃ hj₄)
      · intro hf
        simpa only [l, logData_cons, List.append_assoc] using huErase hf

private def BankRoutine.rewind {A I : Type} (i : I) : BankRoutine A I Unit :=
  .atom (.dec i ())

private theorem BankRoutine.runs_rewind {A I : Type} [DecidableEq I] (i : I)
    {r : I → ℕ} {l : List A} (hp : 0 < r i) (hl : r i < l.length) :
    (BankRoutine.rewind i).Runs 1 r l () (Function.update r i (r i - 1)) l := by
  apply BankRoutine.runs_atom
  simp [BankOp.run, hp, hl]

private def BankRoutine.writeBack {A I X : Type} (i : I) (a : A) (x : X) :
    BankRoutine A I X :=
  (BankRoutine.rewind i).bind fun _ => BankRoutine.writeAt i a x

private theorem BankRoutine.runs_writeBack {A I X : Type} [DecidableEq I]
    (i : I) (before after : List A) (old new : A) (x : X) (r : I → ℕ)
    (hi : r i = before.length + 1) (ha : after ≠ []) :
    (BankRoutine.writeBack i new x).Runs 2 r (before ++ old :: after) x
      (Function.update r i before.length) (before ++ new :: after) := by
  let l := before ++ old :: after
  let t := Function.update r i before.length
  have hh : 0 < after.length := List.length_pos_iff.mpr ha
  have hl : r i < l.length := by simp [l, hi] <;> omega
  have hd := BankRoutine.runs_rewind i (by omega) hl
  rw [show r i - 1 = before.length by omega] at hd
  have ht : t i < l.length := by simp [t, l]
  have hw := BankRoutine.runs_writeAt i new x ht
  have he : l.set (t i) new = before ++ new :: after := by simp [t, l]
  rw [he] at hw
  exact BankRoutine.runs_bind (q := fun _ => BankRoutine.writeAt i new x) hd hw

private def writeBackRepeatBody {A I : Type} (zero addr count : I) (a : A) :
    BankRoutine A I (Option Unit) :=
  (BankRoutine.eqAt count zero).bind fun done =>
    if done then BankRoutine.returnAt zero (some ())
    else (BankRoutine.rewind count).bind fun _ => BankRoutine.writeBack addr a none

private def writeBackRepeat {A I : Type} (zero addr count : I) (a : A) : BankRoutine A I Unit :=
  (writeBackRepeatBody zero addr count a).loop

private theorem writeBackRepeat_runs {A I : Type} [DecidableEq I]
    (zero addr count : I) (hac : addr ≠ count) (hzc : zero ≠ count) (hza : zero ≠ addr)
    (old new : A) (pre post : List A) (hnil : post ≠ []) (n : ℕ) (r : I → ℕ)
    (hz : r zero = 0) (ha : r addr = pre.length + n) (hc : r count = n) :
    (writeBackRepeat zero addr count new).Runs (4 * n + 2)
      r (pre ++ List.replicate n old ++ post) ()
      (Function.update (Function.update r addr pre.length) count 0)
      (pre ++ List.replicate n new ++ post) := by
  induction n generalizing post r with
  | zero =>
    let l := pre ++ post
    have hl : 0 < l.length := by
      have hp := List.length_pos_iff.mpr hnil
      simp [l]
      omega
    have he := BankRoutine.runs_eqAt count zero (r := r) (l := l) (by rw [hz]; simpa using hl)
    rw [show decide (r count = r zero) = true by simp [hc, hz]] at he
    have hr := BankRoutine.runs_returnAt zero (some ()) (r := r) (l := l) (by rwa [hz])
    have hbody : (writeBackRepeatBody zero addr count new).Runs 2 r l (some ()) r l := by
      apply BankRoutine.runs_bind (m := 1) (q := fun done =>
        if done then BankRoutine.returnAt zero (some ())
        else (BankRoutine.rewind count).bind fun _ => BankRoutine.writeBack addr new none) he
      exact hr
    have hu : Function.update (Function.update r addr pre.length) count 0 = r := by
      rw [← show r addr = pre.length by simpa using ha, Function.update_eq_self,
        ← hc, Function.update_eq_self]
    simpa [writeBackRepeat, l, hu] using (BankRoutine.runs_loop_stop hbody)
  | succ n ih =>
    let l := pre ++ List.replicate (n + 1) old ++ post
    have hp := List.length_pos_iff.mpr hnil
    have hl : n + 1 < l.length := by simp [l]; omega
    have he := BankRoutine.runs_eqAt count zero (r := r) (l := l) (by rw [hc, hz]; omega)
    rw [show decide (r count = r zero) = false by simp [hc, hz]] at he
    let r₁ := Function.update r count n
    have hd := BankRoutine.runs_rewind count (r := r) (l := l) (by omega) (by rwa [hc])
    rw [show r count - 1 = n by omega] at hd
    have ha₁ : r₁ addr = (pre ++ List.replicate n old).length + 1 := by
      simp [r₁, Function.update_of_ne hac, ha] <;> omega
    have hw := BankRoutine.runs_writeBack addr (pre ++ List.replicate n old) post
      old new (none : Option Unit) r₁ ha₁ hnil
    have hshape : (pre ++ List.replicate n old) ++ old :: post = l := by
      simp [l, List.replicate_succ', List.append_assoc]
    rw [hshape, show (pre ++ List.replicate n old).length = pre.length + n by simp] at hw
    let r₂ := Function.update r₁ addr (pre.length + n)
    have hbody : (writeBackRepeatBody zero addr count new).Runs 4 r l none r₂
        ((pre ++ List.replicate n old) ++ new :: post) := by
      apply BankRoutine.runs_bind (m := 3) (q := fun done =>
        if done then BankRoutine.returnAt zero (some ())
        else (BankRoutine.rewind count).bind fun _ => BankRoutine.writeBack addr new none) he
      simp only [Bool.false_eq_true, if_false]
      exact BankRoutine.runs_bind (q := fun _ => BankRoutine.writeBack addr new none) hd hw
    have hnz : (new :: post) ≠ [] := by simp
    have hz₂ : r₂ zero = 0 := by simp [r₂, r₁, Function.update_of_ne hza, Function.update_of_ne hzc, hz]
    have ha₂ : r₂ addr = pre.length + n := by simp [r₂]
    have hc₂ : r₂ count = n := by simp [r₂, r₁, Function.update_of_ne hac.symm]
    have ht := ih (new :: post) hnz r₂ hz₂ ha₂ hc₂
    have hu : Function.update (Function.update r₂ addr pre.length) count 0 =
        Function.update (Function.update r addr pre.length) count 0 := by
      funext j
      by_cases hj : j = count
      · simp [hj]
      by_cases hi : j = addr
      · simp [hi, Function.update_of_ne hac]
      · simp [r₂, r₁, Function.update_of_ne hi, Function.update_of_ne hj]
    rw [hu] at ht
    have hloop := BankRoutine.runs_loop_next hbody ht
    have heq : 4 + (4 * n + 2) = 4 * (n + 1) + 2 := by omega
    simpa [writeBackRepeat, l, heq, List.replicate_succ', List.append_assoc] using hloop

private def writeBackField {A I : Type} (zero addr src count : I) (a : A) :
    BankRoutine A I Unit :=
  (copyRegister zero src count).bind fun _ => writeBackRepeat zero addr count a

private theorem writeBackField_runs {A I : Type} [DecidableEq I]
    (zero addr src count : I) (hac : addr ≠ count) (hzc : zero ≠ count)
    (hza : zero ≠ addr) (hsc : src ≠ count)
    (old new : A) (pre post : List A) (hnil : post ≠ []) (n : ℕ) (r : I → ℕ)
    (hz : r zero = 0) (ha : r addr = pre.length + n) (hs : r src = n)
    (hc : r count < (pre ++ List.replicate n old ++ post).length) :
    (writeBackField zero addr src count new).Runs (2 * (r count + n + 1) + (4 * n + 2))
      r (pre ++ List.replicate n old ++ post) ()
      (Function.update (Function.update r addr pre.length) count 0)
      (pre ++ List.replicate n new ++ post) := by
  let l := pre ++ List.replicate n old ++ post
  let t := Function.update r count n
  have hp := List.length_pos_iff.mpr hnil
  have hsrc : r src < l.length := by simp [l, hs] <;> omega
  have hcopy := copyRegister_runs hzc hsc r l hz hsrc hc
  rw [hs] at hcopy
  have hrepeat := writeBackRepeat_runs zero addr count hac hzc hza old new pre post hnil n t
    (by simp [t, Function.update_of_ne hzc, hz]) (by simp [t, Function.update_of_ne hac, ha])
    (by simp [t])
  have hu : Function.update (Function.update t addr pre.length) count 0 =
      Function.update (Function.update r addr pre.length) count 0 := by
    funext j
    by_cases hj : j = count
    · simp [hj]
    by_cases hi : j = addr
    · simp [hi, Function.update_of_ne hac]
    · simp [t, Function.update_of_ne hi, Function.update_of_ne hj]
  rw [hu] at hrepeat
  exact BankRoutine.runs_bind (q := fun _ => writeBackRepeat zero addr count new) hcopy hrepeat

private def logPush : InterpRoutine Unit :=
  (BankRoutine.writeBack .scan (.record .endRecord) ()).bind fun _ =>
  (writeBackField .zero .scan .value .field (.record .tick)).bind fun _ =>
  (BankRoutine.writeBack .scan (.record .separator) ()).bind fun _ =>
  (writeBackField .zero .scan .key .field (.record .tick)).bind fun _ =>
  BankRoutine.writeBack .scan (.record .live) ()

private theorem logPush_runs (L : StackLog) (pre post : List InterpCell) (r : InterpReg → ℕ) :
    let d : StackRecord := ⟨r .key, r .value, true⟩
    let suffix := logData L ++ .boundary :: post
    let l := pre ++ List.replicate d.width .blank ++ suffix
    r .zero = 0 → r .scan = pre.length + d.width → r .field < l.length →
    ∃ n ≤ 20 * (l.length + 1),
      logPush.Runs n r l ()
        (Function.update (Function.update r .scan pre.length) .field 0)
        (pre ++ logData (d :: L) ++ .boundary :: post) := by
  dsimp only
  intro hz hscan hfield
  let k := r .key
  let a := r .value
  let d : StackRecord := ⟨k, a, true⟩
  let suffix := logData L ++ InterpCell.boundary :: post
  let l := pre ++ List.replicate d.width InterpCell.blank ++ suffix
  let p₁ := pre ++ [InterpCell.blank]
  let p₂ := p₁ ++ List.replicate k InterpCell.blank
  let p₃ := p₂ ++ [InterpCell.blank]
  let p₄ := p₃ ++ List.replicate a InterpCell.blank
  have hlen₁ : p₁.length = pre.length + 1 := by simp [p₁]
  have hlen₂ : p₂.length = pre.length + 1 + k := by simp [p₂, hlen₁]
  have hlen₃ : p₃.length = pre.length + 1 + k + 1 := by simp [p₃, hlen₂]
  have hlen₄ : p₄.length = pre.length + 1 + k + 1 + a := by simp [p₄, hlen₃]
  have hd : d.width = 1 + k + 1 + a + 1 := by
    change k + a + 3 = _
    omega
  have hl : p₄ ++ .blank :: suffix = l := by
    simp [l, hd, p₄, p₃, p₂, p₁, List.replicate_add, List.append_assoc]
  have hlen : l.length = pre.length + d.width + suffix.length := by simp [l, Nat.add_assoc]
  have hnon : suffix ≠ [] := by simp [suffix]
  let q₁ := InterpCell.record .endRecord :: suffix
  let q₂ := List.replicate a (InterpCell.record .tick) ++ q₁
  let q₃ := InterpCell.record .separator :: q₂
  let q₄ := List.replicate k (InterpCell.record .tick) ++ q₃
  let r₁ := Function.update r .scan p₄.length
  let r₂ := Function.update (Function.update r₁ .scan p₃.length) .field 0
  let r₃ := Function.update r₂ .scan p₂.length
  let r₄ := Function.update (Function.update r₃ .scan p₁.length) .field 0
  have h₁ := BankRoutine.runs_writeBack InterpReg.scan p₄ suffix .blank
    (.record .endRecord) () r (by change r .scan = _; rw [hscan, hlen₄, hd]; omega) hnon
  rw [hl] at h₁
  have h₁f : r₁ .field < (p₃ ++ List.replicate a InterpCell.blank ++ q₁).length := by
    have hh : r .field < l.length := hfield
    simp [r₁, hlen, hlen₃, hd, q₁]
    omega
  have h₂ := writeBackField_runs InterpReg.zero .scan .value .field
    (by decide) (by decide) (by decide) (by decide) .blank (.record .tick) p₃ q₁ (by simp [q₁])
    a r₁ (by simpa [r₁] using hz) (by simp [r₁, hlen₄, hlen₃]) (by simp [r₁, a]) h₁f
  have h₃ := BankRoutine.runs_writeBack InterpReg.scan p₂ q₂ .blank
    (.record .separator) () r₂ (by simp [r₂, hlen₃, hlen₂]) (by simp [q₂, q₁])
  have h₄ := writeBackField_runs InterpReg.zero .scan .key .field
    (by decide) (by decide) (by decide) (by decide) .blank (.record .tick) p₁ q₃ (by simp [q₃])
    k r₃ (by simpa [r₃, r₂, r₁] using hz) (by simp [r₃, hlen₂, hlen₁])
    (by simp [r₃, r₂, r₁, k]) (by simp [r₃, r₂, q₃])
  have h₅ := BankRoutine.runs_writeBack InterpReg.scan pre q₄ .blank
    (.record .live) () r₄ (by simp [r₄, hlen₁]) (by simp [q₄, q₃])
  have hu : Function.update r₄ .scan pre.length =
      Function.update (Function.update r .scan pre.length) .field 0 := by
    funext j
    cases j <;> simp [r₄, r₃, r₂, r₁]
  rw [hu] at h₅
  have h₃data : p₂ ++ .blank :: q₂ = p₃ ++ q₂ := by simp [p₃, List.append_assoc]
  have h₅data : pre ++ .blank :: q₄ = p₁ ++ q₄ := by simp [p₁, List.append_assoc]
  rw [h₃data] at h₃
  rw [h₅data] at h₅
  have h₂data : p₃ ++ List.replicate a (.record .tick) ++ q₁ = p₃ ++ q₂ := by
    simp [q₂, List.append_assoc]
  have h₄data : p₁ ++ List.replicate k (.record .tick) ++ q₃ = p₁ ++ q₄ := by
    simp [q₄, List.append_assoc]
  rw [h₂data] at h₂
  rw [h₄data] at h₄
  have hrun : logPush.Runs
      (2 + (2 * (r₁ .field + a + 1) + (4 * a + 2) + (2 +
        (2 * (r₃ .field + k + 1) + (4 * k + 2) + 2)))) r l ()
      (Function.update (Function.update r .scan pre.length) .field 0)
      (pre ++ .record .live :: q₄) :=
    BankRoutine.runs_bind h₁ (BankRoutine.runs_bind h₂
      (BankRoutine.runs_bind h₃ (BankRoutine.runs_bind h₄ h₅)))
  refine ⟨2 + (2 * (r₁ .field + a + 1) + (4 * a + 2) + (2 +
    (2 * (r₃ .field + k + 1) + (4 * k + 2) + 2))), ?_, ?_⟩
  · change _ ≤ 20 * (l.length + 1)
    have hh : r .field < l.length := hfield
    simp only [r₁, r₃, r₂, Function.update_of_ne (by decide : InterpReg.field ≠ .scan),
      Function.update_self]
    omega
  · simpa [l, d, k, a, q₄, q₃, q₂, q₁, suffix, logData_cons, logRow_eq, logLead,
      List.append_assoc] using hrun

private theorem BankRoutine.runs_unique {A I X : Type} [DecidableEq I]
    {p : BankRoutine A I X} {m n : ℕ} {r v w : I → ℕ} {l a b : List A} {x y : X}
    (hx : p.Runs m r l x v a) (hy : p.Runs n r l y w b) :
    x = y ∧ v = w ∧ a = b := by
  have h := bank_unit_terminal hx hy (by exact id) (by exact id)
  exact ⟨Sum.inl.inj (congrArg BankConfig.label h),
    congrArg BankConfig.regs h, congrArg BankConfig.data h⟩

private theorem logRead_sound (pop : Bool) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ) {t : InterpReg → ℕ} {w : List InterpCell} {n : ℕ} {found : Bool}
    (hr : LogCursor (pre ++ logData L ++ .boundary :: post).length pre.length r)
    (h : (logRead pop).Runs n r (pre ++ logData L ++ .boundary :: post) found t w) :
    w = pre ++ logData (if pop then (L.scan (r .key)).2 else L) ++ .boundary :: post ∧
      (if found then some (t .value) else none) = (L.decode (r .key)).head? ∧
      t .key = r .key := by
  obtain ⟨m, _, result, u, hu, hs, _, _, hk, _, _⟩ := logRead_runs pop L pre post r hr
  obtain ⟨rfl, rfl, hw⟩ := BankRoutine.runs_unique h hu
  exact ⟨hw, hs.trans (StackLog.scan_spec (r .key) L).1, hk⟩

private theorem logData_length (L : StackLog) : (logData L).length = L.width := by
  simp [logData, L.tape_length]

private theorem logData_records_le (L : StackLog) : L.length ≤ (logData L).length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd : 1 ≤ d.width := by simp [StackRecord.width]
    rw [logData_cons, List.length_append, logRow_length, List.length_cons]
    omega

private theorem logPush_sound (L : StackLog) (pre post : List InterpCell) (r : InterpReg → ℕ)
    {n : ℕ} {t : InterpReg → ℕ} {w : List InterpCell} :
    let d : StackRecord := ⟨r .key, r .value, true⟩
    let l := pre ++ List.replicate d.width .blank ++ (logData L ++ .boundary :: post)
    r .zero = 0 → r .scan = pre.length + d.width → r .field < l.length →
    logPush.Runs n r l () t w →
    t = Function.update (Function.update r .scan pre.length) .field 0 ∧
      w = pre ++ logData (d :: L) ++ .boundary :: post := by
  intro d l hz hs hf h
  obtain ⟨m, _, hm⟩ := logPush_runs L pre post r hz hs hf
  exact (BankRoutine.runs_unique h hm).2

private def logBank (cap : ℕ) (L : StackLog) (pre post : List InterpCell) : List InterpCell :=
  (pre ++ List.replicate (cap - L.width) .blank) ++ logData L ++ .boundary :: post

private theorem logBank_length (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (h : L.width ≤ cap) : (logBank cap L pre post).length = pre.length + cap + 1 + post.length := by
  simp [logBank, logData_length]
  omega

private theorem logPush_bank (cap : ℕ) (L : StackLog) (pre post : List InterpCell) (r : InterpReg → ℕ)
    (hz : r .zero = 0) (hs : r .scan = pre.length + (cap - L.width))
    (hf : r .field < (logBank cap L pre post).length) :
    let d : StackRecord := ⟨r .key, r .value, true⟩
    L.width + d.width ≤ cap →
    ∃ n ≤ 20 * ((logBank cap L pre post).length + 1),
      logPush.Runs n r (logBank cap L pre post) ()
        (Function.update (Function.update r .scan (pre.length + (cap - StackLog.width (d :: L)))) .field 0)
        (logBank cap (d :: L) pre post) := by
  intro d hfitting
  let before := pre ++ List.replicate (cap - StackLog.width (d :: L)) InterpCell.blank
  have hw : StackLog.width (d :: L) = L.width + d.width := by
    simp [StackLog.width, Nat.add_comm]
  have hgap : cap - L.width = (cap - StackLog.width (d :: L)) + d.width := by omega
  have he : before ++ List.replicate d.width .blank ++ (logData L ++ .boundary :: post) =
      logBank cap L pre post := by
    simp only [before, logBank, hgap, List.replicate_add, List.append_assoc]
  have hb : before.length = pre.length + (cap - StackLog.width (d :: L)) := by simp [before]
  have hscan : r .scan = before.length + d.width := by rw [hs, hb, hgap, Nat.add_assoc]
  obtain ⟨n, hn, hp⟩ := logPush_runs L before post r hz hscan (by rw [he]; exact hf)
  rw [he] at hn hp
  exact ⟨n, hn, by simpa only [logBank, before, List.length_append, List.length_replicate] using hp⟩

private theorem logRead_bank (pop : Bool) (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ)
    (hr : LogCursor (logBank cap L pre post).length (pre.length + (cap - L.width)) r) :
    let l := logBank cap L pre post
    let result := L.scan (r .key)
    ∃ n ≤ 20 * (l.length + 1) * (l.length + 1), ∃ (found : Bool) (t : InterpReg → ℕ),
      (logRead pop).Runs n r l found t (logBank cap (if pop then result.2 else L) pre post) ∧
      (if found then some (t .value) else none) = (L.decode (r .key)).head? ∧
      LogCursor l.length (t .scan) t ∧ t .scan < l.length ∧ t .key = r .key ∧ LogPreserves r t ∧
      (found = true → l.set (t .record) (.record .erased) =
        logBank cap result.2 pre post) := by
  let before := pre ++ List.replicate (cap - L.width) InterpCell.blank
  have hc : LogCursor (logBank cap L pre post).length before.length r := by
    simpa only [before, List.length_append, List.length_replicate] using hr
  obtain ⟨n, hn, found, t, hrun, hout, ht, hts, hk, hstable, herase⟩ := logRead_runs pop L before post r hc
  obtain ⟨hhead, _, hw⟩ := StackLog.scan_spec (r .key) L
  refine ⟨n, hn.trans ?_, found, t, ?_, hout.trans hhead, ht, hts, hk, hstable, ?_⟩
  · have hle : (logData L).length ≤ (logBank cap L pre post).length := by
      simp [logBank]
      omega
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ((logData_records_le L).trans hle) 1)
  · cases pop <;> simpa [logBank, before, hw] using hrun
  · intro hf
    simpa [logBank, before, hw] using herase hf

private def InterpFit (n : ℕ) (r : InterpReg → ℕ) : Prop :=
  r .zero = 0 ∧ ∀ i, r i < n

private theorem InterpFit.update {n : ℕ} {r : InterpReg → ℕ} {i : InterpReg} {v : ℕ}
    (h : InterpFit n r) (hi : i ≠ .zero) (hv : v < n) :
    InterpFit n (Function.update r i v) := by
  refine ⟨by simpa only [Function.update_of_ne (Ne.symm hi)] using h.1, ?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne e] using h.2 j

private theorem InterpFit.of_logCursor {n : ℕ} {r t : InterpReg → ℕ}
    (hr : InterpFit n r) (ht : LogCursor n (t .scan) t) (hscan : t .scan < n)
    (hp : LogPreserves r t) : InterpFit n t := by
  refine ⟨ht.zero, ?_⟩
  intro j
  by_cases h₁ : j = .record
  · simpa [h₁] using ht.record_lt
  by_cases h₂ : j = .scan
  · simpa [h₂] using hscan
  by_cases h₃ : j = .field
  · simpa [h₃] using ht.field_lt
  by_cases h₄ : j = .value
  · simpa [h₄] using ht.value_lt
  · simpa only [hp j h₁ h₂ h₃ h₄] using hr.2 j

private def logFind : InterpRoutine Bool :=
  (copyRegister .zero .root .scan).bind fun _ => logRead false

private theorem logFind_runs (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ) :
    let l := logBank cap L pre post
    let hit := L.scan (r .key)
    InterpFit l.length r →
    r .root = pre.length + (cap - L.width) →
    ∃ n ≤ 25 * (l.length + 1) * (l.length + 1), ∃ found t,
      logFind.Runs n r l found t l ∧
      (if found then some (t .value) else none) = hit.1 ∧
      LogCursor l.length (t .scan) t ∧ t .scan < l.length ∧ LogPreserves r t ∧
      (found = true → l.set (t .record) (.record .erased) = logBank cap hit.2 pre post) := by
  intro l hit hr hroot
  let s := Function.update r .scan (r .root)
  have hc := copyRegister_runs (zero := InterpReg.zero) (src := .root) (dst := .scan)
    (by decide) (by decide) r l hr.1 (hr.2 _) (hr.2 _)
  have hs : InterpFit l.length s := hr.update (by decide) (hr.2 _)
  have hskey : s .key = r .key := rfl
  have hscan : s .scan = pre.length + (cap - L.width) := by simp [s, hroot]
  have hcu : LogCursor l.length (pre.length + (cap - L.width)) s :=
    ⟨hs.1, hscan, hs.2 _, hs.2 _, hs.2 _⟩
  obtain ⟨n, hn, found, t, hrun, hout, ht, hts, _, hstable, herase⟩ :=
    logRead_bank false cap L pre post s hcu
  rw [hskey] at hout herase
  refine ⟨_, ?_, found, t, BankRoutine.runs_bind hc hrun, ?_, ht, hts, ?_, herase⟩
  · have hc : 2 * (r .scan + r .root + 1) ≤ 5 * (l.length + 1) := by
      have := hr.2 .scan
      have := hr.2 .root
      omega
    refine (Nat.add_le_add hc hn).trans ?_
    have hm := Nat.le_mul_of_pos_right (5 * (l.length + 1)) (by omega : 0 < l.length + 1)
    change _ ≤ 25 * (l.length + 1) * (l.length + 1)
    nlinarith only [hm]
  · exact hout.trans (StackLog.scan_spec (r .key) L).1.symm
  · intro j hj₁ hj₂ hj₃ hj₄
    simpa only [s, Function.update_of_ne hj₂] using hstable j hj₁ hj₂ hj₃ hj₄

private def readConfirm (present pop found : Bool) : InterpRoutine Bool :=
  if present && found then
    (BankRoutine.eqAt .value .expected).bind fun same =>
      if same && pop then BankRoutine.writeAt .record (.record .erased) true
      else BankRoutine.returnAt .zero same
  else BankRoutine.returnAt .zero (!present && !found)

private def logCheckedRead (present pop : Bool) : InterpRoutine Bool :=
  logFind.bind (readConfirm present pop)

private theorem readConfirm_runs (present pop found : Bool) (r : InterpReg → ℕ)
    (l : List InterpCell) (hr : LogCursor l.length (r .scan) r) :
    let got := if found then some (r .value) else none
    let expect := if present then some (r .expected) else none
    let ok := decide (got = expect)
    ∃ n ≤ 2, (readConfirm present pop found).Runs n r l ok r
      (if present && ok && pop then l.set (r .record) (.record .erased) else l) := by
  intro got expect ok
  have hz : r .zero < l.length := by rw [hr.zero]; have := hr.value_lt; omega
  cases present <;> cases found
  · exact ⟨1, by decide, by
      simpa [readConfirm, ok, got, expect] using
        (BankRoutine.runs_returnAt InterpReg.zero true (r := r) (l := l) hz)⟩
  · exact ⟨1, by decide, by
      simpa [readConfirm, ok, got, expect] using
        (BankRoutine.runs_returnAt InterpReg.zero false (r := r) (l := l) hz)⟩
  · exact ⟨1, by decide, by
      simpa [readConfirm, ok, got, expect] using
        (BankRoutine.runs_returnAt InterpReg.zero false (r := r) (l := l) hz)⟩
  · have he := BankRoutine.runs_eqAt .value .expected (r := r)
        ((min_le_left _ _).trans_lt hr.value_lt)
    have hs : ok = decide (r .value = r .expected) := by simp [ok, got, expect]
    rw [← hs] at he
    refine ⟨2, le_rfl, ?_⟩
    have h : (if ok && pop then BankRoutine.writeAt .record (.record .erased) true
        else BankRoutine.returnAt .zero ok).Runs 1 r l ok r
        (if ok && pop then l.set (r .record) (.record .erased) else l) := by
      cases hb : ok && pop
      · simpa only [hb, Bool.false_eq_true, if_false] using
          BankRoutine.runs_returnAt InterpReg.zero ok (r := r) (l := l) hz
      · have hk : ok = true := (Bool.and_eq_true_iff.mp hb).1
        simpa only [hb, if_true, hk] using BankRoutine.runs_writeAt InterpReg.record
          (InterpCell.record .erased) true (r := r) (l := l) hr.record_lt
    have hb := BankRoutine.runs_bind (q := fun same =>
      if same && pop then BankRoutine.writeAt InterpReg.record (.record .erased) true
      else BankRoutine.returnAt .zero same) he h
    simpa only [readConfirm, Bool.true_and, if_true] using hb

private theorem logCheckedRead_runs (present pop : Bool) (cap : ℕ) (L : StackLog)
    (pre post : List InterpCell) (r : InterpReg → ℕ) :
    let l := logBank cap L pre post
    let hit := L.scan (r .key)
    let expect := if present then some (r .expected) else none
    let ok := decide (hit.1 = expect)
    InterpFit l.length r →
    r .root = pre.length + (cap - L.width) →
    ∃ n ≤ 27 * (l.length + 1) * (l.length + 1), ∃ t,
      (logCheckedRead present pop).Runs n r l ok t
        (if ok && pop then logBank cap hit.2 pre post else l) ∧
      LogCursor l.length (t .scan) t ∧ t .scan < l.length ∧ LogPreserves r t := by
  intro l hit expect ok hr hroot
  obtain ⟨n, hn, found, t, hfind, hgot, ht, hts, hkeep, hedit⟩ := logFind_runs cap L pre post r hr hroot
  have hex : t .expected = r .expected := hkeep _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m, hm, hc⟩ := readConfirm_runs present pop found t l ht
  change (readConfirm present pop found).Runs m t l
    (decide ((if found then some (t .value) else none) =
      (if present then some (t .expected) else none))) t _ at hc
  rw [hgot, hex] at hc
  change (readConfirm present pop found).Runs m t l ok t _ at hc
  have he :
      (if present && ok && pop then l.set (t .record) (.record .erased) else l) =
      (if ok && pop then logBank cap hit.2 pre post else l) := by
    rw [Bool.and_assoc]
    by_cases h : (ok && pop) = true
    · simp only [h, Bool.and_true, if_true]
      have hok : ok = true := (Bool.and_eq_true_iff.mp h).1
      have hpop : pop = true := (Bool.and_eq_true_iff.mp h).2
      have hh : hit.1 = expect := of_decide_eq_true hok
      cases present
      · have hn : (L.scan (r .key)).1 = none := hh
        have hw := StackLog.scan_tape (r .key) L
        rw [hn] at hw
        simpa only [h, hok, hpop, Bool.false_and, Bool.false_eq_true, if_false, if_true,
          l, hit, hw]
      · have hf : found = true := by
          cases found
          · simpa [hit, expect, hh] using hgot
          · rfl
        simpa only [if_true] using hedit hf
    · have hn : ¬(present && (ok && pop)) = true :=
        fun he => h (Bool.and_eq_true_iff.mp he).2
      rw [if_neg h, if_neg hn]
  rw [he] at hc
  refine ⟨n + m, ?_, t, BankRoutine.runs_bind hfind hc, ht, hts, hkeep⟩
  change n + m ≤ 27 * (l.length + 1) * (l.length + 1)
  have hp : 2 ≤ 2 * (l.length + 1) * (l.length + 1) :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  nlinarith only [hn, hm, hp]

private theorem logCheckedRead_sound (present pop : Bool) (cap : ℕ) (L : StackLog)
    (pre post : List InterpCell) (r : InterpReg → ℕ) {n : ℕ} {ok : Bool}
    {t : InterpReg → ℕ} {w : List InterpCell}
    (hr : InterpFit (logBank cap L pre post).length r)
    (hroot : r .root = pre.length + (cap - L.width))
    (h : (logCheckedRead present pop).Runs n r (logBank cap L pre post) ok t w) :
    (ok = true ↔ (L.scan (r .key)).1 = if present then some (r .expected) else none) ∧
    w = logBank cap (if ok && pop then (L.scan (r .key)).2 else L) pre post := by
  obtain ⟨m, _, u, hu, _, _, _⟩ := logCheckedRead_runs present pop cap L pre post r hr hroot
  obtain ⟨hok, _, hw⟩ := BankRoutine.runs_unique h hu
  refine ⟨by rw [hok]; exact decide_eq_true_iff, ?_⟩
  rw [hok]
  rw [hw]
  by_cases he : (decide ((L.scan (r .key)).1 =
      if present then some (r .expected) else none) && pop) = true <;> simp only [he, if_true, if_false, Bool.false_eq_true]

private def bankUnary (n : ℕ) : List InterpCell :=
  List.replicate n (.record .tick) ++ [.record .separator]

private def bankFields (p : List (InterpReg × ℕ)) : List InterpCell :=
  p.flatMap (fun kv => bankUnary kv.2)

private def assignFields (r : InterpReg → ℕ) (p : List (InterpReg × ℕ)) : InterpReg → ℕ :=
  p.foldl (fun s kv => Function.update s kv.1 kv.2) r

private def readBankFields (addr : InterpReg) : List InterpReg → InterpRoutine Unit
  | [] => BankRoutine.returnAt .zero ()
  | i :: is => (readDelimited logMark .zero addr i).bind fun _ => readBankFields addr is

private theorem assignFields_update (r : InterpReg → ℕ) (p : List (InterpReg × ℕ))
    (i : InterpReg) (v : ℕ) (h : ∀ kv ∈ p, kv.1 ≠ i) :
    assignFields (Function.update r i v) p = Function.update (assignFields r p) i v := by
  induction p generalizing r with
  | nil => rfl
  | cons a as ih =>
    change assignFields (Function.update (Function.update r i v) a.1 a.2) as =
      Function.update (assignFields (Function.update r a.1 a.2) as) i v
    rw [Function.update_comm (Ne.symm (h a (by simp)))]
    exact ih _ (fun kv hk => h kv (by simp [hk]))

private theorem readBankFields_runs (addr : InterpReg) (p : List (InterpReg × ℕ))
    (pre post : List InterpCell) (r : InterpReg → ℕ)
    (ha : addr ≠ .zero) (hp : ∀ kv ∈ p, kv.1 ≠ addr ∧ kv.1 ≠ .zero)
    (post_ne : post ≠ []) :
    let l := pre ++ bankFields p ++ post
    let t := Function.update (assignFields r p) addr (pre.length + (bankFields p).length)
    InterpFit l.length r → r addr = pre.length →
    ∃ n ≤ p.length * (6 * (l.length + 1)) + 1,
      (readBankFields addr (p.map Prod.fst)).Runs n r l () t l ∧ InterpFit l.length t := by
  induction p generalizing pre r with
  | nil =>
    intro l t hf haddr
    have ht : t = r := by
      change Function.update r addr (pre.length + 0) = r
      rw [Nat.add_zero, ← haddr, Function.update_eq_self]
    rw [ht]
    refine ⟨1, by simp, ?_, hf⟩
    exact BankRoutine.runs_returnAt InterpReg.zero () (r := r) (l := l) (hf.2 _)
  | cons kv p ih =>
    obtain ⟨i, v⟩ := kv
    intro l t hr haddr
    let next := pre ++ bankUnary v
    let suffix := bankFields p ++ post
    have hshape : pre ++ List.replicate v (.record .tick) ++ .record .separator :: suffix = l := by
      simp [l, suffix, bankFields, bankUnary, List.append_assoc]
    have hnext : next.length = pre.length + v + 1 := by simp [next, bankUnary, Nat.add_assoc]
    have he : next ++ bankFields p ++ post = l := by
      simp [next, l, bankFields, List.append_assoc]
    have hn : 0 < post.length := List.length_pos_iff.mpr post_ne
    have hlt : next.length < l.length := by
      rw [← he]
      simp only [List.length_append]
      omega
    have hv : v < l.length := by omega
    have hi := hp (i, v) (by simp)
    let s := Function.update (Function.update r addr next.length) i v
    have hs := readDelimited_runs logMark .zero addr i (Ne.symm hi.1) (Ne.symm hi.2)
      (.record .tick) (.record .separator) rfl rfl v pre suffix r haddr hr.1
      (by rw [hshape]; exact hr.2 _)
    rw [hshape, ← hnext] at hs
    have hf : InterpFit l.length s := (hr.update ha hlt).update hi.2 hv
    have haddr' : s addr = next.length := by
      simp [s, Function.update_of_ne (Ne.symm hi.1)]
    obtain ⟨m, hm, ht, htfit⟩ := ih next s
      (fun kv hk => hp kv (by simp [hk])) (by rw [he]; exact hf) haddr'
    rw [he] at hm ht htfit
    have reg_eq : Function.update (assignFields s p) addr (next.length + (bankFields p).length) = t := by
      dsimp only [s, t, assignFields, List.foldl_cons]
      rw [Function.update_comm (Ne.symm hi.1)]
      change Function.update (assignFields (Function.update (Function.update r i v) addr next.length) p)
        addr (next.length + (bankFields p).length) =
        Function.update (assignFields (Function.update r i v) p)
          addr (pre.length + (bankFields ((i, v) :: p)).length)
      rw [assignFields_update _ _ _ _ (fun kv hk => (hp kv (by simp [hk])).1),
        Function.update_idem]
      congr 1
      simp [next, bankFields, Nat.add_assoc]
    rw [reg_eq] at ht htfit
    refine ⟨_, ?_, BankRoutine.runs_bind hs ht, htfit⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    have := hr.2 i
    omega

private abbrev RowArg := ℕ × TableOp ℕ ℕ ℕ

private def RowArg.kind : RowArg → RowKind
  | (_, .jump _) => .jump
  | (_, .push _ _ _) => .push
  | (_, .read _ pop a _) => .look pop a.isSome

private def RowArg.fields : RowArg → List (InterpReg × ℕ)
  | (q, .jump p) => [(.source, q), (.target, p), (.key, 0), (.expected, 0)]
  | (q, .push k a p) => [(.source, q), (.target, p), (.key, k), (.expected, a)]
  | (q, .read k _ a p) => [(.source, q), (.target, p), (.key, k), (.expected, a.getD 0)]

private def RowArg.tape (op : RowArg) : List InterpCell :=
  .instruction op.kind :: bankFields op.fields

private def readRowFields : InterpRoutine Unit :=
  (BankRoutine.advance .row).bind fun _ => readBankFields .row [.source, .target, .key, .expected]

private theorem readRowFields_runs (op : RowArg) (pre post : List InterpCell) (r : InterpReg → ℕ)
    (hpost : post ≠ []) :
    let l := pre ++ op.tape ++ post
    let t := Function.update (assignFields r op.fields) .row (pre.length + op.tape.length)
    InterpFit l.length r → r .row = pre.length →
    ∃ n ≤ 25 * (l.length + 1), readRowFields.Runs n r l () t l ∧ InterpFit l.length t := by
  intro l t hr hrow
  let lead := pre ++ [InterpCell.instruction op.kind]
  have hshape : lead ++ bankFields op.fields ++ post = l := by
    simp [lead, l, RowArg.tape, List.append_assoc]
  let s := Function.update r .row lead.length
  have hlead : lead.length = pre.length + 1 := by simp [lead]
  have hlen : lead.length < l.length := by
    rw [← hshape]
    have := List.length_pos_iff.mpr hpost
    simp only [List.length_append]
    omega
  have ha := BankRoutine.runs_advance InterpReg.row (r := r) (l := l) (hr.2 _)
  rw [hrow, ← hlead] at ha
  have hfields : op.fields.map Prod.fst = [.source, .target, .key, .expected] := by
    rcases op with ⟨_, op⟩
    cases op <;> rfl
  have hne : ∀ kv ∈ op.fields, kv.1 ≠ .row ∧ kv.1 ≠ .zero := by
    rcases op with ⟨_, op⟩
    cases op <;> simp [RowArg.fields]
  obtain ⟨n, hn, hg, hf⟩ := readBankFields_runs .row op.fields lead post s
    (by decide) hne hpost (by rw [hshape]; exact hr.update (by decide) hlen) (by simp [s])
  rw [hshape, hfields] at hg
  rw [hshape] at hn hf
  have he : Function.update (assignFields s op.fields) .row
      (lead.length + (bankFields op.fields).length) = t := by
    dsimp only [s, t]
    rw [assignFields_update _ _ _ _ (fun kv hk => (hne kv hk).1), Function.update_idem]
    congr 1
    simp [RowArg.tape, hlead, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [he] at hg hf
  have hfour : op.fields.length = 4 := by
    simpa only [List.length_map, List.length_cons, List.length_nil] using congrArg List.length hfields
  refine ⟨1 + n, ?_, BankRoutine.runs_bind ha hg, hf⟩
  rw [hfour] at hn
  omega

private abbrev BankScriptLabels {A I Q M : Type} (p : Q → M → BankRoutine A I Q) :=
  Q ⊕ (Σ q : Q, Σ m : M, (p q m).L)

private def BankScript.embed {A I Q M : Type} {p : Q → M → BankRoutine A I Q}
    (q : Q) (m : M) : Q ⊕ (p q m).L → BankScriptLabels p
  | .inl x => .inl x
  | .inr k => .inr ⟨q, m, k⟩

private def BankScript.ops {A I Q M : Type} (p : Q → M → BankRoutine A I Q) (zero : I) :
    BankScriptLabels p → M → BankOp A I (BankScriptLabels p)
  | .inl q, m => .data zero fun a => (.inr ⟨q, m, (p q m).entry⟩, a)
  | .inr ⟨q, m, k⟩, _ => ((p q m).code k).map (BankScript.embed q m)

private def BankScript.enabled {A I Q M : Type} {p : Q → M → BankRoutine A I Q}
    (valid : Q → M → Prop) : BankScriptLabels p → M → Prop
  | .inl q, m => valid q m
  | .inr _, _ => True

private def BankScript.calls {A I Q M : Type} [DecidableEq I]
    (p : Q → M → BankRoutine A I Q) (zero : I) (valid : Q → M → Prop) :
    BankConfig A I Q → BankConfig A I Q → Prop :=
  fun u v => ∃ m, valid u.label m ∧ u.regs zero < u.data.length ∧
    ∃ n, (p u.label m).Runs n u.regs u.data v.label v.regs v.data

private def BankScript.ready {A I Q M : Type} {p : Q → M → BankRoutine A I Q}
    (u : BankConfig A I Q) : BankConfig A I (BankScriptLabels p) :=
  u.map Sum.inl

private theorem BankScript.call_complete {A I Q M : Type} [DecidableEq I]
    {p : Q → M → BankRoutine A I Q} {zero : I} {valid : Q → M → Prop}
    {q x : Q} {m : M} {n : ℕ} {r t : I → ℕ} {l w : List A}
    (hm : valid q m) (hz : r zero < l.length) (h : (p q m).Runs n r l x t w) :
    Path (BankStep (BankScript.ops p zero) (BankScript.enabled valid))
      ⟨.inl q, r, l⟩ (1 + n) ⟨.inl x, t, w⟩ := by
  let s := BankScript.embed (p := p) q m
  have h₁ : BankStep (BankScript.ops p zero) (BankScript.enabled valid)
      ⟨.inl q, r, l⟩ ⟨.inr ⟨q, m, (p q m).entry⟩, r, l⟩ := by
    refine ⟨m, hm, ?_⟩
    exact bank_read_register r l zero (fun _ : A => (Sum.inr ⟨q, m, (p q m).entry⟩ : BankScriptLabels p))
      l[r zero] (List.getElem?_eq_some_iff.mpr ⟨hz, rfl⟩)
  have h₂ := bank_path_map (ops' := BankScript.ops p zero) (enabled' := BankScript.enabled valid)
    s (fun _ : Unit => m)
    (by intro j b hj; cases j <;> first | exact False.elim hj | rfl)
    (by intro j b hj; cases j <;> first | exact False.elim hj | trivial) h
  exact (Path.single h₁).trans h₂

private inductive BankScript.View {A I Q M : Type} [DecidableEq I]
    (p : Q → M → BankRoutine A I Q) (zero : I) (valid : Q → M → Prop)
    (init : BankConfig A I Q) : BankConfig A I (BankScriptLabels p) → Prop
  | ready (u : BankConfig A I Q)
      (h : Relation.ReflTransGen (BankScript.calls p zero valid) init u) :
      BankScript.View p zero valid init (BankScript.ready u)
  | active (u : BankConfig A I Q) (m : M) (k : (p u.label m).L)
      {n : ℕ} {r : I → ℕ} {l : List A}
      (h : Relation.ReflTransGen (BankScript.calls p zero valid) init u)
      (hm : valid u.label m) (hz : u.regs zero < u.data.length)
      (hr : Path (BankStep (p u.label m).ops BankRoutine.enabled)
        ⟨.inr (p u.label m).entry, u.regs, u.data⟩ n ⟨.inr k, r, l⟩) :
      BankScript.View p zero valid init ⟨.inr ⟨u.label, m, k⟩, r, l⟩

private theorem BankScript.view_step {A I Q M : Type} [DecidableEq I]
    {p : Q → M → BankRoutine A I Q} {zero : I} {valid : Q → M → Prop}
    {init : BankConfig A I Q} {u v : BankConfig A I (BankScriptLabels p)}
    (hu : BankScript.View p zero valid init u)
    (hv : BankStep (BankScript.ops p zero) (BankScript.enabled valid) u v) :
    BankScript.View p zero valid init v := by
  cases hu with
  | ready u h =>
    obtain ⟨m, hm, he⟩ := hv
    change valid u.label m at hm
    change (BankOp.data zero (fun a : A => (.inr ⟨u.label, m, (p u.label m).entry⟩, a))).run
      u.regs u.data = some v at he
    cases ha : u.data[u.regs zero]? with
    | none => simp [BankOp.run, ha] at he
    | some a =>
      obtain ⟨hz, _⟩ := List.getElem?_eq_some_iff.mp ha
      have he' := bank_read_register u.regs u.data zero
        (fun _ : A => (Sum.inr ⟨u.label, m, (p u.label m).entry⟩ : BankScriptLabels p)) a ha
      rw [he'] at he
      cases he
      exact .active u m _ h hm hz .nil
  | active u m k h hm hz hr =>
    obtain ⟨_, _, he⟩ := hv
    change (((p u.label m).code k).map (BankScript.embed u.label m)).run _ _ = some v at he
    rw [BankOp.run_map] at he
    cases hop : ((p u.label m).code k).run _ _ with
    | none => rw [hop] at he; contradiction
    | some z =>
      rw [hop, Option.map_some] at he
      have hv := Option.some.inj he
      subst v
      have ht : BankStep (p u.label m).ops BankRoutine.enabled ⟨.inr k, _, _⟩ z :=
        ⟨(), trivial, hop⟩
      obtain ⟨q, r, l⟩ := z
      cases q with
      | inl x =>
        exact .ready ⟨x, r, l⟩ (h.tail ⟨m, hm, hz, _, hr.snoc ht⟩)
      | inr j => exact .active u m j h hm hz (hr.snoc ht)

private theorem BankScript.path_sound {A I Q M : Type} [DecidableEq I]
    {p : Q → M → BankRoutine A I Q} {zero : I} {valid : Q → M → Prop}
    {init d : BankConfig A I Q} {n : ℕ}
    (h : Path (BankStep (BankScript.ops p zero) (BankScript.enabled valid))
      (BankScript.ready init) n (BankScript.ready d)) :
    Relation.ReflTransGen (BankScript.calls p zero valid) init d := by
  have aux {n v}
      (hp : Path (BankStep (BankScript.ops p zero) (BankScript.enabled valid))
        (BankScript.ready init) n v) : BankScript.View p zero valid init v := by
    induction hp with
    | nil => exact .ready init .refl
    | snoc _ hs ih => exact BankScript.view_step ih hs
  cases d
  have hv := aux h
  dsimp only [BankScript.ready, BankConfig.map] at hv
  cases hv with
  | ready u hh =>
    cases u
    exact hh

private def retreatBranch (done : Bool) : InterpRoutine (Option Bool) :=
  if done then BankRoutine.returnAt .zero (some true)
  else (BankRoutine.eqAt .scan .low).bind fun atLow =>
    if atLow then BankRoutine.returnAt .zero (some false)
    else (BankRoutine.rewind .scan).bind fun _ =>
      (BankRoutine.rewind .field).bind fun _ => BankRoutine.returnAt .zero none

private def retreatBody : InterpRoutine (Option Bool) :=
  (BankRoutine.eqAt .field .zero).bind retreatBranch

private def retreat : InterpRoutine Bool := retreatBody.loop

private theorem retreat_runs (r : InterpReg → ℕ) (l : List InterpCell)
    (hr : InterpFit l.length r) (hlo : r .low ≤ r .scan) :
    let count := r .field
    let available := r .scan - r .low
    let steps := min count available
    let t := Function.update (Function.update r .scan (r .scan - steps)) .field (count - steps)
    ∃ n ≤ 5 * (count + 1), retreat.Runs n r l (decide (count ≤ available)) t l ∧
      InterpFit l.length t := by
  generalize he : r .field = count
  induction count generalizing r with
  | zero =>
    intro cnt available steps t
    have ht : t = r := by
      change Function.update (Function.update r .scan (r .scan - min 0 available)) .field
        (0 - min 0 available) = r
      rw [Nat.zero_min, Nat.sub_zero, Nat.sub_zero, Function.update_eq_self, ← he,
        Function.update_eq_self]
    have hc := BankRoutine.runs_eqAt InterpReg.field .zero (r := r) (l := l)
      ((min_le_right _ _).trans_lt (hr.2 _))
    rw [he, hr.1] at hc
    have hh : retreatBody.Runs 2 r l (some true) r l := BankRoutine.runs_bind
      (q := retreatBranch) hc (BankRoutine.runs_returnAt InterpReg.zero (some true) (hr.2 _))
    rw [ht]
    exact ⟨2, by omega, by simpa [retreat, available, cnt] using BankRoutine.runs_loop_stop hh, hr⟩
  | succ count ih =>
    intro cnt available steps t
    have hc := BankRoutine.runs_eqAt InterpReg.field .zero (r := r) (l := l)
      ((min_le_right _ _).trans_lt (hr.2 _))
    have hdec : decide (r .field = r .zero) = false := by simp [he, hr.1]
    rw [hdec] at hc
    have hs := BankRoutine.runs_eqAt InterpReg.scan .low (r := r) (l := l)
      ((min_le_right _ _).trans_lt (hr.2 _))
    by_cases hsame : r .scan = r .low
    · rw [show decide (r .scan = r .low) = true from decide_eq_true hsame] at hs
      let next : Bool → InterpRoutine (Option Bool) := fun atLow =>
        if atLow then BankRoutine.returnAt .zero (some false)
        else (BankRoutine.rewind .scan).bind fun _ =>
          (BankRoutine.rewind .field).bind fun _ => BankRoutine.returnAt .zero none
      have hh₀ : (next true).Runs 1 r l (some false) r l :=
        BankRoutine.runs_returnAt InterpReg.zero (some false) (hr.2 _)
      have hh : (retreatBranch false).Runs 2 r l (some false) r l :=
        BankRoutine.runs_bind (q := next) hs hh₀
      have hb : retreatBody.Runs 3 r l (some false) r l :=
        BankRoutine.runs_bind (q := retreatBranch) hc hh
      have ht : t = r := by
        change Function.update (Function.update r .scan (r .scan - min (count + 1) available))
          .field (count + 1 - min (count + 1) available) = r
        rw [show available = 0 by simp [available, hsame], Nat.min_zero,
          Nat.sub_zero, Function.update_eq_self, Nat.sub_zero, ← he, Function.update_eq_self]
      rw [ht]
      exact ⟨3, by omega, by simpa [retreat, available, cnt, hsame] using
        BankRoutine.runs_loop_stop hb, hr⟩
    · let s := Function.update r .scan (r .scan - 1)
      let u := Function.update s .field count
      have hscan : 0 < r .scan := by omega
      have hsr : r .scan - 1 < l.length := (Nat.sub_le ..).trans_lt (hr.2 _)
      have hsf : InterpFit l.length s := hr.update (by decide) hsr
      have huf : InterpFit l.length u := hsf.update (by decide) (by have := hr.2 .field; omega)
      have hulo : u .low ≤ u .scan := by simp [u, s]; omega
      have huc : u .field = count := by simp [u]
      have hsfield : s .field = count + 1 := by simpa [s] using he
      have hd := BankRoutine.runs_rewind InterpReg.scan (r := r) (l := l) hscan (hr.2 _)
      have hd' := BankRoutine.runs_rewind InterpReg.field (r := s) (l := l)
        (by rw [hsfield]; omega) (hsf.2 _)
      have he' : Function.update s .field (s .field - 1) = u := by
        simp [u, hsfield]
      rw [he'] at hd'
      have hg := BankRoutine.runs_returnAt InterpReg.zero (none : Option Bool) (r := u)
        (l := l) (huf.2 _)
      have hi := BankRoutine.runs_bind
        (q := fun _ => BankRoutine.returnAt InterpReg.zero (none : Option Bool)) hd' hg
      have hj := BankRoutine.runs_bind
        (q := fun _ => (BankRoutine.rewind InterpReg.field).bind fun _ =>
          BankRoutine.returnAt .zero (none : Option Bool)) hd hi
      rw [decide_eq_false hsame] at hs
      let next : Bool → InterpRoutine (Option Bool) := fun atLow =>
        if atLow then BankRoutine.returnAt .zero (some false)
        else (BankRoutine.rewind .scan).bind fun _ =>
          (BankRoutine.rewind .field).bind fun _ => BankRoutine.returnAt .zero none
      have hj' : (next false).Runs 3 r l none u l := hj
      have hbranch : (retreatBranch false).Runs 4 r l none u l :=
        BankRoutine.runs_bind (q := next) hs hj' 
      have hb : retreatBody.Runs 5 r l none u l :=
        BankRoutine.runs_bind (q := retreatBranch) hc hbranch
      obtain ⟨m, hm, hmore, hfit⟩ := ih u huf hulo huc
      have hdif : u .scan - u .low = available - 1 := by simp [u, s, available]; omega
      have hmin : steps = 1 + min count (available - 1) := by
        change min (count + 1) available = _
        omega
      have hres : decide (count ≤ u .scan - u .low) = decide (cnt ≤ available) := by
        rw [hdif]
        congr 1
        apply propext
        change count ≤ available - 1 ↔ count + 1 ≤ available
        omega
      have ht : Function.update
          (Function.update u .scan (u .scan - min count (u .scan - u .low))) .field
          (count - min count (u .scan - u .low)) = t := by
        rw [hdif]
        have hpos : u .scan = r .scan - 1 := by simp [u, s]
        rw [hpos]
        change Function.update (Function.update u .scan (r .scan - 1 - min count (available - 1)))
          .field (count - min count (available - 1)) =
          Function.update (Function.update r .scan (r .scan - steps)) .field (cnt - steps)
        rw [hmin]
        funext j
        by_cases h₁ : j = .field
        · subst j
          simp only [Function.update_self]
          change _ = count + 1 - _
          omega
        by_cases h₂ : j = .scan
        · subst j
          simp only [Function.update_of_ne h₁, Function.update_self]
          omega
        · simp only [u, s, Function.update_of_ne h₁, Function.update_of_ne h₂]
      rw [ht, hres] at hmore
      rw [ht] at hfit
      exact ⟨5 + m, by omega, BankRoutine.runs_loop_next hb hmore, hfit⟩

private def retreatCount (i : InterpReg) : InterpRoutine Bool :=
  (copyRegister .zero i .field).bind fun _ => retreat

private def retreatAll : List InterpReg → InterpRoutine Bool
  | [] => BankRoutine.returnAt .zero true
  | i :: is => (retreatCount i).bind fun ok =>
      if ok then retreatAll is else BankRoutine.returnAt .zero false

private theorem retreatAll_runs (is : List InterpReg) (r : InterpReg → ℕ) (l : List InterpCell)
    (hi : ∀ i ∈ is, i ≠ .scan ∧ i ≠ .field)
    (hr : InterpFit l.length r) (hlo : r .low ≤ r .scan) :
    let count := (is.map r).sum
    let available := r .scan - r .low
    ∃ n ≤ is.length * (10 * (l.length + 1)) + 1, ∃ t,
      (retreatAll is).Runs n r l (decide (count ≤ available)) t l ∧
      InterpFit l.length t ∧ t .scan = r .scan - min count available ∧
      (∀ j, j ≠ .scan → j ≠ .field → t j = r j) := by
  induction is generalizing r with
  | nil =>
    exact ⟨1, by simp, r, by
      simpa [retreatAll] using (BankRoutine.runs_returnAt InterpReg.zero true (hr.2 .zero)),
      hr, by simp, fun _ _ _ => rfl⟩
  | cons i is ih =>
    intro count available
    have hi' := hi i (by simp)
    let s := Function.update r .field (r i)
    have hs : InterpFit l.length s := hr.update (by decide) (hr.2 i)
    have hcopy := copyRegister_runs (zero := InterpReg.zero) (src := i) (dst := .field)
      (by decide) hi'.2 r l hr.1 (hr.2 i) (hr.2 _)
    have hlo' : s .low ≤ s .scan := hlo
    obtain ⟨m, hm, hrun, ht⟩ := retreat_runs s l hs hlo'
    let t := Function.update (Function.update s .scan (r .scan - min (r i) available))
      .field (r i - min (r i) available)
    change m ≤ 5 * (r i + 1) at hm
    change retreat.Runs m s l (decide (r i ≤ available)) t l at hrun
    change InterpFit l.length t at ht
    have hcombined : (retreatCount i).Runs (_ + m) r l (decide (r i ≤ available)) t l :=
      BankRoutine.runs_bind (q := fun _ => retreat) hcopy hrun
    have hkeep (j : InterpReg) (ha : j ≠ .scan) (hb : j ≠ .field) : t j = r j := by
      simp only [t, s, Function.update_of_ne ha, Function.update_of_ne hb]
    have hpos : t .scan = r .scan - min (r i) available := rfl
    have hcost : 2 * (r .field + r i + 1) + m ≤ 10 * (l.length + 1) := by
      have := hr.2 i
      have := hr.2 .field
      omega
    have hmap : is.map t = is.map r := by
      apply List.map_congr_left
      intro j hj
      have he := hi j (by simp [hj])
      exact hkeep j he.1 he.2
    have htlo : t .low = r .low := hkeep _ (by decide) (by decide)
    let next : Bool → InterpRoutine Bool := fun ok =>
      if ok then retreatAll is else BankRoutine.returnAt .zero false
    by_cases hf : r i ≤ available
    · rw [decide_eq_true hf] at hcombined
      have hpos' : t .scan = r .scan - r i := by rw [hpos, Nat.min_eq_left hf]
      have hlo'' : t .low ≤ t .scan := by rw [hpos', htlo]; omega
      obtain ⟨k, hk, u, hu, huf, hup, huk⟩ := ih t
        (fun j hj => hi j (by simp [hj])) ht hlo''
      rw [hmap, hpos', htlo] at hu hup
      have hdec : decide ((is.map r).sum ≤ r .scan - r i - r .low) =
          decide (count ≤ available) := by
        congr 1
        apply propext
        change (is.map r).sum ≤ r .scan - r i - r .low ↔ r i + (is.map r).sum ≤ available
        omega
      rw [hdec] at hu
      have hg : (next true).Runs k t l (decide (count ≤ available)) u l := hu
      have hfull : (retreatAll (i :: is)).Runs (2 * (r .field + r i + 1) + m + k)
          r l (decide (count ≤ available)) u l := BankRoutine.runs_bind (q := next) hcombined hg
      refine ⟨_, ?_, u, hfull, huf,
        ?_, fun j ha hb => (huk j ha hb).trans (hkeep j ha hb)⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · rw [hup]
        change r .scan - r i - min (is.map r).sum (r .scan - r i - r .low) =
          r .scan - min (r i + (is.map r).sum) (r .scan - r .low)
        change r i ≤ r .scan - r .low at hf
        simp only [Nat.min_def]
        split <;> split <;> omega
    · rw [decide_eq_false hf] at hcombined
      have htoo : ¬count ≤ available := by
        change ¬r i + (is.map r).sum ≤ available
        omega
      have hg : (next false).Runs 1 t l (decide (count ≤ available)) t l := by
        rw [decide_eq_false htoo]
        exact BankRoutine.runs_returnAt InterpReg.zero false (ht.2 _)
      have hfull : (retreatAll (i :: is)).Runs (2 * (r .field + r i + 1) + m + 1)
          r l (decide (count ≤ available)) t l := BankRoutine.runs_bind (q := next) hcombined hg
      refine ⟨_, ?_, t, hfull, ht, ?_, hkeep⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · rw [hpos, Nat.min_eq_right (by omega : available ≤ r i), Nat.min_eq_right (by omega : available ≤ count)]

private def probePush : InterpRoutine Bool :=
  (copyRegister .zero .root .scan).bind fun _ => retreatAll [.key, .expected, .high]

private theorem probePush_runs (r : InterpReg → ℕ) (l : List InterpCell)
    (hr : InterpFit l.length r) (hlo : r .low ≤ r .root) (hhi : r .high = 3) :
    let width := r .key + r .expected + 3
    ∃ n ≤ 35 * (l.length + 1), ∃ t,
      probePush.Runs n r l (decide (width ≤ r .root - r .low)) t l ∧
      InterpFit l.length t ∧ (∀ j, j ≠ .scan → j ≠ .field → t j = r j) := by
  intro width
  let s := Function.update r .scan (r .root)
  have hc := copyRegister_runs (zero := InterpReg.zero) (src := .root) (dst := .scan)
    (by decide) (by decide) r l hr.1 (hr.2 _) (hr.2 _)
  have hs : InterpFit l.length s := hr.update (by decide) (hr.2 _)
  have hlo' : s .low ≤ s .scan := by simpa [s] using hlo
  obtain ⟨n, hn, t, hh, ht, _, hkeep⟩ := retreatAll_runs [.key, .expected, .high] s l
    (by simp) hs hlo'
  have he : ([.key, .expected, .high].map s).sum = width := by
    simp [s, width, hhi, Nat.add_assoc]
  have hl : s .scan - s .low = r .root - r .low := by simp [s]
  rw [he, hl] at hh
  refine ⟨_, ?_, t, BankRoutine.runs_bind (q := fun _ => retreatAll [.key, .expected, .high]) hc hh,
    ht, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hn
    have := hr.2 .root
    have := hr.2 .scan
    omega
  · intro j hj hfield
    simpa only [s, Function.update_of_ne hj] using hkeep j hj hfield

private structure LogFrame (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ) : Prop where
  fit : InterpFit (logBank cap L pre post).length r
  width : L.width ≤ cap
  root : r .root = pre.length + (cap - L.width)
  low : r .low = pre.length
  high : r .high = 3

private def LogKeeps (r t : InterpReg → ℕ) : Prop :=
  ∀ j, j ≠ .root → j ≠ .scan → j ≠ .record → j ≠ .field → j ≠ .value → t j = r j

private def ProgramReg (j : InterpReg) : Prop :=
  j ∈ [InterpReg.program, .stop, .output, .yes]

private theorem LogKeeps.program {r t : InterpReg → ℕ} (h : LogKeeps r t)
    {j : InterpReg} (hj : ProgramReg j) : t j = r j := by
  cases j <;> simp [ProgramReg] at hj <;> exact h _ (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem LogKeeps.row {r t : InterpReg → ℕ} (h : LogKeeps r t) :
    t .row = r .row := h _ (by decide) (by decide) (by decide) (by decide) (by decide)

private def pushExpected : InterpRoutine Unit :=
  (copyRegister .zero .expected .value).bind fun _ =>
  (copyRegister .zero .root .scan).bind fun _ =>
  logPush.bind fun _ => copyRegister .zero .scan .root

private theorem pushExpected_runs (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ) (hr : LogFrame cap L pre post r) :
    let l := logBank cap L pre post
    let d : StackRecord := ⟨r .key, r .expected, true⟩
    L.width + d.width ≤ cap →
    ∃ n ≤ 33 * (l.length + 1), ∃ t, pushExpected.Runs n r l () t (logBank cap (d :: L) pre post) ∧
      LogFrame cap (d :: L) pre post t ∧ LogKeeps r t := by
  intro l d hroom
  let s := Function.update r .value (r .expected)
  let u := Function.update s .scan (r .root)
  have hs : InterpFit l.length s := hr.fit.update (by decide) (hr.fit.2 _)
  have hu : InterpFit l.length u := hs.update (by decide) (hr.fit.2 _)
  have h₁ := copyRegister_runs (zero := InterpReg.zero) (src := .expected) (dst := .value)
    (by decide) (by decide) r l hr.fit.1 (hr.fit.2 _) (hr.fit.2 _)
  have h₂ := copyRegister_runs (zero := InterpReg.zero) (src := .root) (dst := .scan)
    (by decide) (by decide) s l hs.1 (hs.2 _) (hs.2 _)
  have huScan : u .scan = pre.length + (cap - L.width) := by simp [u, hr.root]
  have huRec : StackRecord.mk (u .key) (u .value) true = d := rfl
  have hw : StackLog.width (d :: L) = L.width + d.width := by
    simp [StackLog.width, Nat.add_comm]
  let pos := pre.length + (cap - StackLog.width (d :: L))
  let v := Function.update (Function.update u .scan pos) .field 0
  let w := logBank cap (d :: L) pre post
  obtain ⟨n, hn, h₃⟩ := logPush_bank cap L pre post u hu.1 huScan (hu.2 _)
    (by rw [huRec]; exact hroom)
  change logPush.Runs n u l () v w at h₃
  have hlen : w.length = l.length := by
    rw [show w = logBank cap (d :: L) pre post from rfl,
      show l = logBank cap L pre post from rfl, logBank_length _ _ _ _ hr.width,
      logBank_length _ _ _ _ (hw ▸ hroom)]
  have hpos : pos < l.length := by
    rw [show l = logBank cap L pre post from rfl, logBank_length _ _ _ _ hr.width]
    dsimp only [pos]
    omega
  have hv : InterpFit w.length v := by
    rw [hlen]
    exact (hu.update (by decide) hpos).update (by decide) (by have := hr.fit.2 .zero; omega)
  have h₄ := copyRegister_runs (zero := InterpReg.zero) (src := .scan) (dst := .root)
    (by decide) (by decide) v w hv.1 (hv.2 _) (hv.2 _)
  have h₃₄ := BankRoutine.runs_bind (q := fun _ => copyRegister InterpReg.zero .scan .root) h₃ h₄
  have h₂₃₄ := BankRoutine.runs_bind (q := fun _ =>
    logPush.bind fun _ => copyRegister InterpReg.zero .scan .root) h₂ h₃₄
  refine ⟨_, ?_, _, BankRoutine.runs_bind (q := fun _ =>
    (copyRegister InterpReg.zero .root .scan).bind fun _ =>
      logPush.bind fun _ => copyRegister .zero .scan .root) h₁ h₂₃₄, ?_, ?_⟩
  · have hcost : n ≤ 20 * (l.length + 1) := hn
    have he : r .expected < l.length := hr.fit.2 .expected
    have hval : r .value < l.length := hr.fit.2 .value
    have := hs.2 .scan
    have := hs.2 .root
    have hv' : InterpFit l.length v := hlen ▸ hv
    have := hv'.2 .scan
    have := hv'.2 .root
    omega
  · exact ⟨hv.update (by decide) (hv.2 .scan), hw ▸ hroom, by simp [v, pos],
      hr.low, hr.high⟩
  · intro j h₁ h₂ _ h₄ h₅
    simp only [v, u, s, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₄, Function.update_of_ne h₅]

private def checkedPushTail (fit : Bool) : InterpRoutine Bool :=
  if fit then pushExpected.bind fun _ => BankRoutine.returnAt .zero true
  else BankRoutine.returnAt .zero false

private def checkedPush : InterpRoutine Bool :=
  probePush.bind checkedPushTail

private theorem checkedPush_runs (cap : ℕ) (L : StackLog) (pre post : List InterpCell)
    (r : InterpReg → ℕ) (hr : LogFrame cap L pre post r) :
    let l := logBank cap L pre post
    let d : StackRecord := ⟨r .key, r .expected, true⟩
    let ok := decide (L.width + d.width ≤ cap)
    let K := if ok then d :: L else L
    ∃ n ≤ 69 * (l.length + 1), ∃ t, checkedPush.Runs n r l ok t (logBank cap K pre post) ∧
      LogFrame cap K pre post t ∧ LogKeeps r t := by
  intro l d ok K
  have hle : r .low ≤ r .root := by rw [hr.low, hr.root]; omega
  obtain ⟨m, hm, s, hs, hfit, hkeep⟩ := probePush_runs r l hr.fit hle hr.high
  have keep (j : InterpReg) (h₁ : j ≠ .scan) (h₂ : j ≠ .field) := hkeep j h₁ h₂
  have hsf : LogFrame cap L pre post s := ⟨hfit, hr.width,
    (keep .root (by decide) (by decide)).trans hr.root,
    (keep .low (by decide) (by decide)).trans hr.low,
    (keep .high (by decide) (by decide)).trans hr.high⟩
  have htag : StackRecord.mk (s .key) (s .expected) true = d := by
    simp only [keep .key (by decide) (by decide), keep .expected (by decide) (by decide), d]
  have hsKeep : LogKeeps r s := fun j _ h₁ _ h₂ _ => keep j h₁ h₂
  have he : decide (r .key + r .expected + 3 ≤ r .root - r .low) = ok := by
    congr 1
    apply propext
    change r .key + r .expected + 3 ≤ r .root - r .low ↔ L.width + d.width ≤ cap
    have := hr.width
    rw [hr.root, hr.low]
    dsimp only [d, StackRecord.width]
    omega
  rw [he] at hs
  by_cases hf : L.width + d.width ≤ cap
  · have hok : ok = true := decide_eq_true hf
    have hK : K = d :: L := by simp [K, hok]
    rw [hok] at hs ⊢
    rw [hK]
    obtain ⟨n, hn, t, ht, htf, htKeep⟩ := pushExpected_runs cap L pre post s hsf (by rwa [htag])
    rw [htag] at ht htf
    have htail : (checkedPushTail true).Runs (n + 1) s l true t (logBank cap (d :: L) pre post) :=
      BankRoutine.runs_bind (q := fun _ => BankRoutine.returnAt InterpReg.zero true) ht
        (BankRoutine.runs_returnAt InterpReg.zero true (htf.fit.2 _))
    have hn' : n ≤ 33 * (l.length + 1) := hn
    exact ⟨m + (n + 1), by omega, t, BankRoutine.runs_bind (q := checkedPushTail) hs htail,
      htf, fun j h₁ h₂ h₃ h₄ h₅ =>
        (htKeep j h₁ h₂ h₃ h₄ h₅).trans (hsKeep j h₁ h₂ h₃ h₄ h₅)⟩
  · have hok : ok = false := decide_eq_false hf
    have hK : K = L := by simp [K, hok]
    rw [hok] at hs ⊢
    rw [hK]
    have htail : (checkedPushTail false).Runs 1 s l false s l :=
      BankRoutine.runs_returnAt InterpReg.zero false (hfit.2 _)
    exact ⟨m + 1, by omega, s, BankRoutine.runs_bind (q := checkedPushTail) hs htail, hsf, hsKeep⟩

private def logEffect : RowKind → InterpRoutine Bool
  | .jump => BankRoutine.returnAt .zero true
  | .push => checkedPush
  | .look pop present => logCheckedRead present pop

private def logEffectResult (cap : ℕ) (L : StackLog) (r : InterpReg → ℕ) :
    RowKind → Bool × StackLog
  | .jump => (true, L)
  | .push =>
    let d : StackRecord := ⟨r .key, r .expected, true⟩
    let ok := decide (L.width + d.width ≤ cap)
    (ok, if ok then d :: L else L)
  | .look pop present =>
    let hit := L.scan (r .key)
    let ok := decide (hit.1 = if present then some (r .expected) else none)
    (ok, if ok && pop then hit.2 else L)

private theorem logEffect_runs (kind : RowKind) (cap : ℕ) (L : StackLog)
    (pre post : List InterpCell) (r : InterpReg → ℕ) (hr : LogFrame cap L pre post r) :
    let l := logBank cap L pre post
    let e := logEffectResult cap L r kind
    ∃ n ≤ 69 * (l.length + 1) * (l.length + 1), ∃ t,
      (logEffect kind).Runs n r l e.1 t (logBank cap e.2 pre post) ∧
      LogFrame cap e.2 pre post t ∧ LogKeeps r t := by
  intro l e
  have hpos : 0 < l.length + 1 := by omega
  cases kind with
  | jump =>
    refine ⟨1, ?_, r, BankRoutine.runs_returnAt InterpReg.zero true (hr.fit.2 _), hr, fun _ _ _ _ _ _ => rfl⟩
    exact le_trans (by omega : 1 ≤ 69 * (l.length + 1))
      (Nat.le_mul_of_pos_right _ hpos)
  | push =>
    obtain ⟨n, hn, t, ht, hf, htarget⟩ := checkedPush_runs cap L pre post r hr
    exact ⟨n, hn.trans (Nat.le_mul_of_pos_right _ hpos), t, ht, hf, htarget⟩
  | look pop present =>
    obtain ⟨n, hn, t, ht, hc, hs, hp⟩ :=
      logCheckedRead_runs present pop cap L pre post r hr.fit hr.root
    let K := e.2
    let hit := L.scan (r .key)
    let ok := decide (hit.1 = if present then some (r .expected) else none)
    have hK : K = if ok && pop then hit.2 else L := rfl
    have hwidth : K.width = L.width := by
      rw [hK]
      split
      · exact (StackLog.scan_spec (r .key) L).2.2
      · rfl
    have hlen : (logBank cap K pre post).length = l.length := by
      rw [logBank_length _ _ _ _ (hwidth.symm ▸ hr.width)]
      exact (logBank_length _ _ _ _ hr.width).symm
    have keep (i : InterpReg) (h₁ : i ≠ .record) (h₂ : i ≠ .scan)
        (h₃ : i ≠ .field) (h₄ : i ≠ .value) : t i = r i := hp i h₁ h₂ h₃ h₄
    have hf : LogFrame cap K pre post t := by
      refine ⟨?_, hwidth.symm ▸ hr.width, ?_, ?_, ?_⟩
      · rw [hlen]
        exact InterpFit.of_logCursor hr.fit hc hs hp
      · rw [hwidth, keep .root (by decide) (by decide) (by decide) (by decide), hr.root]
      · exact (keep .low (by decide) (by decide) (by decide) (by decide)).trans hr.low
      · exact (keep .high (by decide) (by decide) (by decide) (by decide)).trans hr.high
    have hrun : (logEffect (.look pop present)).Runs n r l e.1 t (logBank cap K pre post) := by
      change (logCheckedRead present pop).Runs n r l ok t (logBank cap K pre post)
      change (logCheckedRead present pop).Runs n r l ok t
        (if ok && pop then logBank cap hit.2 pre post else l) at ht
      rw [hK]
      by_cases h : (ok && pop) = true <;>
        simpa only [h, Bool.false_eq_true, if_true, if_false] using ht
    have hbound : 27 * (l.length + 1) * (l.length + 1) ≤
        69 * (l.length + 1) * (l.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact ⟨n, hn.trans hbound, t, hrun, hf,
      fun j _ h₁ h₂ h₃ h₄ => keep j h₂ h₁ h₃ h₄⟩

private def commitRow (ok : Bool) : InterpRoutine Bool :=
  if ok then (copyRegister .zero .target .pc).bind fun _ => BankRoutine.returnAt .zero true
  else BankRoutine.returnAt .zero false

private def dispatchRow (kind : RowKind) : InterpRoutine Bool :=
  (BankRoutine.eqAt .source .pc).bind fun ready =>
    if ready then (logEffect kind).bind commitRow
    else BankRoutine.returnAt .zero false

private theorem commitRow_runs (ok : Bool) (cap : ℕ) (L : StackLog)
    (pre post : List InterpCell) (r : InterpReg → ℕ) (hr : LogFrame cap L pre post r) :
    let l := logBank cap L pre post
    let t := if ok then Function.update r .pc (r .target) else r
    ∃ n ≤ 6 * (l.length + 1), (commitRow ok).Runs n r l ok t l ∧
      LogFrame cap L pre post t := by
  intro l t
  cases ok
  · exact ⟨1, by omega, BankRoutine.runs_returnAt InterpReg.zero false (hr.fit.2 _), hr⟩
  · have ht : InterpFit l.length t := hr.fit.update (by decide) (hr.fit.2 _)
    have hcopy := copyRegister_runs (zero := InterpReg.zero) (src := .target) (dst := .pc)
      (by decide) (by decide) r l hr.fit.1 (hr.fit.2 _) (hr.fit.2 _)
    have h₁ : r .target < l.length := hr.fit.2 _
    have h₂ : r .pc < l.length := hr.fit.2 _
    exact ⟨_, by omega, BankRoutine.runs_bind (q := fun _ => BankRoutine.returnAt InterpReg.zero true)
      hcopy (BankRoutine.runs_returnAt InterpReg.zero true (ht.2 _)),
      ⟨ht, hr.width, hr.root, hr.low, hr.high⟩⟩

private theorem dispatchRow_runs (kind : RowKind) (cap : ℕ) (L : StackLog)
    (pre post : List InterpCell) (r : InterpReg → ℕ) (hr : LogFrame cap L pre post r) :
    let l := logBank cap L pre post
    let e := if r .source = r .pc then logEffectResult cap L r kind else (false, L)
    ∃ n ≤ 76 * (l.length + 1) * (l.length + 1), ∃ t,
      (dispatchRow kind).Runs n r l e.1 t (logBank cap e.2 pre post) ∧
      LogFrame cap e.2 pre post t ∧ (e.1 = true → t .pc = r .target) ∧
      t .row = r .row ∧ (∀ j, ProgramReg j → t j = r j) := by
  intro l e
  have he := BankRoutine.runs_eqAt (A := InterpCell) .source .pc (l := l)
    ((min_le_left _ _).trans_lt (hr.fit.2 _))
  let next : Bool → InterpRoutine Bool := fun ready =>
    if ready then (logEffect kind).bind commitRow else BankRoutine.returnAt .zero false
  have hpos : 0 < l.length + 1 := by omega
  by_cases hq : r .source = r .pc
  · have heq : e = logEffectResult cap L r kind := if_pos hq
    rw [heq]
    rw [decide_eq_true hq] at he
    obtain ⟨n, hn, s, hs, hf, hsKeep⟩ := logEffect_runs kind cap L pre post r hr
    let g := logEffectResult cap L r kind
    let t := if g.1 then Function.update s .pc (s .target) else s
    obtain ⟨m, hm, ht, htf⟩ := commitRow_runs g.1 cap g.2 pre post s hf
    have hlen : (logBank cap g.2 pre post).length = l.length := by
      rw [logBank_length _ _ _ _ hf.width, logBank_length _ _ _ _ hr.width]
    rw [hlen] at hm
    have hseq : (next true).Runs (n + m) r l g.1 t (logBank cap g.2 pre post) :=
      BankRoutine.runs_bind (q := commitRow) hs ht
    refine ⟨1 + (n + m), ?_, t, BankRoutine.runs_bind (q := next) he hseq, htf, ?_, ?_, ?_⟩
    · have hb : 7 * (l.length + 1) ≤ 7 * (l.length + 1) * (l.length + 1) :=
        Nat.le_mul_of_pos_right _ hpos
      change n ≤ 69 * (l.length + 1) * (l.length + 1) at hn
      nlinarith only [hn, hm, hb]
    · intro hok
      change g.1 = true at hok
      have htarget := hsKeep .target (by decide) (by decide) (by decide) (by decide) (by decide)
      simpa [t, hok] using htarget
    · cases h : g.1 <;> simp [t, h, hsKeep.row]
    · intro j hj
      have hpc : j ≠ .pc := by cases j <;> simp_all [ProgramReg]
      cases h : g.1 <;> simp [t, h, Function.update_of_ne hpc, hsKeep.program hj]
  · have heq : e = (false, L) := if_neg hq
    rw [heq]
    rw [decide_eq_false hq] at he
    have hret : (next false).Runs 1 r l false r l :=
      BankRoutine.runs_returnAt InterpReg.zero false (hr.fit.2 _)
    exact ⟨2, le_trans (by omega : 2 ≤ 76 * (l.length + 1))
      (Nat.le_mul_of_pos_right _ hpos), r, BankRoutine.runs_bind (q := next) he hret, hr, by simp, rfl, fun _ _ => rfl⟩

private def selectedRow (mark : InterpCell) : InterpRoutine Bool :=
  match mark with
  | .instruction kind => readRowFields.bind fun _ => dispatchRow kind
  | _ => BankRoutine.returnAt .zero false

private def executeRow : InterpRoutine Bool :=
  (BankRoutine.readAt .row id).bind selectedRow

private theorem executeRow_runs (op : RowArg) (cap : ℕ) (L : StackLog)
    (pre tail before : List InterpCell) (r : InterpReg → ℕ)
    (hr : LogFrame cap L before (pre ++ op.tape ++ tail) r)
    (hrow : r .row = (logBank cap L before pre).length) (htail : tail ≠ []) :
    let post := pre ++ op.tape ++ tail
    let l := logBank cap L before post
    let s := Function.update (assignFields r op.fields) .row
      ((logBank cap L before pre).length + op.tape.length)
    let e := if s .source = s .pc then logEffectResult cap L s op.kind else (false, L)
    ∃ n ≤ 102 * (l.length + 1) * (l.length + 1), ∃ t,
      executeRow.Runs n r l e.1 t (logBank cap e.2 before post) ∧
      LogFrame cap e.2 before post t ∧ (e.1 = true → t .pc = s .target) ∧
      t .row = s .row ∧ (∀ j, ProgramReg j → t j = r j) := by
  intro post l s e
  let lead := logBank cap L before pre
  have hl : lead ++ op.tape ++ tail = l := by
    simp [lead, l, post, logBank, List.append_assoc]
  have hcell : l[r .row]? = some (.instruction op.kind) := by
    rw [hrow, ← hl]
    simp [lead, RowArg.tape, List.append_assoc]
  have hread := BankRoutine.runs_readAt InterpReg.row id (r := r) (l := l) hcell
  obtain ⟨n, hn, ha, hfit⟩ := readRowFields_runs op lead tail r htail
    (by rw [hl]; exact hr.fit) hrow
  rw [hl] at hn ha hfit
  change readRowFields.Runs n r l () s l at ha
  have hstatic : s .root = r .root ∧ s .low = r .low ∧ s .high = r .high := by
    rcases op with ⟨_, o⟩
    cases o <;> exact ⟨rfl, rfl, rfl⟩
  have hf : LogFrame cap L before post s :=
    ⟨hfit, hr.width, hstatic.1.trans hr.root, hstatic.2.1.trans hr.low, hstatic.2.2.trans hr.high⟩
  obtain ⟨m, hm, t, hd, ht, hc, hrowKeep, hkeep⟩ := dispatchRow_runs op.kind cap L before post s hf
  have hseq : (selectedRow (.instruction op.kind)).Runs (n + m) r l e.1 t
      (logBank cap e.2 before post) :=
    BankRoutine.runs_bind (q := fun _ => dispatchRow op.kind) ha hd
  refine ⟨1 + (n + m), ?_, t, BankRoutine.runs_bind (q := selectedRow) hread hseq, ht, hc, hrowKeep, ?_⟩
  · change m ≤ 76 * (l.length + 1) * (l.length + 1) at hm
    have hbound : 26 * (l.length + 1) ≤ 26 * (l.length + 1) * (l.length + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [hn, hm, hbound]
  · intro j hj
    rw [hkeep j hj]
    rcases op with ⟨_, o⟩
    cases j <;> simp [ProgramReg] at hj <;> cases o <;> rfl

private theorem rowEffect_runLog (op : RowArg) (cap : ℕ) (L : StackLog)
    (r : InterpReg → ℕ) (row : ℕ) (hL : L.width ≤ cap) :
    let s := Function.update (assignFields r op.fields) .row row
    let e := if s .source = s .pc then logEffectResult cap L s op.kind else (false, L)
    (if e.1 then some (s .target, e.2) else none) =
      (if op.1 = r .pc then (op.2.runLog L).filter (fun d => decide (d.2.width ≤ cap))
       else none) := by
  intro s e
  rcases op with ⟨q, op⟩
  cases op with
  | jump p =>
    change (if (if q = r .pc then (true, L) else (false, L) : Bool × StackLog).1
      then some (p, (if q = r .pc then (true, L) else (false, L) : Bool × StackLog).2)
      else none) = (if q = r .pc then (some (p, L)).filter (fun d => decide (d.2.width ≤ cap)) else none)
    by_cases h : q = r .pc
    · simp [h, hL, Option.filter]
    · simp [h]
  | push k a p =>
    let d : StackRecord := ⟨k, a, true⟩
    let ok := decide (L.width + d.width ≤ cap)
    let good : Bool × StackLog := (ok, if ok then d :: L else L)
    change (if (if q = r .pc then good else (false, L)).1 then
      some (p, (if q = r .pc then good else (false, L)).2) else none) =
      (if q = r .pc then (some ((p, d :: L) : LogCfg)).filter (fun c => decide (StackLog.width c.2 ≤ cap)) else none)
    by_cases h : q = r .pc
    · simp only [h, if_true, good, ok]
      have hw : StackLog.width (d :: L) = L.width + d.width := by
        simp [StackLog.width, Nat.add_comm]
      by_cases hfit : L.width + d.width ≤ cap <;> simp [hw, hfit, Option.filter]
    · simp [h]
  | read k pop a p =>
    let hit := L.scan k
    let expected := if a.isSome then some (a.getD 0) else none
    let good : Bool × StackLog := (decide (hit.1 = expected),
      if decide (hit.1 = expected) && pop then hit.2 else L)
    change (if (if q = r .pc then good else (false, L)).1 then
      some (p, (if q = r .pc then good else (false, L)).2) else none) =
      (if q = r .pc then ((TableOp.read k pop a p).runLog L).filter
        (fun c => decide (c.2.width ≤ cap)) else none)
    have he : expected = a := by cases a <;> rfl
    have hw : (L.scan k).2.width = L.width := (StackLog.scan_spec k L).2.2
    by_cases h : q = r .pc
    · by_cases hh : (L.scan k).1 = a
      · cases pop <;> simp [h, hh, he, good, hit, TableOp.runLog, Option.filter, hL, hw]
      · simp [h, hh, he, good, hit, TableOp.runLog, Option.filter]
    · simp [h]

private def programTape (rows : List RowArg) : List InterpCell :=
  rows.flatMap RowArg.tape

private theorem programTape_append (xs ys : List RowArg) :
    programTape (xs ++ ys) = programTape xs ++ programTape ys := by
  simp [programTape]

private def programPost (P : BoolTable) (tail : List InterpCell) : List InterpCell :=
  programTape P.program ++ .boundary :: tail

private theorem programPost_split (P : BoolTable) (tail : List InterpCell)
    (pre : List RowArg) (a : RowArg) (post : List RowArg)
    (h : pre ++ a :: post = P.program) :
    programPost P tail = programTape pre ++ a.tape ++ (programTape post ++ .boundary :: tail) := by
  simp [programPost, ← h, programTape, List.append_assoc]

private def RowArg.next (op : RowArg) (cap : ℕ) (c : LogCfg) : Option LogCfg :=
  if op.1 = c.1 then (op.2.runLog c.2).filter (fun d => decide (d.2.width ≤ cap)) else none

private theorem RowArg.next_some {op : RowArg} {cap : ℕ} {c d : LogCfg} :
    op.next cap c = some d ↔ op.1 = c.1 ∧ op.2.runLog c.2 = some d ∧ d.2.width ≤ cap := by
  unfold RowArg.next
  by_cases h : op.1 = c.1
  · simp [h, Option.filter_eq_some_iff]
  · simp [h]

private theorem row_mem_serialized {P : BoolTable} {q : ℕ} {op : TableOp ℕ ℕ ℕ} :
    op ∈ serializedRows P.program q ↔ (q, op) ∈ P.program := by
  simp only [serializedRows, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, a⟩, hm, he⟩
    by_cases h : i = q
    · rw [if_pos h, Option.some.injEq] at he
      change a = op at he
      subst a
      simpa only [h] using hm
    · rw [if_neg h] at he
      contradiction
  · intro hm
    exact ⟨(q, op), hm, by simp⟩

private structure InterpFrame (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (r : InterpReg → ℕ) : Prop where
  log : LogFrame cap c.2 before (programPost P tail) r
  pc : r .pc = c.1
  row : r .row = before.length + cap + 1 + (programTape pre).length
  program : r .program = before.length + cap + 1
  stop : r .stop = P.stop
  output : r .output = P.outputStack
  yes : r .yes = P.yes

private theorem InterpFrame.change {P : BoolTable} {cap : ℕ} {before tail : List InterpCell}
    {c d : LogCfg} {pre post : List RowArg} {r t : InterpReg → ℕ}
    (h : InterpFrame P cap before tail c pre r)
    (hlog : LogFrame cap d.2 before (programPost P tail) t) (hpc : t .pc = d.1)
    (hrow : t .row = before.length + cap + 1 + (programTape post).length)
    (hkeep : ∀ j, ProgramReg j → t j = r j) :
    InterpFrame P cap before tail d post t :=
  ⟨hlog, hpc, hrow, (hkeep .program (by simp [ProgramReg])).trans h.program,
    (hkeep .stop (by simp [ProgramReg])).trans h.stop,
    (hkeep .output (by simp [ProgramReg])).trans h.output,
    (hkeep .yes (by simp [ProgramReg])).trans h.yes⟩

private inductive InterpPhase where
  | running | dead | accepted
  deriving DecidableEq

private instance : Fintype InterpPhase :=
  Fintype.ofList [.running, .dead, .accepted] (by intro q; cases q <;> simp)

private inductive InterpChoice where
  | reset | skip | take | check
  deriving DecidableEq

private instance : Fintype InterpChoice :=
  Fintype.ofList [.reset, .skip, .take, .check] (by intro q; cases q <;> simp)

private def rowSkipResult : InterpCell → InterpRoutine InterpPhase
  | .instruction _ => readRowFields.bind fun _ => BankRoutine.returnAt .zero .running
  | _ => BankRoutine.returnAt .zero .dead

private def interpVerdict (ok : Bool) : InterpRoutine InterpPhase :=
  BankRoutine.returnAt .zero (if ok then .accepted else .dead)

private def interpCheckTail (ok : Bool) : InterpRoutine InterpPhase :=
  if ok then (logEffect (.look false false)).bind interpVerdict else interpVerdict false

private def interpCheckResult : InterpRoutine InterpPhase :=
  (logEffect (.look true true)).bind interpCheckTail

private def interpCheckPC (ok : Bool) : InterpRoutine InterpPhase :=
  if ok then
    (copyRegister .zero .output .key).bind fun _ =>
      (copyRegister .zero .yes .expected).bind fun _ => interpCheckResult
  else interpVerdict false

private def interpCheck : InterpRoutine InterpPhase :=
  (BankRoutine.eqAt .pc .stop).bind interpCheckPC

private def interpTakeResult (ok : Bool) : InterpRoutine InterpPhase :=
  BankRoutine.returnAt .zero (if ok then .running else .dead)

private def interpRoutine : InterpChoice → InterpRoutine InterpPhase
  | .reset => (copyRegister .zero .program .row).bind fun _ => BankRoutine.returnAt .zero .running
  | .skip => (BankRoutine.readAt .row id).bind rowSkipResult
  | .take => executeRow.bind interpTakeResult
  | .check => interpCheck

private def interpValid (q : InterpPhase) (_ : InterpChoice) : Prop := q = .running

private abbrev interpOps := BankScript.ops (fun _ : InterpPhase => interpRoutine) InterpReg.zero
private abbrev interpEnabled := BankScript.enabled (p := fun _ : InterpPhase => interpRoutine) interpValid
private abbrev interpCalls := BankScript.calls (fun _ : InterpPhase => interpRoutine) InterpReg.zero interpValid

private def interpBank (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (r : InterpReg → ℕ) : BankConfig InterpCell InterpReg InterpPhase :=
  ⟨.running, r, logBank cap c.2 before (programPost P tail)⟩

private abbrev interpReady (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (r : InterpReg → ℕ) :=
  BankScript.ready (p := fun _ : InterpPhase => interpRoutine) (interpBank P cap before tail c r)

private def interpSize (P : BoolTable) (cap : ℕ) (before tail : List InterpCell) : ℕ :=
  before.length + cap + 1 + (programPost P tail).length

private def rowBudget (n : ℕ) : ℕ := 160 * (n + 1) * (n + 1)

private theorem interp_reset_runs (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (r : InterpReg → ℕ)
    (hr : InterpFrame P cap before tail c pre r) :
    let l := (interpBank P cap before tail c r).data
    let t := Function.update r .row (r .program)
    ∃ n, 1 + n ≤ rowBudget (interpSize P cap before tail) ∧
      (interpRoutine .reset).Runs n r l .running t l ∧
      InterpFrame P cap before tail c [] t := by
  intro l t
  have hb := hr.log.fit
  have ht := hb.update (i := .row) (by decide) (hb.2 .program)
  have hcopy := copyRegister_runs (zero := InterpReg.zero) (src := .program) (dst := .row)
    (by decide) (by decide) r l hb.1 (hb.2 _) (hb.2 _)
  have hret := BankRoutine.runs_returnAt InterpReg.zero InterpPhase.running (r := t) (l := l)
    (ht.2 .zero)
  refine ⟨_, ?_, BankRoutine.runs_bind (q := fun _ =>
    BankRoutine.returnAt InterpReg.zero InterpPhase.running) hcopy hret, hr.change ?_ hr.pc ?_ ?_⟩
  · have hlen : l.length = interpSize P cap before tail := logBank_length _ _ _ _ hr.log.width
    have h₁ : r .row < l.length := hb.2 _
    have h₂ : r .program < l.length := hb.2 _
    rw [← hlen, rowBudget]
    nlinarith only [h₁, h₂, Nat.zero_le (l.length * l.length)]
  · exact ⟨ht, hr.log.width, hr.log.root, hr.log.low, hr.log.high⟩
  · simp [t, hr.program, programTape]
  · intro j hj
    have hj' : j ≠ .row := by cases j <;> simp_all [ProgramReg]
    simp [t, Function.update_of_ne hj']

private theorem interp_skip_runs (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (a : RowArg) (post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ a :: post = P.program) (hr : InterpFrame P cap before tail c pre r) :
    let l := (interpBank P cap before tail c r).data
    let t := Function.update (assignFields r a.fields) .row (r .row + a.tape.length)
    ∃ n, 1 + n ≤ rowBudget (interpSize P cap before tail) ∧
      (interpRoutine .skip).Runs n r l .running t l ∧
      InterpFrame P cap before tail c (pre ++ [a]) t := by
  intro l t
  let lead := logBank cap c.2 before (programTape pre)
  let trail := programTape post ++ InterpCell.boundary :: tail
  have hshape : l = lead ++ a.tape ++ trail := by
    change logBank cap c.2 before (programPost P tail) = _
    rw [programPost_split P tail pre a post hs]
    simp [lead, trail, logBank, List.append_assoc]
  have hpos : r .row = lead.length := hr.row.trans (logBank_length _ _ _ _ hr.log.width).symm
  have hcell : l[r .row]? = some (.instruction a.kind) := by
    rw [hshape, hpos]
    simp [RowArg.tape, List.append_assoc]
  have hread := BankRoutine.runs_readAt InterpReg.row id (r := r) (l := l) hcell
  obtain ⟨n, hn, hg, hf⟩ := readRowFields_runs a lead trail r (by simp [trail])
    (by rw [← hshape]; exact hr.log.fit) hpos
  rw [← hshape] at hn hg hf
  rw [← hpos] at hg hf
  have hnext : (rowSkipResult (.instruction a.kind)).Runs (n + 1) r l .running t l :=
    BankRoutine.runs_bind (q := fun _ => BankRoutine.returnAt InterpReg.zero InterpPhase.running)
      hg (BankRoutine.runs_returnAt InterpReg.zero InterpPhase.running (hf.2 _))
  have hstatic : t .root = r .root ∧ t .low = r .low ∧ t .high = r .high ∧ t .pc = r .pc := by
    rcases a with ⟨_, o⟩
    cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨1 + (n + 1), ?_, BankRoutine.runs_bind (q := rowSkipResult) hread hnext,
    hr.change ⟨hf, hr.log.width, hstatic.1.trans hr.log.root, hstatic.2.1.trans hr.log.low,
      hstatic.2.2.1.trans hr.log.high⟩ (hstatic.2.2.2.trans hr.pc) ?_ ?_⟩
  · have hlen : l.length = interpSize P cap before tail := logBank_length _ _ _ _ hr.log.width
    rw [← hlen, rowBudget]
    nlinarith only [hn, Nat.zero_le (l.length * l.length)]
  · change r .row + a.tape.length = _
    simp [hr.row, programTape_append, programTape, Nat.add_assoc]
  · intro j hj
    rcases a with ⟨_, o⟩
    cases j <;> simp [ProgramReg] at hj <;> cases o <;> rfl

private theorem interp_take_runs (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (a : RowArg) (post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ a :: post = P.program) (hr : InterpFrame P cap before tail c pre r) :
    let l := (interpBank P cap before tail c r).data
    ∃ n, 1 + n ≤ rowBudget (interpSize P cap before tail) ∧
    ∃ (t : InterpReg → ℕ) (L : StackLog) (ok : Bool),
      (interpRoutine .take).Runs n r l (if ok then .running else .dead) t
        (logBank cap L before (programPost P tail)) ∧
      (if ok then some (t .pc, L) else none) = a.next cap c ∧
      (ok = true → InterpFrame P cap before tail (t .pc, L) (pre ++ [a]) t) := by
  intro l
  let lead := logBank cap c.2 before (programTape pre)
  let trail := programTape post ++ InterpCell.boundary :: tail
  have hshape : programPost P tail = programTape pre ++ a.tape ++ trail :=
    programPost_split P tail pre a post hs
  have hpos : r .row = lead.length := hr.row.trans (logBank_length _ _ _ _ hr.log.width).symm
  have hf := hr.log
  rw [hshape] at hf
  obtain ⟨n, hn, t, he, ht, hpc, hrow, hkeep⟩ := executeRow_runs a cap c.2
    (programTape pre) trail before r hf hpos (by simp [trail])
  rw [← hshape] at hn he ht
  let s := Function.update (assignFields r a.fields) .row (lead.length + a.tape.length)
  let e := if s .source = s .pc then logEffectResult cap c.2 s a.kind else (false, c.2)
  change executeRow.Runs n r l e.1 t (logBank cap e.2 before (programPost P tail)) at he
  change LogFrame cap e.2 before (programPost P tail) t at ht
  have hret := BankRoutine.runs_returnAt InterpReg.zero
    (if e.1 then InterpPhase.running else .dead) (ht.fit.2 .zero)
  have hspec := rowEffect_runLog a cap c.2 r (lead.length + a.tape.length) hr.log.width
  rw [hr.pc] at hspec
  change (if e.1 then some (s .target, e.2) else none) = a.next cap c at hspec
  refine ⟨n + 1, ?_, t, e.2, e.1, BankRoutine.runs_bind (q := interpTakeResult) he hret, ?_, ?_⟩
  · have hlen : l.length = interpSize P cap before tail := logBank_length _ _ _ _ hr.log.width
    change n ≤ 102 * (l.length + 1) * (l.length + 1) at hn
    rw [← hlen, rowBudget]
    nlinarith only [hn, Nat.zero_le l.length, Nat.zero_le (l.length * l.length)]
  · rw [← hspec]
    split
    · rename_i h
      rw [hpc h]
    · rfl
  · intro _
    refine hr.change ht rfl ?_ hkeep
    rw [hrow]
    change lead.length + a.tape.length = _
    rw [show lead.length = _ from logBank_length _ _ _ _ hr.log.width]
    simp [programTape_append, programTape, Nat.add_assoc]

private theorem interp_end_runs (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (r : InterpReg → ℕ) (hs : pre = P.program)
    (hr : InterpFrame P cap before tail c pre r) :
    let l := (interpBank P cap before tail c r).data
    (interpRoutine .skip).Runs 2 r l .dead r l ∧
    (interpRoutine .take).Runs 3 r l .dead r l := by
  intro l
  let lead := logBank cap c.2 before (programTape pre)
  have hshape : l = lead ++ .boundary :: tail := by
    simp [l, interpBank, lead, hs, programPost, logBank, List.append_assoc]
  have hpos : r .row = lead.length := hr.row.trans (logBank_length _ _ _ _ hr.log.width).symm
  have hcell : l[r .row]? = some .boundary := by rw [hshape, hpos]; simp
  have ha := BankRoutine.runs_readAt InterpReg.row id (r := r) (l := l) hcell
  have hb := BankRoutine.runs_returnAt InterpReg.zero InterpPhase.dead (r := r) (l := l)
    (hr.log.fit.2 .zero)
  have hc := BankRoutine.runs_returnAt InterpReg.zero false (r := r) (l := l) (hr.log.fit.2 .zero)
  exact ⟨BankRoutine.runs_bind (q := rowSkipResult) ha hb,
    BankRoutine.runs_bind (q := interpTakeResult) (BankRoutine.runs_bind (q := selectedRow) ha hc) hb⟩

private theorem interp_call_path (mode : InterpChoice)
    {r t : InterpReg → ℕ} {l w : List InterpCell} {q : InterpPhase} {n : ℕ}
    (hz : r .zero < l.length) (h : (interpRoutine mode).Runs n r l q t w) :
    Path (BankStep interpOps interpEnabled)
      (BankScript.ready ⟨.running, r, l⟩) (1 + n) (BankScript.ready ⟨q, t, w⟩) :=
  BankScript.call_complete (p := fun _ : InterpPhase => interpRoutine)
    (valid := interpValid) (m := mode) rfl hz h

private theorem interp_scan (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre middle post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ middle ++ post = P.program) (hr : InterpFrame P cap before tail c pre r) :
    ∃ n ≤ middle.length * rowBudget (interpSize P cap before tail), ∃ t,
      Path (BankStep interpOps interpEnabled)
        (interpReady P cap before tail c r) n (interpReady P cap before tail c t) ∧
      InterpFrame P cap before tail c (pre ++ middle) t := by
  induction middle generalizing pre r with
  | nil => exact ⟨0, by simp, r, .nil, by simpa using hr⟩
  | cons a middle ih =>
    have hs' : pre ++ a :: (middle ++ post) = P.program := by
      simpa only [List.append_assoc, List.cons_append] using hs
    obtain ⟨i, hi, hp, hf⟩ := interp_skip_runs P cap before tail c pre a (middle ++ post) r hs' hr
    have ht : (pre ++ [a]) ++ middle ++ post = P.program := by
      simpa only [List.append_assoc, List.singleton_append] using hs
    obtain ⟨j, hj, t, hg, htf⟩ := ih (pre ++ [a]) _ ht hf
    refine ⟨1 + i + j, ?_, t,
      (interp_call_path .skip (hr.log.fit.2 .zero) hp).trans hg, ?_⟩
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm (1 + i) j]
      exact Nat.add_le_add hj hi
    · simpa only [List.append_assoc, List.singleton_append] using htf

private theorem interp_step_complete (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c d : LogCfg) (pre post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ post = P.program) (hr : InterpFrame P cap before tail c pre r)
    (h : LogStep P c d) (hd : d.2.width ≤ cap) :
    ∃ n ≤ (P.program.length + 2) * rowBudget (interpSize P cap before tail),
      ∃ (front back : List RowArg) (t : InterpReg → ℕ),
      front ++ back = P.program ∧
      Path (BankStep interpOps interpEnabled)
        (interpReady P cap before tail c r) n (interpReady P cap before tail d t) ∧
      InterpFrame P cap before tail d front t := by
  obtain ⟨op, hm, he⟩ := h
  let a : RowArg := (c.1, op)
  have ha : a ∈ P.program := row_mem_serialized.mp hm
  obtain ⟨front, back, hab⟩ := List.append_of_mem ha
  have hs' : front ++ a :: back = P.program := hab.symm
  have hnext : a.next cap c = some d := RowArg.next_some.mpr ⟨rfl, he, hd⟩
  obtain ⟨i, hi, hri, hrf⟩ := interp_reset_runs P cap before tail c pre r hr
  have hscan : [] ++ front ++ (a :: back) = P.program := hs'
  obtain ⟨j, hj, s, hsj, hsf⟩ := interp_scan P cap before tail c [] front (a :: back) _ hscan hrf
  change InterpFrame P cap before tail c front s at hsf
  obtain ⟨k, hk, t, L, ok, ht, hspec, hframe⟩ := interp_take_runs P cap before tail c front a back s hs' hsf
  rw [hnext] at hspec
  have hok : ok = true := by
    cases ok
    · simp only [Bool.false_eq_true, if_false, reduceCtorEq] at hspec
    · rfl
  rw [if_pos hok, Option.some.injEq] at hspec
  have hfinish := hframe hok
  rw [hspec] at hfinish
  have hp₁ := interp_call_path .reset (hr.log.fit.2 .zero) hri
  have hp₂ := interp_call_path .take (hsf.log.fit.2 .zero) ht
  rw [if_pos hok] at hp₂
  have hout : L = d.2 := congrArg Prod.snd hspec
  rw [hout] at hp₂
  refine ⟨(1 + i) + j + (1 + k), ?_, front ++ [a], back, t, ?_, (hp₁.trans hsj).trans hp₂, hfinish⟩
  · let B := rowBudget (interpSize P cap before tail)
    have hlen : front.length ≤ P.program.length := by rw [← hs']; simp
    calc
      _ ≤ B + front.length * B + B := Nat.add_le_add (Nat.add_le_add hi hj) hk
      _ = (front.length + 2) * B := by rw [Nat.add_mul, Nat.two_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · simpa only [List.append_assoc, List.singleton_append] using hs'

private theorem interp_path_complete (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    {c d : LogCfg} {n : ℕ} (h : Path (LogStep P) c n d)
    (hcap : c.2.width + n * P.growth ≤ cap)
    (pre post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ post = P.program) (hr : InterpFrame P cap before tail c pre r) :
    ∃ k ≤ n * ((P.program.length + 2) * rowBudget (interpSize P cap before tail)),
      ∃ (front back : List RowArg) (t : InterpReg → ℕ), front ++ back = P.program ∧
      Path (BankStep interpOps interpEnabled)
        (interpReady P cap before tail c r) k (interpReady P cap before tail d t) ∧
      InterpFrame P cap before tail d front t := by
  induction h with
  | nil => exact ⟨0, by simp, pre, post, r, hs, .nil, hr⟩
  | @snoc j e f hp he ih =>
    have hj : c.2.width + j * P.growth ≤ cap := by
      rw [Nat.succ_mul] at hcap
      omega
    obtain ⟨i, hi, pre', post', s, hs', hps, hsf⟩ := ih hj
    have hf : f.2.width ≤ cap := (logPath_width P (hp.snoc he)).trans hcap
    obtain ⟨m, hm, front, back, t, hsplit, hpt, htf⟩ :=
      interp_step_complete P cap before tail e f pre' post' s hs' hsf he hf
    exact ⟨i + m, by rw [Nat.succ_mul]; exact Nat.add_le_add hi hm, front, back, t,
      hsplit, hps.trans hpt, htf⟩

private theorem interp_singleton_log (L : StackLog) (k a : ℕ) :
    L.decode k = [a] ↔ (L.scan k).1 = some a ∧ ((L.scan k).2.scan k).1 = none := by
  rw [(StackLog.scan_spec k L).1, (StackLog.scan_spec k (L.scan k).2).1]
  have ht := congrFun (StackLog.scan_spec k L).2.1 k
  rw [Function.update_self] at ht
  rw [ht]
  cases L.decode k with
  | nil => simp
  | cons b w => cases w <;> simp

private theorem interp_check_result_runs (cap : ℕ) (L : StackLog) (before post : List InterpCell)
    (r : InterpReg → ℕ) (hr : LogFrame cap L before post r) :
    let l := logBank cap L before post
    ∃ n ≤ 139 * (l.length + 1) * (l.length + 1), ∃ t K,
      interpCheckResult.Runs n r l
        (if L.decode (r .key) = [r .expected] then .accepted else .dead) t
        (logBank cap K before post) := by
  intro l
  let H := L.scan (r .key)
  let e := logEffectResult cap L r (.look true true)
  obtain ⟨i, hi, s, hs, hsf, hskeep⟩ := logEffect_runs (.look true true) cap L before post r hr
  change i ≤ 69 * (l.length + 1) * (l.length + 1) at hi
  change (logEffect (.look true true)).Runs i r l e.1 s (logBank cap e.2 before post) at hs
  change LogFrame cap e.2 before post s at hsf
  have hcrit := interp_singleton_log L (r .key) (r .expected)
  by_cases ha : H.1 = some (r .expected)
  · have hek : e = (true, H.2) := by
      change (decide (H.1 = some (r .expected)),
        (if decide (H.1 = some (r .expected)) && true then H.2 else L)) = _
      simp [ha]
    rw [hek] at hs hsf
    let w := logBank cap H.2 before post
    obtain ⟨j, hj, t, ht, htf, _⟩ := logEffect_runs (.look false false) cap H.2
      before post s hsf
    let ok := decide ((H.2.scan (r .key)).1 = none)
    have hkey := hskeep .key (by decide) (by decide) (by decide) (by decide) (by decide)
    have he' : logEffectResult cap H.2 s (.look false false) = (ok, H.2) := by
      simp [logEffectResult, hkey, ok]
    change (logEffect (.look false false)).Runs j s w
      (logEffectResult cap H.2 s (.look false false)).1 t
      (logBank cap (logEffectResult cap H.2 s (.look false false)).2 before post) at ht
    change LogFrame cap (logEffectResult cap H.2 s (.look false false)).2 before post t at htf
    rw [he'] at ht htf
    have hret := BankRoutine.runs_returnAt InterpReg.zero
      (if ok then InterpPhase.accepted else .dead) (htf.fit.2 .zero)
    have htail : (interpCheckTail true).Runs (j + 1) s w
        (if ok then .accepted else .dead) t w :=
      BankRoutine.runs_bind (q := interpVerdict) ht hret
    have hlen : w.length = l.length := by
      change (logBank cap H.2 before post).length = (logBank cap L before post).length
      rw [logBank_length _ _ _ _ hsf.width, logBank_length _ _ _ _ hr.width]
    change j ≤ 69 * (w.length + 1) * (w.length + 1) at hj
    rw [hlen] at hj
    have heq : (if ok then InterpPhase.accepted else .dead) =
        (if L.decode (r .key) = [r .expected] then .accepted else .dead) := by
      by_cases hb : (H.2.scan (r .key)).1 = none
      · have hh := hcrit.mpr ⟨ha, hb⟩
        simp [ok, hb, hh]
      · have hh : L.decode (r .key) ≠ [r .expected] := fun h => hb (hcrit.mp h).2
        simp [ok, hb, hh]
    rw [heq] at htail
    refine ⟨i + (j + 1), ?_, t, H.2, BankRoutine.runs_bind (q := interpCheckTail) hs htail⟩
    nlinarith only [hi, hj, Nat.zero_le l.length, Nat.zero_le (l.length * l.length)]
  · have hek : e = (false, L) := by
      change (decide (H.1 = some (r .expected)),
        (if decide (H.1 = some (r .expected)) && true then H.2 else L)) = _
      simp [ha]
    rw [hek] at hs hsf
    have hb : L.decode (r .key) ≠ [r .expected] := fun h => ha (hcrit.mp h).1
    rw [if_neg hb]
    have htail : (interpCheckTail false).Runs 1 s l .dead s l :=
      BankRoutine.runs_returnAt InterpReg.zero InterpPhase.dead (hsf.fit.2 .zero)
    refine ⟨i + 1, ?_, s, L, BankRoutine.runs_bind (q := interpCheckTail) hs htail⟩
    nlinarith only [hi, Nat.zero_le l.length, Nat.zero_le (l.length * l.length)]

private def interpAccepts (q : InterpPhase) : Prop := q = .accepted

private theorem interp_check_runs (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (pre : List RowArg) (r : InterpReg → ℕ)
    (hr : InterpFrame P cap before tail c pre r) :
    let l := (interpBank P cap before tail c r).data
    ∃ n, 1 + n ≤ rowBudget (interpSize P cap before tail) ∧ ∃ q t w,
      (interpRoutine .check).Runs n r l q t w ∧ q ≠ .running ∧ (interpAccepts q ↔ P.accepts c.decode) := by
  intro l
  have hlen : l.length = interpSize P cap before tail := logBank_length _ _ _ _ hr.log.width
  have he := BankRoutine.runs_eqAt (A := InterpCell) .pc .stop (r := r) (l := l)
    ((min_le_left _ _).trans_lt (hr.log.fit.2 _))
  have hreject : (interpCheckPC false).Runs 1 r l .dead r l :=
    BankRoutine.runs_returnAt InterpReg.zero InterpPhase.dead (hr.log.fit.2 _)
  by_cases hpc : r .pc = r .stop
  · rw [decide_eq_true hpc] at he
    let s := Function.update r .key (r .output)
    let u := Function.update s .expected (s .yes)
    have hs : InterpFit l.length s := hr.log.fit.update (by decide) (hr.log.fit.2 _)
    have hu : InterpFit l.length u := hs.update (by decide) (hs.2 _)
    have ha := copyRegister_runs (zero := InterpReg.zero) (src := .output) (dst := .key)
      (by decide) (by decide) r l hr.log.fit.1 (hr.log.fit.2 _) (hr.log.fit.2 _)
    have hb := copyRegister_runs (zero := InterpReg.zero) (src := .yes) (dst := .expected)
      (by decide) (by decide) s l hs.1 (hs.2 _) (hs.2 _)
    have huf : LogFrame cap c.2 before (programPost P tail) u :=
      ⟨hu, hr.log.width, hr.log.root, hr.log.low, hr.log.high⟩
    obtain ⟨n, hn, t, K, ht⟩ := interp_check_result_runs cap c.2 before (programPost P tail) u huf
    let q := if c.2.decode (u .key) = [u .expected] then InterpPhase.accepted else .dead
    let w := logBank cap K before (programPost P tail)
    change interpCheckResult.Runs n u l q t w at ht
    have htail := BankRoutine.runs_bind (q := fun _ => interpCheckResult) hb ht
    have hrun : (interpCheckPC true).Runs _ r l q t w :=
      BankRoutine.runs_bind (q := fun _ =>
        (copyRegister InterpReg.zero .yes .expected).bind fun _ => interpCheckResult) ha htail
    refine ⟨_, ?_, q, t, w, BankRoutine.runs_bind (q := interpCheckPC) he hrun, ?_, ?_⟩
    · have hk : r .key < l.length := hr.log.fit.2 _
      have ho : r .output < l.length := hr.log.fit.2 _
      have hex : s .expected < l.length := hs.2 _
      have hy : s .yes < l.length := hs.2 _
      change n ≤ 139 * (l.length + 1) * (l.length + 1) at hn
      rw [← hlen, rowBudget]
      nlinarith only [hk, ho, hex, hy, hn, Nat.zero_le l.length, Nat.zero_le (l.length * l.length)]
    · dsimp only [q]
      split <;> decide
    · have hstate : c.1 = P.stop := hr.pc.symm.trans (hpc.trans hr.stop)
      change (q = .accepted) ↔ c.1 = P.stop ∧ c.2.decode P.outputStack = [P.yes]
      have hkey : u .key = P.outputStack := hr.output
      have hyes : u .expected = P.yes := hr.yes
      simp [q, hkey, hyes, hstate]
  · rw [decide_eq_false hpc] at he
    refine ⟨2, ?_, .dead, r, l, BankRoutine.runs_bind (q := interpCheckPC) he hreject, by decide, ?_⟩
    · rw [← hlen, rowBudget]
      nlinarith only [Nat.zero_le l.length, Nat.zero_le (l.length * l.length)]
    · have hstate : c.1 ≠ P.stop := fun h => hpc (hr.pc.trans (h.trans hr.stop.symm))
      change (InterpPhase.dead = .accepted) ↔ c.1 = P.stop ∧ c.2.decode P.outputStack = [P.yes]
      simp [hstate]

private inductive InterpView (P : BoolTable) (cap : ℕ) (before tail : List InterpCell) (init : LogCfg) :
    BankConfig InterpCell InterpReg InterpPhase → Prop
  | running (c : LogCfg) (pre post : List RowArg) (r : InterpReg → ℕ)
      (hs : pre ++ post = P.program) (hf : InterpFrame P cap before tail c pre r)
      (hr : Relation.ReflTransGen (LogStep P) init c) :
      InterpView P cap before tail init (interpBank P cap before tail c r)
  | terminal (q : InterpPhase) (r : InterpReg → ℕ) (l : List InterpCell)
      (hq : q ≠ .running)
      (ha : interpAccepts q → ∃ d, Relation.ReflTransGen (LogStep P) init d ∧ P.accepts d.decode) :
      InterpView P cap before tail init ⟨q, r, l⟩

private theorem interp_view_step {P : BoolTable} {cap : ℕ} {before tail : List InterpCell}
    {init : LogCfg} {u v : BankConfig InterpCell InterpReg InterpPhase}
    (hu : InterpView P cap before tail init u) (hv : interpCalls u v) :
    InterpView P cap before tail init v := by
  cases hu with
  | terminal q r l hq ha =>
    obtain ⟨mode, hm, _, _, _⟩ := hv
    exact (hq hm).elim
  | running c pre post r hs hf hr =>
    obtain ⟨mode, _, _, n, hn⟩ := hv
    let l := (interpBank P cap before tail c r).data
    change (interpRoutine mode).Runs n r l v.label v.regs v.data at hn
    have eqCfg {i q t w} (hi : (interpRoutine mode).Runs i r l q t w) : v = ⟨q, t, w⟩ := by
      obtain ⟨hq, ht, hw⟩ := BankRoutine.runs_unique hn hi
      cases v
      simp_all only [BankConfig.mk.injEq]
    have reject (t : InterpReg → ℕ) (w : List InterpCell) :
        InterpView P cap before tail init ⟨.dead, t, w⟩ :=
      .terminal .dead t w (by decide) (by simp [interpAccepts])
    cases mode with
    | reset =>
      obtain ⟨i, _, hi, ht⟩ := interp_reset_runs P cap before tail c pre r hf
      rw [eqCfg hi]
      exact .running c [] P.program _ rfl ht hr
    | skip =>
      cases post with
      | nil =>
        obtain ⟨hi, _⟩ := interp_end_runs P cap before tail c pre r (by simpa using hs) hf
        rw [eqCfg hi]
        exact reject r l
      | cons a post =>
        obtain ⟨i, _, hi, ht⟩ := interp_skip_runs P cap before tail c pre a post r hs hf
        rw [eqCfg hi]
        exact .running c (pre ++ [a]) post _
          (by simpa only [List.append_assoc, List.singleton_append] using hs) ht hr
    | take =>
      cases post with
      | nil =>
        obtain ⟨_, hi⟩ := interp_end_runs P cap before tail c pre r (by simpa using hs) hf
        rw [eqCfg hi]
        exact reject r l
      | cons a post =>
        obtain ⟨i, _, t, L, ok, hi, hspec, ht⟩ := interp_take_runs P cap before tail c pre a post r hs hf
        rw [eqCfg hi]
        cases ok
        · exact reject t _
        · let d : LogCfg := (t .pc, L)
          have ha : a ∈ P.program := by rw [← hs]; simp
          have hnext : a.next cap c = some d := hspec.symm
          obtain ⟨hq, hrun, _⟩ := RowArg.next_some.mp hnext
          have hop : a.2 ∈ serializedRows P.program c.1 := row_mem_serialized.mpr (by
            rcases a with ⟨i, op⟩
            change i = c.1 at hq
            simpa only [hq] using ha)
          exact .running d (pre ++ [a]) post t
            (by simpa only [List.append_assoc, List.singleton_append] using hs) (ht rfl)
            (hr.tail ⟨a.2, hop, hrun⟩)
    | check =>
      obtain ⟨i, _, q, t, w, hi, hq, ha⟩ := interp_check_runs P cap before tail c pre r hf
      rw [eqCfg hi]
      exact .terminal q t w hq (fun h => ⟨c, hr, ha.mp h⟩)

private theorem interp_sound (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (init : LogCfg) (pre post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ post = P.program) (hf : InterpFrame P cap before tail init pre r)
    {n : ℕ} {v : BankConfig InterpCell InterpReg (BankScriptLabels (fun _ : InterpPhase => interpRoutine))}
    (h : Path (BankStep interpOps interpEnabled) (interpReady P cap before tail init r) n v)
    (hv : v.label = .inl .accepted) :
    ∃ k d, Path (LogStep P) init k d ∧ P.accepts d.decode := by
  rcases v with ⟨label, t, l⟩
  change label = .inl .accepted at hv
  subst label
  have hc := BankScript.path_sound (p := fun _ : InterpPhase => interpRoutine)
    (valid := interpValid) (zero := InterpReg.zero)
    (d := ⟨.accepted, t, l⟩) h
  have aux {v} (hc : Relation.ReflTransGen interpCalls (interpBank P cap before tail init r) v) :
      InterpView P cap before tail init v := by
    induction hc with
    | refl => exact .running init pre post r hs hf .refl
    | tail _ ht ih => exact interp_view_step ih ht
  have ha := aux hc
  cases ha with
  | terminal q t l hq ha =>
    obtain ⟨d, hd, hp⟩ := ha rfl
    obtain ⟨k, hk⟩ := exists_path hd
    exact ⟨k, d, hk, hp⟩

private theorem interp_complete (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    {init c : LogCfg} {n : ℕ} (h : Path (LogStep P) init n c) (ha : P.accepts c.decode)
    (hcap : init.2.width + n * P.growth ≤ cap)
    (pre post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ post = P.program) (hf : InterpFrame P cap before tail init pre r) :
    ∃ k ≤ (n * (P.program.length + 2) + 1) * rowBudget (interpSize P cap before tail),
    ∃ v, Path (BankStep interpOps interpEnabled) (interpReady P cap before tail init r) k v ∧
      v.label = .inl .accepted := by
  obtain ⟨i, hi, front, back, t, _, ht, htf⟩ :=
    interp_path_complete P cap before tail h hcap pre post r hs hf
  obtain ⟨j, hj, q, u, w, hu, _, hq⟩ := interp_check_runs P cap before tail c front t htf
  have hp := interp_call_path .check (htf.log.fit.2 .zero) hu
  refine ⟨i + (1 + j), ?_, BankScript.ready ⟨q, u, w⟩, ht.trans hp, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add hi hj
  · exact congrArg Sum.inl (hq.mpr ha)

private abbrev InterpLabel := BankScriptLabels (fun _ : InterpPhase => interpRoutine)

private def BankScript.fintype {A I Q M : Type} [Fintype Q] [Fintype M]
    (p : Q → M → BankRoutine A I Q) : Fintype (BankScriptLabels p) :=
  letI (q : Q) : Fintype (Σ m : M, (p q m).L) :=
    @Sigma.instFintype M (fun m => (p q m).L) (fun m => (p q m).labels) inferInstance
  letI : Fintype (Σ q : Q, Σ m : M, (p q m).L) := Sigma.instFintype
  inferInstanceAs (Fintype (Q ⊕ (Σ q : Q, Σ m : M, (p q m).L)))

private instance : Fintype InterpLabel :=
  BankScript.fintype (fun _ : InterpPhase => interpRoutine)

private abbrev InterpAlphabet := Option (BankCell InterpCell InterpReg)
private abbrev InterpState := GapPhase (SweepControl InterpLabel InterpChoice)

private def interpFinal : InterpLabel → Prop
  | .inl q => q = .accepted
  | .inr _ => False

private def interpConfig (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (c : LogCfg) (r : InterpReg → ℕ) : Config InterpAlphabet InterpState :=
  compileGap (readyBank (interpReady P cap before tail c r) [])

private theorem interp_machine_sound (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    (init : LogCfg) (pre post : List RowArg) (r : InterpReg → ℕ) (fuel : ℕ)
    (hs : pre ++ post = P.program) (hf : InterpFrame P cap before tail init pre r)
    (h : Accepted (bankRules interpOps interpEnabled) (acceptGap (sweepAccept interpFinal))
      (interpConfig P cap before tail init r) fuel) :
    ∃ k d, Path (LogStep P) init k d ∧ P.accepts d.decode := by
  obtain ⟨k, d, hd, ha⟩ := bank_accept_sound h
  have hlabel : d.label = .inl .accepted := by
    cases hl : d.label with
    | inl q =>
      rw [hl] at ha
      exact congrArg Sum.inl (show q = .accepted from ha)
    | inr w =>
      rw [hl] at ha
      exact (show False from ha).elim
  exact interp_sound P cap before tail init pre post r hs hf hd hlabel

private theorem interp_machine_complete (P : BoolTable) (cap : ℕ) (before tail : List InterpCell)
    {init c : LogCfg} {n : ℕ} (h : Path (LogStep P) init n c) (ha : P.accepts c.decode)
    (hcap : init.2.width + n * P.growth ≤ cap)
    (pre post : List RowArg) (r : InterpReg → ℕ)
    (hs : pre ++ post = P.program) (hf : InterpFrame P cap before tail init pre r) :
    Accepted (bankRules interpOps interpEnabled) (acceptGap (sweepAccept interpFinal))
      (interpConfig P cap before tail init r)
      (((n * (P.program.length + 2) + 1) * rowBudget (interpSize P cap before tail)) *
        (6 * (interpSize P cap before tail + 2))) := by
  obtain ⟨k, hk, v, hv, hf'⟩ := interp_complete P cap before tail h ha hcap pre post r hs hf
  obtain ⟨j, hj, hj'⟩ := bank_path_complete hv []
  have hlen : (interpReady P cap before tail init r).data.length = interpSize P cap before tail :=
    logBank_length cap init.2 before (programPost P tail) hf.log.width
  rw [hlen] at hj
  refine ⟨j, hj.trans (Nat.mul_le_mul_right _ hk), _, hj', ?_⟩
  change interpFinal v.label
  rw [hf']
  rfl

private structure PadChunk where
  count : Polynomial ℕ
  block : Word
  after : Word

private def PadChunk.word (c : PadChunk) (n : ℕ) : Word :=
  blocks (c.count.eval n) c.block ++ c.after

private def padWord : List PadChunk → ℕ → Word
  | [], _ => []
  | c :: cs, n => c.word n ++ padWord cs n

private noncomputable def padWidth : List PadChunk → Polynomial ℕ
  | [] => 0
  | c :: cs => c.count * Polynomial.C c.block.length + Polynomial.C c.after.length + padWidth cs

private theorem padWidth_eval (cs : List PadChunk) (n : ℕ) :
    (padWidth cs).eval n = (padWord cs n).length := by
  induction cs with
  | nil => simp [padWidth, padWord]
  | cons c cs ih =>
    simp only [padWidth, padWord, PadChunk.word, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, List.length_append, length_blocks, ih]

private def padAppend (block after : Word) : BitRoutine LoadStack :=
  (BitRoutine.transfer .total .buffer .scratch (fun _ => block.reverse) loadSkip).seq
    (BitRoutine.push .buffer after.reverse)

private theorem padAppend_runs (block after buf x : Word) (m n : ℕ) (v : Option Bool) :
    (padAppend block after).Runs (2 * m + 2)
      v {input := x, buffer := buf.reverse, length := n, total := m : LoadData}.stacks none
      {input := x, buffer := (buf ++ blocks m block ++ after).reverse, length := n : LoadData}.stacks := by
  let d : LoadData := {input := x, buffer := buf.reverse, length := n, total := m}
  let t : LoadData := {input := x, buffer := (buf ++ blocks m block).reverse, length := n}
  have ht : transferResult .total .buffer .scratch (fun _ => block.reverse) loadSkip d.stacks =
      t.stacks := by
    funext k
    cases k <;> simp [transferResult, d, t, LoadData.stacks, loadSkip, blocks,
      List.flatMap_replicate, List.reverse_flatten]
  have hu : Function.update t.stacks LoadStack.buffer (after.reverse ++ t.stacks .buffer) =
      {input := x, buffer := (buf ++ blocks m block ++ after).reverse, length := n : LoadData}.stacks := by
    funext k
    cases k <;> simp [t, LoadData.stacks, List.reverse_append]
  have hp := BitRoutine.runs_transfer (src := LoadStack.total) (i := .buffer) (j := .scratch)
    (by decide) (by decide) (by decide) (fun _ => block.reverse) loadSkip v d.stacks
  rw [ht, show (d.stacks .total).length = m by simp [d, LoadData.stacks]] at hp
  have hq := BitRoutine.runs_push LoadStack.buffer after.reverse none t.stacks
  rw [hu] at hq
  have h := BitRoutine.runs_seq hp hq
  simpa only [padAppend, d, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using h

private theorem padSuffix_runs (cs : List PadChunk) :
    ∃ (code : BitRoutine LoadStack) (time : Polynomial ℕ),
      ∀ (n : ℕ) (buf x : Word) (v : Option Bool), ∃ k ≤ time.eval n,
        code.Runs k v {input := x, buffer := buf.reverse, length := n : LoadData}.stacks none
          {input := x, buffer := (buf ++ padWord cs n).reverse, length := n : LoadData}.stacks := by
  induction cs with
  | nil =>
    refine ⟨BitRoutine.erase .scratch, 1, ?_⟩
    intro n buf x v
    let d : LoadData := {input := x, buffer := buf.reverse, length := n}
    have hp := BitRoutine.runs_erase LoadStack.scratch v d.stacks
    change (BitRoutine.erase LoadStack.scratch).Runs 1 v d.stacks none
      (Function.update d.stacks LoadStack.scratch []) at hp
    have he : Function.update d.stacks LoadStack.scratch [] = d.stacks :=
      Function.update_eq_self _ _
    rw [he] at hp
    exact ⟨1, by simp, by simpa [padWord, d] using hp⟩
  | cons c cs ih =>
    obtain ⟨body, time, hb⟩ := ih
    obtain ⟨count, ct, hc⟩ := computeCount c.count
    refine ⟨(count.seq (padAppend c.block c.after)).seq body, ct + (2 * c.count + 2) + time, ?_⟩
    intro n buf x v
    let d : LoadData := {input := x, buffer := buf.reverse, length := n}
    obtain ⟨i, hi, u, h₁⟩ := hc d v rfl rfl rfl
    have h₂ := padAppend_runs c.block c.after buf x (c.count.eval n) n u
    obtain ⟨j, hj, h₃⟩ := hb n (buf ++ c.word n) x none
    have he : {d with total := c.count.eval d.length + d.total} =
        {input := x, buffer := buf.reverse, length := n, total := c.count.eval n : LoadData} := by
      simp [d]
    change i ≤ ct.eval n at hi
    rw [he] at h₁
    refine ⟨i + (2 * c.count.eval n + 2) + j, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      exact Nat.add_le_add (Nat.add_le_add_right hi _) hj
    · have h₂' : (padAppend c.block c.after).Runs (2 * c.count.eval n + 2) u
          {input := x, buffer := buf.reverse, length := n, total := c.count.eval n : LoadData}.stacks none
          {input := x, buffer := (buf ++ c.word n).reverse, length := n : LoadData}.stacks := by
        simpa only [PadChunk.word, List.append_assoc] using h₂
      have h := BitRoutine.runs_seq (BitRoutine.runs_seq h₁ h₂') h₃
      simpa only [d, padWord, List.append_assoc] using h

private def countInput : BitRoutine LoadStack :=
  (BitRoutine.transfer .input .output .length (fun b => [b]) loadMark).seq
    (BitRoutine.transfer .output .input .scratch (fun b => [b]) loadSkip)

private theorem countInput_runs (x : Word) :
    countInput.Runs (4 * x.length + 2) none {input := x : LoadData}.stacks none
      {input := x, length := x.length : LoadData}.stacks := by
  let d : LoadData := {input := x}
  let t : LoadData := {output := x.reverse, length := x.length}
  have singletons (l : Word) : l.flatMap (fun b => [b]) = l := by
    simp [List.flatMap_singleton]
  have marks (l : Word) : l.flatMap loadMark = List.replicate l.length true := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [loadMark, ih, List.replicate_succ]
  have ht : transferResult .input .output .length (fun b => [b]) loadMark d.stacks =
      t.stacks := by
    funext j
    cases j <;> simp [transferResult, d, t, LoadData.stacks, singletons, marks]
  have hu : transferResult .output .input .scratch (fun b => [b]) loadSkip t.stacks =
      {input := x, length := x.length : LoadData}.stacks := by
    funext j
    cases j <;> simp [transferResult, t, LoadData.stacks, singletons, loadSkip]
  have hp := BitRoutine.runs_transfer (src := LoadStack.input) (i := .output) (j := .length)
    (by decide) (by decide) (by decide) (fun b => [b]) loadMark none d.stacks
  have hq := BitRoutine.runs_transfer (src := LoadStack.output) (i := .input) (j := .scratch)
    (by decide) (by decide) (by decide) (fun b => [b]) loadSkip none t.stacks
  rw [ht, show (d.stacks .input).length = x.length by rfl] at hp
  rw [hu, show (t.stacks .output).length = x.length by simp [t, LoadData.stacks]] at hq
  simpa only [countInput, d, show 2 * x.length + 1 + (2 * x.length + 1) = 4 * x.length + 2 by omega]
    using BitRoutine.runs_seq hp hq

private def appendTagged (tag : Bool → Word) : BitRoutine LoadStack :=
  BitRoutine.transfer .input .buffer .scratch (fun b => (tag b).reverse) loadSkip

private theorem appendTagged_runs (tag : Bool → Word) (x buf : Word) (n : ℕ) :
    (appendTagged tag).Runs (2 * x.length + 1)
      none {input := x, buffer := buf.reverse, length := n : LoadData}.stacks none
      {buffer := (buf ++ x.flatMap tag).reverse, length := n : LoadData}.stacks := by
  let d : LoadData := {input := x, buffer := buf.reverse, length := n}
  have ht : transferResult .input .buffer .scratch (fun b => (tag b).reverse) loadSkip d.stacks =
      {buffer := (buf ++ x.flatMap tag).reverse, length := n : LoadData}.stacks := by
    funext j
    cases j <;> simp [transferResult, d, LoadData.stacks, loadSkip, List.reverse_flatMap,
      Function.comp_def]
  have h := BitRoutine.runs_transfer (src := LoadStack.input) (i := .buffer) (j := .scratch)
    (by decide) (by decide) (by decide) (fun b => (tag b).reverse) loadSkip none d.stacks
  rw [ht] at h
  exact h

private def paddedStream (before after : List PadChunk) (tag : Bool → Word)
    (x : Word) : Word :=
  padWord before x.length ++ x.flatMap tag ++ padWord after x.length

private theorem paddedStream_polytime (before after : List PadChunk) (tag : Bool → Word) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (paddedStream before after tag)) := by
  obtain ⟨pre, tp, hp⟩ := padSuffix_runs before
  obtain ⟨post, tq, hq⟩ := padSuffix_runs after
  let code :=
    ((((countInput.seq pre).seq (appendTagged tag)).seq post).seq
      (BitRoutine.erase .length)).seq loadReverse
  let C := max (tag false).length (tag true).length
  let width : Polynomial ℕ := padWidth before + Polynomial.X * Polynomial.C C + padWidth after
  let bound : Polynomial ℕ := tp + tq + 7 * Polynomial.X + 2 * width + 5
  have runs (x : Word) : ∃ n ≤ bound.eval x.length,
      code.Runs n none {input := x : LoadData}.stacks none
        {output := paddedStream before after tag x : LoadData}.stacks := by
    let a := padWord before x.length
    let b := a ++ x.flatMap tag
    let w := paddedStream before after tag x
    let d : LoadData := {buffer := w.reverse, length := x.length}
    obtain ⟨i, hi, h₁⟩ := hp x.length [] x none
    obtain ⟨j, hj, h₃⟩ := hq x.length b [] none
    have h₁' : pre.Runs i none {input := x, length := x.length : LoadData}.stacks none
        {input := x, buffer := a.reverse, length := x.length : LoadData}.stacks := by
      simpa only [List.nil_append, List.reverse_nil, a] using h₁
    have h₄ := BitRoutine.runs_erase LoadStack.length none d.stacks
    have hd : Function.update d.stacks LoadStack.length [] =
        {buffer := w.reverse : LoadData}.stacks := by
      funext k
      cases k <;> simp [d, LoadData.stacks]
    rw [hd, show (d.stacks .length).length = x.length by simp [d, LoadData.stacks]] at h₄
    have hr : code.Runs
        (4 * x.length + 2 + i + (2 * x.length + 1) + j + (x.length + 1) + (2 * w.length + 1))
        none {input := x : LoadData}.stacks none {output := w : LoadData}.stacks :=
      BitRoutine.runs_seq (BitRoutine.runs_seq
        (BitRoutine.runs_seq (BitRoutine.runs_seq (BitRoutine.runs_seq (countInput_runs x) h₁')
          (appendTagged_runs tag x a x.length)) h₃) h₄) (loadReverse_runs w)
    have htag : (x.flatMap tag).length ≤ x.length * C := by
      apply flatMap_length_le
      intro z
      cases z
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hw : w.length ≤ width.eval x.length := by
      simp only [w, paddedStream, width, List.length_append, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, padWidth_eval]
      omega
    refine ⟨_, ?_, hr⟩
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  refine ⟨⟨⟨code.machine, Equiv.refl Bool, Equiv.refl Bool⟩, bound, ?_⟩⟩
  intro x
  let w := paddedStream before after tag x
  have result : Turing.TM2OutputsInTime code.machine x (some w) (bound.eval x.length) := by
    refine ⟨⟨(runs x).choose, ?_⟩, (runs x).choose_spec.1⟩
    change (fun a : Option code.machine.Cfg => a.bind code.machine.step)^[ _ ]
      (some (Turing.initList code.machine x)) = some (Turing.haltList code.machine _)
    rw [BitRoutine.machine_init, BitRoutine.machine_halt]
    exact Path.iterate_eq (runs x).choose_spec.2
  change Turing.TM2OutputsInTime code.machine (List.map (id : Bool → Bool) x)
    (some (List.map (id : Bool → Bool) w)) (bound.eval x.length)
  exact (List.map_id x).symm ▸ (List.map_id w).symm ▸ result

private def inputBitReg (b : Bool) : InterpReg := if b then .bit1 else .bit0

private def bootPush (b : Bool) : InterpRoutine Bool :=
  (copyRegister .zero (inputBitReg b) .expected).bind fun _ => checkedPush

private def inputRecord (P : BoolTable) (b : Bool) : StackRecord :=
  ⟨P.inputStack, P.bit b, true⟩

private structure BootFrame (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) : Prop where
  log : LogFrame cap L pre post r
  key : r .key = P.inputStack
  bit : ∀ b, r (inputBitReg b) = P.bit b

private theorem BootFrame.updateCursor {P : BoolTable} {cap : ℕ} {pre post : List InterpCell}
    {L : StackLog} {r : InterpReg → ℕ} (h : BootFrame P cap pre post L r)
    {i : InterpReg} (hi : i = .source ∨ i = .input) {n : ℕ}
    (hn : n < (logBank cap L pre post).length) :
    BootFrame P cap pre post L (Function.update r i n) := by
  rcases hi with rfl | rfl <;>
    exact ⟨⟨h.log.fit.update (by decide) hn, h.log.width, h.log.root, h.log.low, h.log.high⟩,
      h.key, by intro b; cases b <;> exact h.bit _⟩

private def BootKeeps (r t : InterpReg → ℕ) : Prop :=
  ∀ j, j ≠ .expected → j ≠ .root → j ≠ .scan → j ≠ .record → j ≠ .field → j ≠ .value →
    t j = r j

private theorem bootPush_runs (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (b : Bool) (h : BootFrame P cap pre post L r)
    (hc : StackLog.width (inputRecord P b :: L) ≤ cap) :
    let l := logBank cap L pre post
    let K : StackLog := inputRecord P b :: L
    ∃ n ≤ 74 * (l.length + 1), ∃ t, (bootPush b).Runs n r l true t (logBank cap K pre post) ∧
      BootFrame P cap pre post K t ∧ BootKeeps r t := by
  intro l K
  let s := Function.update r .expected (r (inputBitReg b))
  have h₁ := copyRegister_runs (zero := InterpReg.zero) (src := inputBitReg b) (dst := .expected)
    (by decide) (by cases b <;> decide) r l h.log.fit.1 (h.log.fit.2 _) (h.log.fit.2 _)
  have hsf : LogFrame cap L pre post s := ⟨h.log.fit.update (by decide) (h.log.fit.2 _),
    h.log.width, h.log.root, h.log.low, h.log.high⟩
  obtain ⟨m, hm, t, ht, htf, hkeep⟩ := checkedPush_runs cap L pre post s hsf
  have he : StackRecord.mk (s .key) (s .expected) true = inputRecord P b := by
    simp [s, h.key, h.bit, inputRecord, Function.update_apply]
  have hc' : L.width + (inputRecord P b).width ≤ cap := by
    simpa only [StackLog.width, List.map_cons, List.sum_cons, Nat.add_comm] using hc
  change (checkedPush).Runs m s l
    (decide (L.width + (StackRecord.mk (s .key) (s .expected) true).width ≤ cap)) t
    (logBank cap
      (if decide (L.width + (StackRecord.mk (s .key) (s .expected) true).width ≤ cap)
       then StackRecord.mk (s .key) (s .expected) true :: L else L) pre post) at ht
  change LogFrame cap
      (if decide (L.width + (StackRecord.mk (s .key) (s .expected) true).width ≤ cap)
      then StackRecord.mk (s .key) (s .expected) true :: L else L) pre post t at htf
  rw [he] at ht htf
  simp only [hc', decide_true, if_true] at ht htf
  have keep : BootKeeps r t := by
    intro j h₀ h₁ h₂ h₃ h₄ h₅
    simpa only [s, Function.update_of_ne h₀] using hkeep j h₁ h₂ h₃ h₄ h₅
  refine ⟨_, ?_, t, BankRoutine.runs_bind (q := fun _ => checkedPush) h₁ ht, ?_, keep⟩
  · have hsrc := h.log.fit.2 (inputBitReg b)
    have hdst := h.log.fit.2 .expected
    change m ≤ 69 * (l.length + 1) at hm
    change r (inputBitReg b) < l.length at hsrc
    change r .expected < l.length at hdst
    change 2 * (r .expected + r (inputBitReg b) + 1) + m ≤ _
    omega
  · refine ⟨htf, ?_, ?_⟩
    · exact (keep .key (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h.key
    · intro z
      have e : t (inputBitReg z) = r (inputBitReg z) := by
        cases z <;> exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact e.trans (h.bit z)

private inductive BootPhase where
  | guessing | loading | ready | dead
  deriving DecidableEq

private instance : Fintype BootPhase :=
  Fintype.ofList [.guessing, .loading, .ready, .dead] (by intro q; cases q <;> simp)

private def bootReturn (q : BootPhase) (ok : Bool) : InterpRoutine BootPhase :=
  BankRoutine.returnAt .zero (if ok then q else .dead)

private def bootGuessBranch (b atLimit : Bool) : InterpRoutine BootPhase :=
  if atLimit then BankRoutine.returnAt .zero .dead
  else (BankRoutine.rewind .source).bind fun _ => (bootPush b).bind (bootReturn .guessing)

private def bootGuess (b : Bool) : InterpRoutine BootPhase :=
  (BankRoutine.eqAt .source .target).bind (bootGuessBranch b)

private def bootSeal : InterpRoutine BootPhase :=
  (bootPush false).bind (bootReturn .loading)

private def bootInputTail (ok : Bool) : InterpRoutine BootPhase :=
  if ok then (bootPush true).bind (bootReturn .loading)
  else BankRoutine.returnAt .zero .dead

private def bootInputCell : InterpCell → InterpRoutine BootPhase
  | .bit b => (bootPush b).bind bootInputTail
  | _ => BankRoutine.returnAt .zero .dead

private def bootInputBranch (done : Bool) : InterpRoutine BootPhase :=
  if done then BankRoutine.returnAt .zero .ready
  else (BankRoutine.rewind .input).bind fun _ =>
    (BankRoutine.readAt .input id).bind bootInputCell

private def bootInput : InterpRoutine BootPhase :=
  (BankRoutine.eqAt .input .boundary).bind bootInputBranch

private theorem BootKeeps.trans {r s t : InterpReg → ℕ} (h₁ : BootKeeps r s) (h₂ : BootKeeps s t) :
    BootKeeps r t :=
  fun j a b c d e f => (h₂ j a b c d e f).trans (h₁ j a b c d e f)

private theorem bootGuess_limit (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (b : Bool) (h : BootFrame P cap pre post L r)
    (he : r .source = r .target) :
    (bootGuess b).Runs 2 r (logBank cap L pre post) .dead r (logBank cap L pre post) := by
  have h₁ := BankRoutine.runs_eqAt InterpReg.source .target
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (h.log.fit.2 .source))
  simp only [he, decide_true] at h₁
  exact BankRoutine.runs_bind (q := bootGuessBranch b) h₁
    (BankRoutine.runs_returnAt InterpReg.zero BootPhase.dead (h.log.fit.2 .zero))

private theorem bootGuess_runs (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (b : Bool) (h : BootFrame P cap pre post L r)
    (he : r .target < r .source) (hc : StackLog.width (inputRecord P b :: L) ≤ cap) :
    let l := logBank cap L pre post
    let K : StackLog := inputRecord P b :: L
    ∃ n ≤ 80 * (l.length + 1), ∃ t, (bootGuess b).Runs n r l .guessing t (logBank cap K pre post) ∧
      BootFrame P cap pre post K t ∧ BootKeeps (Function.update r .source (r .source - 1)) t := by
  intro l K
  let s := Function.update r .source (r .source - 1)
  have h₁ := BankRoutine.runs_eqAt InterpReg.source .target
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (h.log.fit.2 .source))
  rw [decide_eq_false (Ne.symm (ne_of_lt he))] at h₁
  have h₂ := BankRoutine.runs_rewind InterpReg.source (by omega) (h.log.fit.2 .source)
  have hsf : BootFrame P cap pre post L s :=
    h.updateCursor (Or.inl rfl) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h.log.fit.2 .source))
  obtain ⟨m, hm, t, h₃, htf, keep⟩ := bootPush_runs P cap pre post L s b hsf hc
  have h₄ := BankRoutine.runs_returnAt InterpReg.zero BootPhase.guessing (htf.log.fit.2 .zero)
  have h₃₄ := BankRoutine.runs_bind (q := bootReturn .guessing) h₃ h₄
  have h₂₃₄ : (bootGuessBranch b false).Runs (1 + (m + 1)) r l .guessing t (logBank cap K pre post) :=
    BankRoutine.runs_bind (q := fun _ => (bootPush b).bind (bootReturn .guessing)) h₂ h₃₄
  refine ⟨1 + (1 + (m + 1)), ?_, t, BankRoutine.runs_bind (q := bootGuessBranch b) h₁ h₂₃₄,
    htf, keep⟩
  change m ≤ 74 * (l.length + 1) at hm
  omega

private theorem bootSeal_runs (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (h : BootFrame P cap pre post L r)
    (hc : StackLog.width (inputRecord P false :: L) ≤ cap) :
    let l := logBank cap L pre post
    let K : StackLog := inputRecord P false :: L
    ∃ n ≤ 80 * (l.length + 1), ∃ t, bootSeal.Runs n r l .loading t (logBank cap K pre post) ∧
      BootFrame P cap pre post K t ∧ BootKeeps r t := by
  intro l K
  obtain ⟨m, hm, t, h₁, htf, keep⟩ := bootPush_runs P cap pre post L r false h hc
  have h₂ := BankRoutine.runs_returnAt InterpReg.zero BootPhase.loading (htf.log.fit.2 .zero)
  refine ⟨m + 1, ?_, t, BankRoutine.runs_bind (q := bootReturn .loading) h₁ h₂, htf, keep⟩
  change m ≤ 74 * (l.length + 1) at hm
  omega

private theorem bootInput_done (P : BoolTable) (cap : ℕ) (pre post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (h : BootFrame P cap pre post L r)
    (he : r .input = r .boundary) :
    bootInput.Runs 2 r (logBank cap L pre post) .ready r (logBank cap L pre post) := by
  have h₁ := BankRoutine.runs_eqAt InterpReg.input .boundary
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (h.log.fit.2 .input))
  simp only [he, decide_true] at h₁
  exact BankRoutine.runs_bind (q := bootInputBranch) h₁
    (BankRoutine.runs_returnAt InterpReg.zero BootPhase.ready (h.log.fit.2 .zero))

private theorem bootInput_runs (P : BoolTable) (cap : ℕ) (front rest post : List InterpCell)
    (L : StackLog) (r : InterpReg → ℕ) (b : Bool) :
    let pre := front ++ .bit b :: rest
    let l := logBank cap L pre post
    let K : StackLog := inputRecord P true :: inputRecord P b :: L
    BootFrame P cap pre post L r →
    r .boundary < r .input → r .input = front.length + 1 → K.width ≤ cap →
    ∃ n ≤ 155 * (l.length + 1), ∃ t, bootInput.Runs n r l .loading t (logBank cap K pre post) ∧
      BootFrame P cap pre post K t ∧ BootKeeps (Function.update r .input front.length) t := by
  intro pre l K h he hr hc
  let s := Function.update r .input front.length
  have h₁ := BankRoutine.runs_eqAt InterpReg.input .boundary
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (h.log.fit.2 .input))
  rw [decide_eq_false (Ne.symm (ne_of_lt he))] at h₁
  have h₂ := BankRoutine.runs_rewind InterpReg.input (by omega) (h.log.fit.2 .input)
  rw [hr, Nat.add_sub_cancel] at h₂
  have hsf : BootFrame P cap pre post L s := h.updateCursor (Or.inr rfl) (by
    have hlt := h.log.fit.2 .input
    rw [hr] at hlt
    omega)
  have hx : l[s .input]? = some (.bit b) := by
    simp [l, s, pre, logBank, List.append_assoc, List.getElem?_append_right]
  have h₃ := BankRoutine.runs_readAt InterpReg.input id hx
  have hc₁ : StackLog.width (inputRecord P b :: L) ≤ cap := by
    have hh := hc
    change (inputRecord P true).width + StackLog.width (inputRecord P b :: L) ≤ cap at hh
    omega
  obtain ⟨m, hm, u, h₄, huf, keep₁⟩ := bootPush_runs P cap pre post L s b hsf hc₁
  obtain ⟨j, hj, t, h₅, htf, keep₂⟩ :=
    bootPush_runs P cap pre post (inputRecord P b :: L) u true huf hc
  have h₆ := BankRoutine.runs_returnAt InterpReg.zero BootPhase.loading (htf.log.fit.2 .zero)
  have h₅₆ := BankRoutine.runs_bind (q := bootReturn .loading) h₅ h₆
  have h₄₅₆ : (bootInputCell (.bit b)).Runs (m + (j + 1)) s l .loading t
      (logBank cap K pre post) :=
    BankRoutine.runs_bind (q := bootInputTail) h₄ h₅₆
  have h₃₄₅₆ := BankRoutine.runs_bind (q := bootInputCell) h₃ h₄₅₆
  have ha : (bootInputBranch false).Runs (1 + (1 + (m + (j + 1)))) r l .loading t
      (logBank cap K pre post) :=
    BankRoutine.runs_bind (q := fun _ => (BankRoutine.readAt InterpReg.input id).bind bootInputCell)
      h₂ h₃₄₅₆
  refine ⟨1 + (1 + (1 + (m + (j + 1)))), ?_, t, BankRoutine.runs_bind (q := bootInputBranch) h₁ ha,
    htf, keep₁.trans keep₂⟩
  change m ≤ 74 * (l.length + 1) at hm
  change j ≤ 74 * ((logBank cap (inputRecord P b :: L) pre post).length + 1) at hj
  rw [logBank_length _ _ _ _ hc₁, ← logBank_length _ _ _ _ h.log.width] at hj
  change j ≤ 74 * (l.length + 1) at hj
  omega

private def bootHeader (P : BoolTable) : ℕ :=
  P.start + P.stop + P.inputStack + P.outputStack + P.yes + P.bit false + P.bit true + 4

private def bootPrefix (P : BoolTable) (slots : ℕ) : List InterpCell :=
  List.replicate (bootHeader P + slots) .blank

private def bootBefore (P : BoolTable) (slots : ℕ) (x : Word) : List InterpCell :=
  bootPrefix P slots ++ x.map InterpCell.bit

private def bootRegs (P : BoolTable) (slots n cap : ℕ) : InterpReg → ℕ
  | .key => P.inputStack
  | .pc => P.start
  | .stop => P.stop
  | .output => P.outputStack
  | .yes => P.yes
  | .bit0 => P.bit false
  | .bit1 => P.bit true
  | .high => 3
  | .target => bootHeader P
  | .source | .boundary => bootHeader P + slots
  | .input | .low => bootHeader P + slots + n
  | .root => bootHeader P + slots + n + cap
  | .row | .program => bootHeader P + slots + n + cap + 1
  | _ => 0

private theorem bootRegs_fit (P : BoolTable) (slots n cap : ℕ) (x : Word)
    (hx : x.length = n) :
    InterpFit (logBank cap [] (bootBefore P slots x) (programPost P [])).length
      (bootRegs P slots n cap) := by
  constructor
  · rfl
  · intro j
    have hwidth : StackLog.width [] ≤ cap := by simp [StackLog.width]
    rw [logBank_length _ _ _ _ hwidth]
    have hp : 1 ≤ (programPost P []).length := by simp [programPost]
    simp only [bootBefore, bootPrefix, List.length_append, List.length_replicate, List.length_map, hx]
    cases j <;> simp only [bootRegs, bootHeader] <;> omega

private theorem bootRegs_frame (P : BoolTable) (slots cap : ℕ) (x : Word) :
    BootFrame P cap (bootBefore P slots x) (programPost P []) [] (bootRegs P slots x.length cap) := by
  refine ⟨⟨bootRegs_fit P slots x.length cap x rfl, by simp [StackLog.width], ?_, ?_, rfl⟩,
    rfl, fun b => ?_⟩
  · simp [bootRegs, bootBefore, bootPrefix, StackLog.width]
  · simp [bootRegs, bootBefore, bootPrefix]
  · cases b <;> rfl

private def inputLog (P : BoolTable) (w : Word) : StackLog :=
  w.map (inputRecord P)

private def inputWidth (P : BoolTable) : ℕ :=
  P.inputStack + max (P.bit false) (P.bit true) + 3

private theorem inputRecord_width (P : BoolTable) (b : Bool) :
    (inputRecord P b).width ≤ inputWidth P := by
  cases b
  · exact Nat.add_le_add_right (Nat.add_le_add_left (le_max_left _ _) _) _
  · exact Nat.add_le_add_right (Nat.add_le_add_left (le_max_right _ _) _) _

private theorem inputLog_width (P : BoolTable) (w : Word) :
    (inputLog P w).width ≤ w.length * inputWidth P := by
  induction w with
  | nil => simp [inputLog, StackLog.width]
  | cons b w ih =>
    change (inputRecord P b).width + (inputLog P w).width ≤ (w.length + 1) * inputWidth P
    rw [Nat.succ_mul, Nat.add_comm (w.length * inputWidth P)]
    exact Nat.add_le_add (inputRecord_width P b) ih

private theorem encodePair_length (x c : Word) : (encodePair (x, c)).length = 2 * x.length + 1 + c.length := by
  unfold encodePair
  simp only [List.length_append, List.length_singleton]
  have hx : (x.flatMap fun bit => [true, bit]).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil, ih]
      omega
  rw [hx]

private def BankRoutine.mapResult {A I X Y : Type} (p : BankRoutine A I X) (f : X → Y) :
    BankRoutine A I Y where
  L := p.L
  labels := p.labels
  entry := p.entry
  code := fun k => (p.code k).map (Sum.map f id)

private theorem BankRoutine.runs_mapResult {A I X Y : Type} [DecidableEq I]
    {p : BankRoutine A I X} (f : X → Y)
    {n : ℕ} {r t : I → ℕ} {l w : List A} {x : X}
    (h : p.Runs n r l x t w) : (p.mapResult f).Runs n r l (f x) t w := by
  exact bank_path_map (ops' := (p.mapResult f).ops) (enabled' := BankRoutine.enabled)
    (Sum.map f id) id
    (by intro q m hm; cases q with
        | inl x => exact hm.elim
        | inr k => rfl)
    (by intro q m hm; cases q with
        | inl x => exact hm.elim
        | inr k => trivial) h

private theorem BankRoutine.runs_of_mapResult {A I X Y : Type} [DecidableEq I]
    {p : BankRoutine A I X} (f : X → Y)
    {n : ℕ} {r t : I → ℕ} {l w : List A} {y : Y}
    (h : (p.mapResult f).Runs n r l y t w) :
    ∃ x, f x = y ∧ p.Runs n r l x t w := by
  let g := Sum.map f (id : p.L → p.L)
  have lift {n} {v : BankConfig A I (Y ⊕ p.L)}
      (hv : Path (BankStep (p.mapResult f).ops BankRoutine.enabled) ⟨.inr p.entry, r, l⟩ n v) :
      ∃ u : BankConfig A I (X ⊕ p.L),
        Path (BankStep p.ops BankRoutine.enabled) ⟨.inr p.entry, r, l⟩ n u ∧ u.map g = v := by
    induction hv with
    | nil => exact ⟨_, .nil, rfl⟩
    | snoc _ hs ih =>
      obtain ⟨⟨q, s, a⟩, hu, rfl⟩ := ih
      obtain ⟨m, hm, hr⟩ := hs
      cases q with
      | inl x => exact hm.elim
      | inr k =>
        change ((p.code k).map g).run s a = _ at hr
        rw [BankOp.run_map] at hr
        cases he : (p.code k).run s a with
        | none => simp [he] at hr
        | some d =>
          rw [he, Option.map_some] at hr
          exact ⟨d, hu.snoc ⟨(), trivial, he⟩, Option.some.inj hr⟩
  obtain ⟨⟨q, s, a⟩, hp, he⟩ := lift h
  cases q with
  | inr k =>
    have hq := congrArg BankConfig.label he
    contradiction
  | inl x =>
    change (⟨.inl (f x), s, a⟩ : BankConfig A I (Y ⊕ p.L)) = ⟨.inl y, t, w⟩ at he
    obtain ⟨hx, hs, ha⟩ := BankConfig.mk.inj he
    cases hs
    cases ha
    exact ⟨x, Sum.inl.inj hx, hp⟩

private inductive BootChoice where
  | guess0 | guess1 | seal | input
  deriving DecidableEq

private instance : Fintype BootChoice :=
  Fintype.ofList [.guess0, .guess1, .seal, .input] (by intro q; cases q <;> simp)

private def bootRoutine : BootChoice → InterpRoutine BootPhase
  | .guess0 => bootGuess false
  | .guess1 => bootGuess true
  | .seal => bootSeal
  | .input => bootInput

private def bootValid : BootPhase → BootChoice → Prop
  | .guessing, .guess0 | .guessing, .guess1 | .guessing, .seal | .loading, .input => True
  | _, _ => False

private abbrev UnivPhase := BootPhase ⊕ InterpPhase
private abbrev UnivChoice := BootChoice ⊕ InterpChoice

private def bootExit : BootPhase → UnivPhase
  | .ready => .inr .running
  | q => .inl q

private def univRoutine (_ : UnivPhase) : UnivChoice → InterpRoutine UnivPhase
  | .inl m => (bootRoutine m).mapResult bootExit
  | .inr m => (interpRoutine m).mapResult Sum.inr

private def univValid : UnivPhase → UnivChoice → Prop
  | .inl q, .inl m => bootValid q m
  | .inr q, .inr m => interpValid q m
  | _, _ => False

private abbrev UnivLabel := BankScriptLabels univRoutine

private instance : Fintype UnivLabel := BankScript.fintype univRoutine

private abbrev univOps := BankScript.ops univRoutine InterpReg.zero
private abbrev univEnabled := BankScript.enabled (p := univRoutine) univValid
private abbrev univCalls := BankScript.calls univRoutine InterpReg.zero univValid

private def univFinal : UnivLabel → Prop
  | .inl (.inr q) => interpAccepts q
  | _ => False

private theorem boot_call {q x : BootPhase} {m : BootChoice} {n : ℕ}
    {r t : InterpReg → ℕ} {l w : List InterpCell}
    (hm : bootValid q m) (hz : r .zero < l.length)
    (h : (bootRoutine m).Runs n r l x t w) :
    Path (BankStep univOps univEnabled)
      ⟨.inl (.inl q), r, l⟩ (1 + n) ⟨.inl (bootExit x), t, w⟩ :=
  BankScript.call_complete (p := univRoutine) (valid := univValid) (zero := InterpReg.zero)
    (q := .inl q) (m := .inl m) hm hz (BankRoutine.runs_mapResult bootExit h)

private def BootStatic (j : InterpReg) : Prop :=
  j ∈ [InterpReg.target, .boundary, .pc, .row, .program, .stop, .output, .yes]

private structure BootMeta (P : BoolTable) (slots cap : ℕ) (x w : Word) (r : InterpReg → ℕ) :
    Prop where
  frame : BootFrame P cap (bootBefore P slots x) (programPost P []) (inputLog P w) r
  stable : ∀ j, BootStatic j → r j = bootRegs P slots x.length cap j

private theorem BootMeta.next {P : BoolTable} {slots cap : ℕ} {x w w' : Word}
    {r s t : InterpReg → ℕ} (h : BootMeta P slots cap x w r)
    (hf : BootFrame P cap (bootBefore P slots x) (programPost P []) (inputLog P w') t)
    (hk : BootKeeps s t) (haux : ∀ j, BootStatic j → s j = r j) :
    BootMeta P slots cap x w' t := by
  refine ⟨hf, fun j hj => (?_ : t j = s j).trans ((haux j hj).trans (h.stable j hj))⟩
  cases j <;> simp [BootStatic] at hj <;>
    exact hk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem bootStatic_update (r : InterpReg → ℕ) {i : InterpReg}
    (hi : i = .source ∨ i = .input) (n : ℕ) :
    ∀ j, BootStatic j → Function.update r i n j = r j := by
  intro j hj
  rcases hi with rfl | rfl <;> cases j <;> simp_all [BootStatic]

private theorem BootMeta.interp {P : BoolTable} {slots cap : ℕ} {x c : Word}
    {r : InterpReg → ℕ} (h : BootMeta P slots cap x (encodePair (x, c)) r) :
    InterpFrame P cap (bootBefore P slots x) [] (P.initialLog (encodePair (x, c))) [] r := by
  refine ⟨h.frame.log, h.stable .pc (by simp [BootStatic]), ?_, ?_,
    h.stable .stop (by simp [BootStatic]), h.stable .output (by simp [BootStatic]),
    h.stable .yes (by simp [BootStatic])⟩
  · simpa [bootRegs, bootBefore, bootPrefix, programTape] using h.stable .row (by simp [BootStatic])
  · simpa [bootRegs, bootBefore, bootPrefix] using h.stable .program (by simp [BootStatic])

private def bootBank (P : BoolTable) (slots cap : ℕ) (x w : Word) (q : UnivPhase)
    (r : InterpReg → ℕ) : BankConfig InterpCell InterpReg UnivPhase :=
  ⟨q, r, logBank cap (inputLog P w) (bootBefore P slots x) (programPost P [])⟩

private def bootInitial (P : BoolTable) (slots cap : ℕ) (x : Word) :
    BankConfig InterpCell InterpReg UnivPhase :=
  bootBank P slots cap x [] (.inl .guessing) (bootRegs P slots x.length cap)

private theorem boot_room (P : BoolTable) (slots cap : ℕ) (x w : Word)
    (h : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hw : w.length ≤ 2 * x.length + 1 + slots) :
    (inputLog P w).width ≤ cap :=
  (inputLog_width P w).trans ((Nat.mul_le_mul_right _ hw).trans h)

private inductive UnivView (P : BoolTable) (slots cap : ℕ) (x : Word) :
    BankConfig InterpCell InterpReg UnivPhase → Prop
  | guessing (c : Word) (r : InterpReg → ℕ)
      (hc : c.length ≤ slots) (hf : BootMeta P slots cap x c r)
      (hs : r .source = bootHeader P + (slots - c.length))
      (hi : r .input = (bootBefore P slots x).length) :
      UnivView P slots cap x (bootBank P slots cap x c (.inl .guessing) r)
  | loading (u v c : Word) (r : InterpReg → ℕ)
      (hx : u ++ v = x) (hc : c.length ≤ slots)
      (hf : BootMeta P slots cap x (encodePair (v, c)) r)
      (hi : r .input = (bootPrefix P slots).length + u.length) :
      UnivView P slots cap x (bootBank P slots cap x (encodePair (v, c)) (.inl .loading) r)
  | dead (r : InterpReg → ℕ) (w : List InterpCell) :
      UnivView P slots cap x ⟨.inl .dead, r, w⟩
  | interp (c : Word) (q : InterpPhase) (r : InterpReg → ℕ) (w : List InterpCell)
      (hc : c.length ≤ slots)
      (hf : InterpView P cap (bootBefore P slots x) [] (P.initialLog (encodePair (x, c))) ⟨q, r, w⟩) :
      UnivView P slots cap x ⟨.inr q, r, w⟩

private theorem boot_initial_view (P : BoolTable) (slots cap : ℕ) (x : Word) :
    UnivView P slots cap x (bootInitial P slots cap x) :=
  .guessing [] _ (by simp)
    ⟨bootRegs_frame P slots cap x, fun _ _ => rfl⟩ rfl (by simp [bootRegs, bootBefore, bootPrefix])

private theorem boot_guess_transition (P : BoolTable) (slots cap : ℕ) (x c : Word)
    (r : InterpReg → ℕ) (b : Bool) (hf : BootMeta P slots cap x c r)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hc : (b :: c).length ≤ slots) (hs : r .source = bootHeader P + (slots - c.length))
    (hi : r .input = (bootBefore P slots x).length) :
    let l := (bootBank P slots cap x c (.inl .guessing) r).data
    ∃ n ≤ 80 * (l.length + 1), ∃ t,
      (bootGuess b).Runs n r l .guessing t (bootBank P slots cap x (b :: c) (.inl .guessing) t).data ∧
      BootMeta P slots cap x (b :: c) t ∧
      t .source = bootHeader P + (slots - (b :: c).length) ∧
      t .input = (bootBefore P slots x).length := by
  intro l
  have he : r .target < r .source := by
    rw [hs, hf.stable .target (by simp [BootStatic])]
    change bootHeader P < bootHeader P + (slots - c.length)
    simp only [List.length_cons] at hc
    omega
  have hcap : (inputLog P (b :: c)).width ≤ cap := boot_room P slots cap x (b :: c) hroom (hc.trans (by omega))
  obtain ⟨n, hn, t, h₁, htf, hk⟩ := bootGuess_runs P cap (bootBefore P slots x) (programPost P []) (inputLog P c) r b hf.frame he hcap
  have hs' := hk .source (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hi' := hk .input (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨n, hn, t, h₁, hf.next htf hk (bootStatic_update r (Or.inl rfl) _), ?_, ?_⟩
  · simp only [Function.update_self, hs, List.length_cons] at hs' ⊢
    simp only [List.length_cons] at hc
    omega
  · simpa only [Function.update_of_ne (show InterpReg.input ≠ .source by decide), hi] using hi'

private theorem boot_seal_transition (P : BoolTable) (slots cap : ℕ) (x c : Word)
    (r : InterpReg → ℕ) (hf : BootMeta P slots cap x c r)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hc : c.length ≤ slots) (hi : r .input = (bootBefore P slots x).length) :
    let l := (bootBank P slots cap x c (.inl .guessing) r).data
    ∃ n ≤ 80 * (l.length + 1), ∃ t,
      bootSeal.Runs n r l .loading t (bootBank P slots cap x (encodePair ([], c)) (.inl .loading) t).data ∧
      BootMeta P slots cap x (encodePair ([], c)) t ∧
      t .input = (bootPrefix P slots).length + x.length := by
  intro l
  have hcap : (inputLog P (false :: c)).width ≤ cap :=
    boot_room P slots cap x (false :: c) hroom (by simp only [List.length_cons]; omega)
  obtain ⟨n, hn, t, h₁, htf, hk⟩ := bootSeal_runs P cap (bootBefore P slots x) (programPost P []) (inputLog P c) r hf.frame hcap
  refine ⟨n, hn, t, h₁, hf.next htf hk (fun _ _ => rfl), ?_⟩
  have hi' := hk .input (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [hi, bootBefore, List.length_append, List.length_map] using hi'

private theorem boot_input_transition (P : BoolTable) (slots cap : ℕ) (x u v c : Word)
    (b : Bool) (r : InterpReg → ℕ) (hx : u ++ b :: v = x)
    (hf : BootMeta P slots cap x (encodePair (v, c)) r)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hc : c.length ≤ slots) (hi : r .input = (bootPrefix P slots).length + (u ++ [b]).length) :
    let l := (bootBank P slots cap x (encodePair (v, c)) (.inl .loading) r).data
    ∃ n ≤ 155 * (l.length + 1), ∃ t,
      bootInput.Runs n r l .loading t (bootBank P slots cap x (encodePair (b :: v, c)) (.inl .loading) t).data ∧
      BootMeta P slots cap x (encodePair (b :: v, c)) t ∧
      t .input = (bootPrefix P slots).length + u.length := by
  intro l
  let front := bootPrefix P slots ++ u.map InterpCell.bit
  let rest := v.map InterpCell.bit
  have hp : front ++ .bit b :: rest = bootBefore P slots x := by
    simp [bootBefore, ← hx, front, rest, List.append_assoc]
  have he : r .boundary < r .input := by
    rw [hf.stable .boundary (by simp [BootStatic]), hi]
    simp [bootRegs, bootPrefix]
  have hi' : r .input = front.length + 1 := by simp [hi, front, Nat.add_assoc]
  have hcap : (inputLog P (encodePair (b :: v, c))).width ≤ cap := by
    apply boot_room P slots cap x _ hroom
    rw [encodePair_length, ← hx]
    simp only [List.length_cons, List.length_append]
    omega
  have hff := hf.frame
  rw [← hp] at hff
  obtain ⟨n, hn, t, h₁, htf, hk⟩ := bootInput_runs P cap front rest (programPost P [])
    (inputLog P (encodePair (v, c))) r b hff he hi' hcap
  have h₁' := h₁
  change bootInput.Runs n r
    (logBank cap (inputLog P (encodePair (v, c))) (front ++ .bit b :: rest) (programPost P []))
    .loading t
    (logBank cap (inputLog P (encodePair (b :: v, c))) (front ++ .bit b :: rest) (programPost P [])) at h₁'
  rw [hp] at h₁' htf hn
  refine ⟨n, hn, t, h₁', hf.next htf hk (bootStatic_update r (Or.inr rfl) _), ?_⟩
  have e := hk .input (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [front, Function.update_self, List.length_append, List.length_map] using e

private theorem univ_eq_output {q : UnivPhase} {m : UnivChoice}
    {n i : ℕ} {r t : InterpReg → ℕ} {l w : List InterpCell}
    {v : BankConfig InterpCell InterpReg UnivPhase} {p : UnivPhase}
    (h : (univRoutine q m).Runs n r l v.label v.regs v.data)
    (hh : (univRoutine q m).Runs i r l p t w) : v = ⟨p, t, w⟩ := by
  obtain ⟨hp, ht, hw⟩ := BankRoutine.runs_unique h hh
  cases v
  simp_all only [BankConfig.mk.injEq]

set_option maxHeartbeats 700000 in
private theorem univ_view_step {P : BoolTable} {slots cap : ℕ} {x : Word}
    {u v : BankConfig InterpCell InterpReg UnivPhase}
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hu : UnivView P slots cap x u) (hv : univCalls u v) : UnivView P slots cap x v := by
  cases hu with
  | dead r w =>
    obtain ⟨m, hm, _, _, _⟩ := hv
    cases m <;> exact hm.elim
  | guessing c r hc hf hs hi =>
    let l := (bootBank P slots cap x c (.inl .guessing) r).data
    obtain ⟨m, hm, _, i, h₁⟩ := hv
    change (univRoutine (.inl .guessing) m).Runs i r l v.label v.regs v.data at h₁
    have guess (b : Bool) (m : BootChoice) (he : bootRoutine m = bootGuess b)
        (hn : (univRoutine (.inl .guessing) (.inl m)).Runs i r l v.label v.regs v.data) :
        UnivView P slots cap x v := by
      change ((bootRoutine m).mapResult bootExit).Runs i r l v.label v.regs v.data at hn
      rw [he] at hn
      by_cases hb : (b :: c).length ≤ slots
      · obtain ⟨j, _, t, ht, htf, hsource, hinput⟩ :=
          boot_guess_transition P slots cap x c r b hf hroom hb hs hi
        have hmapped := BankRoutine.runs_mapResult bootExit ht
        obtain ⟨hlabel, hregs, hdata⟩ := BankRoutine.runs_unique hn hmapped
        cases v
        simp only [BankConfig.mk.injEq] at hlabel hregs hdata
        subst_vars
        exact .guessing (b :: c) _ hb htf hsource hinput
      · have he : r .source = r .target := by
          rw [hs, hf.stable .target (by simp [BootStatic])]
          change bootHeader P + (slots - c.length) = bootHeader P
          simp only [List.length_cons] at hb
          omega
        have hlim := bootGuess_limit P cap _ _ _ r b hf.frame he
        have hmapped := BankRoutine.runs_mapResult bootExit hlim
        obtain ⟨hlabel, hregs, hdata⟩ := BankRoutine.runs_unique hn hmapped
        cases v
        subst_vars
        exact .dead _ _
    cases m with
    | inr m => exact hm.elim
    | inl m =>
      cases m with
      | guess0 => exact guess false .guess0 rfl h₁
      | guess1 => exact guess true .guess1 rfl h₁
      | input => exact hm.elim
      | «seal» =>
        obtain ⟨j, _, t, ht, htf, hinput⟩ := boot_seal_transition P slots cap x c r hf hroom hc hi
        rw [univ_eq_output h₁ (BankRoutine.runs_mapResult bootExit ht)]
        exact .loading x [] c t (by simp) hc htf hinput
  | loading u v' c r hx hc hf hi =>
    obtain ⟨m, hm, _, i, h₁⟩ := hv
    cases m with
    | inr m => exact hm.elim
    | inl m =>
      cases m <;> try exact hm.elim
      rcases List.eq_nil_or_concat u with rfl | ⟨u, b, rfl⟩
      · simp only [List.nil_append] at hx
        subst v'
        have hb := hf.stable .boundary (by simp [BootStatic])
        have he : r .input = r .boundary := by simpa [bootPrefix, bootRegs, hb] using hi
        have hd := bootInput_done P cap _ _ _ r hf.frame he
        rw [univ_eq_output h₁ (BankRoutine.runs_mapResult bootExit hd)]
        exact .interp c .running r _ hc (.running _ [] P.program r rfl hf.interp .refl)
      · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hx
        rw [List.concat_eq_append] at hi
        obtain ⟨j, _, t, ht, htf, hinput⟩ :=
          boot_input_transition P slots cap x u v' c b r hx hf hroom hc hi
        rw [univ_eq_output h₁ (BankRoutine.runs_mapResult bootExit ht)]
        exact .loading u (b :: v') c t hx hc htf hinput
  | interp c q r w hc hf =>
    obtain ⟨m, hm, hz, n, hn⟩ := hv
    cases m with
    | inl m => exact hm.elim
    | inr m =>
      change ((interpRoutine m).mapResult Sum.inr).Runs n r w v.label v.regs v.data at hn
      obtain ⟨p, hp, ht⟩ := BankRoutine.runs_of_mapResult Sum.inr hn
      rcases v with ⟨label, t, a⟩
      change Sum.inr p = label at hp
      subst label
      exact .interp c p t a hc (interp_view_step hf ⟨m, hm, hz, n, ht⟩)

private theorem univ_sound (P : BoolTable) (slots cap : ℕ) (x : Word)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    {n : ℕ} {v : BankConfig InterpCell InterpReg UnivLabel}
    (h : Path (BankStep univOps univEnabled) (BankScript.ready (bootInitial P slots cap x)) n v)
    (ha : univFinal v.label) :
    ∃ c : Word, c.length ≤ slots ∧ ∃ k d,
      Path (LogStep P) (P.initialLog (encodePair (x, c))) k d ∧ P.accepts d.decode := by
  rcases v with ⟨label, t, w⟩
  have hlabel : label = .inl (.inr .accepted) := by
    cases label with
    | inr lbl => exact ha.elim
    | inl q =>
      cases q with
      | inl q => exact ha.elim
      | inr q =>
        exact congrArg (fun p => Sum.inl (Sum.inr p)) (show q = .accepted from ha)
  subst label
  have hc := BankScript.path_sound (p := univRoutine) (valid := univValid) (zero := InterpReg.zero)
    (d := ⟨.inr .accepted, t, w⟩) h
  have aux {v} (hp : Relation.ReflTransGen univCalls (bootInitial P slots cap x) v) :
      UnivView P slots cap x v := by
    induction hp with
    | refl => exact boot_initial_view P slots cap x
    | tail _ hs ih => exact univ_view_step hroom ih hs
  have hv := aux hc
  cases hv with
  | interp c _ _ _ hb hv =>
    cases hv with
    | terminal _ _ _ _ hterm =>
      obtain ⟨d, hd, hacc⟩ := hterm rfl
      obtain ⟨k, hk⟩ := exists_path hd
      exact ⟨c, hb, k, d, hk, hacc⟩

private abbrev univReady := BankScript.ready (p := univRoutine)

private def bootBudget (P : BoolTable) (slots cap : ℕ) (x : Word) : ℕ :=
  200 * (interpSize P cap (bootBefore P slots x) [] + 1)

private theorem bootBank_length (P : BoolTable) (slots cap : ℕ) (x w : Word) (q : UnivPhase)
    (r : InterpReg → ℕ) (hf : BootMeta P slots cap x w r) :
    (bootBank P slots cap x w q r).data.length = interpSize P cap (bootBefore P slots x) [] :=
  logBank_length _ _ _ _ hf.frame.log.width

private theorem boot_guesses_complete (P : BoolTable) (slots cap : ℕ) (x c : Word)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap) (hc : c.length ≤ slots) :
    ∃ n ≤ c.length * bootBudget P slots cap x, ∃ r,
      Path (BankStep univOps univEnabled) (univReady (bootInitial P slots cap x)) n
        (univReady (bootBank P slots cap x c (.inl .guessing) r)) ∧
      BootMeta P slots cap x c r ∧
      r .source = bootHeader P + (slots - c.length) ∧
      r .input = (bootBefore P slots x).length := by
  induction c with
  | nil =>
    exact ⟨0, by simp, _, .nil, ⟨bootRegs_frame P slots cap x, fun _ _ => rfl⟩, rfl,
      by simp [bootRegs, bootBefore, bootPrefix]⟩
  | cons b c ih =>
    have hb : c.length ≤ slots := by simp only [List.length_cons] at hc; omega
    obtain ⟨n, hn, r, hp, hf, hs, hi⟩ := ih hb
    obtain ⟨j, hj, t, ht, htf, ht₁, ht₂⟩ := boot_guess_transition P slots cap x c r b hf hroom hc hs hi
    have hpath : Path (BankStep univOps univEnabled)
        (univReady (bootBank P slots cap x c (.inl .guessing) r)) (1 + j)
        (univReady (bootBank P slots cap x (b :: c) (.inl .guessing) t)) := by
      cases b
      · exact boot_call (q := .guessing) (m := .guess0) trivial (hf.frame.log.fit.2 .zero) ht
      · exact boot_call (q := .guessing) (m := .guess1) trivial (hf.frame.log.fit.2 .zero) ht
    have hj' : 1 + j ≤ bootBudget P slots cap x := by
      rw [bootBank_length P slots cap x c (.inl .guessing) r hf] at hj
      unfold bootBudget
      omega
    refine ⟨n + (1 + j), ?_, t, hp.trans hpath, htf, ht₁, ht₂⟩
    rw [List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add hn hj'

private theorem boot_inputs_complete (P : BoolTable) (slots cap : ℕ) (x u v c : Word)
    (r : InterpReg → ℕ) (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap)
    (hc : c.length ≤ slots) (hx : u ++ v = x)
    (hf : BootMeta P slots cap x (encodePair (v, c)) r)
    (hi : r .input = (bootPrefix P slots).length + u.length) :
    ∃ n ≤ (u.length + 1) * bootBudget P slots cap x, ∃ t,
      Path (BankStep univOps univEnabled)
        (univReady (bootBank P slots cap x (encodePair (v, c)) (.inl .loading) r)) n
        (univReady (bootBank P slots cap x (encodePair (x, c)) (.inr .running) t)) ∧
      BootMeta P slots cap x (encodePair (x, c)) t := by
  induction u using List.reverseRecOn generalizing v r with
  | nil =>
    simp only [List.nil_append] at hx
    subst v
    have hb := hf.stable .boundary (by simp [BootStatic])
    have he : r .input = r .boundary := by simpa [bootPrefix, bootRegs, hb] using hi
    have hd := bootInput_done P cap _ _ _ r hf.frame he
    have hcost : 3 ≤ (List.length ([] : Word) + 1) * bootBudget P slots cap x := by
      simp [bootBudget]
      omega
    exact ⟨3, hcost, r, boot_call (q := .loading) (m := .input) trivial (hf.frame.log.fit.2 .zero) hd, hf⟩
  | append_singleton u b ih =>
    simp only [List.append_assoc, List.singleton_append] at hx
    obtain ⟨j, hj, t, ht, htf, hinput⟩ :=
      boot_input_transition P slots cap x u v c b r hx hf hroom hc hi
    obtain ⟨n, hn, s, hp, hs⟩ := ih (b :: v) t hx htf hinput
    have hpath := boot_call (m := .input) (q := .loading) trivial
      (hf.frame.log.fit.2 .zero) ht
    have hj' : 1 + j ≤ bootBudget P slots cap x := by
      rw [bootBank_length P slots cap x (encodePair (v, c)) (.inl .loading) r hf] at hj
      unfold bootBudget
      omega
    refine ⟨1 + j + n, ?_, s, hpath.trans hp, hs⟩
    simp only [List.length_append, List.length_singleton, Nat.succ_mul]
    rw [Nat.add_mul, Nat.one_mul] at hn
    omega

private theorem boot_complete (P : BoolTable) (slots cap : ℕ) (x c : Word)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap) (hc : c.length ≤ slots) :
    ∃ n ≤ (slots + x.length + 2) * bootBudget P slots cap x, ∃ t,
      Path (BankStep univOps univEnabled) (univReady (bootInitial P slots cap x)) n
        (univReady (bootBank P slots cap x (encodePair (x, c)) (.inr .running) t)) ∧
      BootMeta P slots cap x (encodePair (x, c)) t := by
  obtain ⟨n, hn, r, hr, hf, _, hi⟩ := boot_guesses_complete P slots cap x c hroom hc
  obtain ⟨j, hj, t, ht, htf, hinput⟩ := boot_seal_transition P slots cap x c r hf hroom hc hi
  obtain ⟨k, hk, s, hp, hs⟩ := boot_inputs_complete P slots cap x x [] c t hroom hc
    (by simp) htf hinput
  have hpath := boot_call (m := .seal) (q := .guessing) trivial (hf.frame.log.fit.2 .zero) ht
  have hj' : 1 + j ≤ bootBudget P slots cap x := by
    rw [bootBank_length P slots cap x c (.inl .guessing) r hf] at hj
    unfold bootBudget
    omega
  refine ⟨n + (1 + j) + k, ?_, s, (hr.trans hpath).trans hp, hs⟩
  have h := Nat.add_le_add (Nat.add_le_add (hn.trans (Nat.mul_le_mul_right _ hc)) hj') hk
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_succ, Nat.mul_zero, Nat.zero_add] at h ⊢
  omega

private theorem BankOp.map_map {A I Q P T : Type} (op : BankOp A I Q)
    (f : Q → P) (g : P → T) : (op.map f).map g = op.map (g ∘ f) := by
  cases op <;> rfl

private def interpIntoUniv : InterpLabel → UnivLabel
  | .inl q => .inl (.inr q)
  | .inr ⟨q, m, k⟩ => .inr ⟨.inr q, .inr m, k⟩

private theorem interp_path_lift {u v : BankConfig InterpCell InterpReg InterpLabel} {n : ℕ}
    (h : Path (BankStep interpOps interpEnabled) u n v) :
    Path (BankStep univOps univEnabled) (u.map interpIntoUniv) n (v.map interpIntoUniv) := by
  apply bank_path_map (g := Sum.inr) (f := interpIntoUniv) _ _ h
  · intro q m hm
    cases q with
    | inl q => rfl
    | inr t =>
      rcases t with ⟨q, m', k⟩
      let op := (interpRoutine m').code k
      let f : InterpPhase ⊕ (interpRoutine m').L → UnivPhase ⊕ (interpRoutine m').L :=
        Sum.map Sum.inr id
      let g : UnivPhase ⊕ (interpRoutine m').L → UnivLabel :=
        BankScript.embed (p := univRoutine) (.inr q) (.inr m')
      let h : InterpPhase ⊕ (interpRoutine m').L → InterpLabel :=
        BankScript.embed (p := fun _ : InterpPhase => interpRoutine) q m'
      change (op.map f).map g = (op.map h).map interpIntoUniv
      rw [BankOp.map_map op f g, BankOp.map_map op h interpIntoUniv]
      apply congrArg (fun a => op.map a)
      funext a
      cases a <;> rfl
  · intro q m hm
    cases q <;> exact hm

private abbrev UnivState := GapPhase (SweepControl UnivLabel UnivChoice)
private abbrev univDelta := bankRules univOps univEnabled
private abbrev univAccept : UnivState → Prop := acceptGap (sweepAccept univFinal)

private def univConfig (P : BoolTable) (slots cap : ℕ) (x : Word) :
    Config InterpAlphabet UnivState :=
  compileGap (readyBank (univReady (bootInitial P slots cap x)) [])

private theorem univ_machine_sound (P : BoolTable) (slots cap : ℕ) (x : Word)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P ≤ cap) (fuel : ℕ)
    (h : Accepted univDelta univAccept (univConfig P slots cap x) fuel) :
    ∃ c : Word, c.length ≤ slots ∧ ∃ k d,
      Path (LogStep P) (P.initialLog (encodePair (x, c))) k d ∧ P.accepts d.decode := by
  obtain ⟨_, _, hp, ha⟩ := bank_accept_sound h
  exact univ_sound P slots cap x hroom hp ha

private def univFuel (P : BoolTable) (slots cap steps : ℕ) (x : Word) : ℕ :=
  let size := interpSize P cap (bootBefore P slots x) []
  ((slots + x.length + 2) * bootBudget P slots cap x +
    (steps * (P.program.length + 2) + 1) * rowBudget size) * (6 * (size + 2))

private theorem univ_machine_complete (P : BoolTable) (slots cap steps : ℕ) (x c : Word)
    (hroom : (2 * x.length + 1 + slots) * inputWidth P + steps * P.growth ≤ cap)
    (hc : c.length ≤ slots) {n : ℕ} {t : LogCfg}
    (hn : n ≤ steps) (h : Path (LogStep P) (P.initialLog (encodePair (x, c))) n t)
    (ha : P.accepts t.decode) :
    Accepted univDelta univAccept (univConfig P slots cap x) (univFuel P slots cap steps x) := by
  have hroom' : (2 * x.length + 1 + slots) * inputWidth P ≤ cap := by omega
  obtain ⟨k, hk, r, hp, hf⟩ := boot_complete P slots cap x c hroom' hc
  have hinit : (P.initialLog (encodePair (x, c))).2.width + n * P.growth ≤ cap := by
    apply le_trans _ hroom
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ hn)
    change (inputLog P (encodePair (x, c))).width ≤ _
    apply (inputLog_width P _).trans
    apply Nat.mul_le_mul_right
    rw [encodePair_length]
    omega
  obtain ⟨j, hj, v, hv, ha'⟩ := interp_complete P cap (bootBefore P slots x) [] h ha hinit
    [] P.program r rfl hf.interp
  have combined :
      Path (BankStep univOps univEnabled) (univReady (bootInitial P slots cap x))
        (k + j) (v.map interpIntoUniv) :=
    hp.trans (interp_path_lift hv)
  obtain ⟨i, hi, hz⟩ := bank_path_complete combined []
  have hw : (univReady (bootInitial P slots cap x)).data.length =
      interpSize P cap (bootBefore P slots x) [] := by
    exact logBank_length _ _ _ _ (by simp [inputLog, StackLog.width])
  rw [hw] at hi
  refine ⟨i, hi.trans (Nat.mul_le_mul_right _ (Nat.add_le_add hk ?_)), _, hz, ?_⟩
  · apply hj.trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  · change univFinal (interpIntoUniv v.label)
    rw [ha']
    rfl

private def univCapacity (P : BoolTable) (slots steps n : ℕ) : ℕ :=
  (2 * n + 1 + slots) * inputWidth P + steps * P.growth

private noncomputable def univReduction {N : ℕ} (e : Letter InterpAlphabet UnivState ≃ Fin N)
    (P : BoolTable) (slots steps : Polynomial ℕ) (x : Word) : Word :=
  let s := slots.eval x.length
  let t := steps.eval x.length
  let cap := univCapacity P s t x.length
  let u := initialized (univConfig P s cap x) 0 (univFuel P s cap t x)
  encodePair (coded e u, coded e (List.replicate u.length .win))

private theorem bankCells_constMask {A I : Type} (r : I → ℕ) (start : ℕ)
    (l : List A) (mask : I → Bool)
    (h : ∀ k, start ≤ k → k < start + l.length → ∀ j, decide (k < r j) = mask j) :
    bankCells r start l = l.map (fun a => (a, mask)) := by
  induction l generalizing start with
  | nil => rfl
  | cons a l ih =>
    have he : bankCell r start a = (a, mask) :=
      congrArg (fun m => (a, m)) (funext (h start le_rfl (by simp)))
    have ht : ∀ k, start + 1 ≤ k → k < start + 1 + l.length →
        ∀ j, decide (k < r j) = mask j := by
      intro k hlo hhi j
      exact h k (by omega) (by simp only [List.length_cons]; omega) j
    simp only [bankCells, List.map_cons, he, ih (start + 1) ht]

private def univTapeHeader (P : BoolTable) : List InterpAlphabet :=
  none :: (bankCells (bootRegs P 0 0 0) 0 (List.replicate (bootHeader P) .blank)).map some

private def univTapeSlot (P : BoolTable) : InterpAlphabet :=
  some (bankCell (bootRegs P 1 1 1) (bootHeader P) .blank)

private def univTapeBit (P : BoolTable) (b : Bool) : InterpAlphabet :=
  some (bankCell (bootRegs P 0 1 1) (bootHeader P) (.bit b))

private def univTapeBlank (P : BoolTable) : InterpAlphabet :=
  some (bankCell (bootRegs P 0 0 1) (bootHeader P) .blank)

private def univTapeTail (P : BoolTable) : List InterpAlphabet :=
  some (bankCell (bootRegs P 0 0 0) (bootHeader P) .boundary) ::
    ((programPost P []).map unmarkedCell ++ [none])

private theorem univ_config_layout (P : BoolTable) (s cap : ℕ) (x : Word) :
    (univConfig P s cap x).after =
      univTapeHeader P ++ List.replicate s (univTapeSlot P) ++
        x.map (univTapeBit P) ++ List.replicate cap (univTapeBlank P) ++ univTapeTail P := by
  let n := x.length
  let h := bootHeader P
  let r := bootRegs P s n cap
  let i := h + s
  let j := i + n
  let k := j + cap
  have head : bankCells r 0 (List.replicate h InterpCell.blank) =
      bankCells (bootRegs P 0 0 0) 0 (List.replicate h .blank) := by
    apply bankCells_congr
    intro z hz a
    simp only [List.length_replicate, Nat.zero_add] at hz ⊢
    cases a <;> simp only [r, n, h, bootRegs] at hz ⊢ <;> omega
  have slots : (bankCells r h (List.replicate s InterpCell.blank)).map some =
      List.replicate s (univTapeSlot P) := by
    rw [bankCells_constMask r h _ (bankCell (bootRegs P 1 1 1) h InterpCell.blank).2]
    · simp [univTapeSlot, h, bankCell]
    intro z hz₀ hz₁ a
    apply Bool.decide_congr
    simp only [List.length_replicate] at hz₁
    cases a <;> simp only [r, h, n, bootRegs, bootHeader] at hz₀ hz₁ ⊢ <;> omega
  have input : (bankCells r i (x.map InterpCell.bit)).map some = x.map (univTapeBit P) := by
    rw [bankCells_constMask r i _ (bankCell (bootRegs P 0 1 1) h InterpCell.blank).2]
    · simp [univTapeBit, h, bankCell, Function.comp_def]
    intro z hz₀ hz₁ a
    apply Bool.decide_congr
    simp only [List.length_map] at hz₁
    cases a <;> simp only [r, i, h, n, bootRegs, bootHeader] at hz₀ hz₁ ⊢ <;> omega
  have room : (bankCells r j (List.replicate cap InterpCell.blank)).map some =
      List.replicate cap (univTapeBlank P) := by
    rw [bankCells_constMask r j _ (bankCell (bootRegs P 0 0 1) h InterpCell.blank).2]
    · simp [univTapeBlank, h, bankCell]
    intro z hz₀ hz₁ a
    apply Bool.decide_congr
    simp only [List.length_replicate] at hz₁
    cases a <;> simp only [r, i, j, h, n, bootRegs, bootHeader] at hz₀ hz₁ ⊢ <;> omega
  have boundary : bankCell r k InterpCell.boundary =
      bankCell (bootRegs P 0 0 0) h InterpCell.boundary := by
    unfold bankCell
    congr 1
    funext a
    apply Bool.decide_congr
    cases a <;> simp only [r, i, j, k, h, n, bootRegs, bootHeader] <;> omega
  have program : (bankCells r (k + 1) (programPost P [])).map some =
      (programPost P []).map unmarkedCell := by
    rw [bankCells_constMask r (k + 1) _ (fun _ => false)]
    · simp [unmarkedCell, Function.comp_def]
    intro z hz _ a
    apply decide_eq_false
    cases a <;> simp only [r, i, j, k, h, n, bootRegs, bootHeader] at hz ⊢ <;> omega
  have hd : (bootInitial P s cap x).data =
      List.replicate h .blank ++ (List.replicate s .blank ++
        (x.map InterpCell.bit ++ (List.replicate cap .blank ++
          .boundary :: programPost P []))) := by
    simp only [bootInitial, bootBank, bootBefore, bootPrefix, inputLog, logBank, logData,
      StackLog.width, StackLog.tape, h, List.map_nil, List.sum_nil, Nat.sub_zero,
      List.flatMap_nil, List.append_nil, List.replicate_add, List.append_assoc]
  change bankTape r (bootInitial P s cap x).data ++ [none] = _
  rw [hd]
  simp only [bankTape, bankCells_append, List.length_replicate, List.length_map, Nat.zero_add,
    List.map_append, List.cons_append, List.append_assoc]
  change none :: ((bankCells r 0 (List.replicate h .blank)).map some ++
    ((bankCells r h (List.replicate s .blank)).map some ++
      ((bankCells r i (x.map InterpCell.bit)).map some ++
        ((bankCells r j (List.replicate cap .blank)).map some ++
          ((bankCells r k (.boundary :: programPost P [])).map some ++ [none]))))) = _
  simp only [head, slots, input, room, bankCells, boundary, List.map_cons, program,
    univTapeHeader, univTapeTail, List.cons_append, List.append_assoc, h]

private noncomputable def univCapacityPoly (P : BoolTable) (slots steps : Polynomial ℕ) :
    Polynomial ℕ :=
  (2 * Polynomial.X + 1 + slots) * Polynomial.C (inputWidth P) +
    steps * Polynomial.C P.growth

private noncomputable def univSizePoly (P : BoolTable) (slots cap : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.C (bootHeader P) + slots + Polynomial.X + cap + 1 +
    Polynomial.C (programPost P []).length

private noncomputable def univFuelPoly (P : BoolTable) (slots steps size : Polynomial ℕ) :
    Polynomial ℕ :=
  ((slots + Polynomial.X + 2) * (200 * (size + 1)) +
    (steps * Polynomial.C (P.program.length + 2) + 1) * (160 * (size + 1) * (size + 1))) *
    (6 * (size + 2))

private theorem univCapacityPoly_eval (P : BoolTable) (slots steps : Polynomial ℕ) (n : ℕ) :
    (univCapacityPoly P slots steps).eval n = univCapacity P (slots.eval n) (steps.eval n) n := by
  simp [univCapacityPoly, univCapacity]

private theorem univSizePoly_eval (P : BoolTable) (slots cap : Polynomial ℕ) (x : Word) :
    (univSizePoly P slots cap).eval x.length =
      interpSize P (cap.eval x.length) (bootBefore P (slots.eval x.length) x) [] := by
  simp [univSizePoly, interpSize, bootBefore, bootPrefix, Nat.add_assoc]

private theorem univFuelPoly_eval (P : BoolTable) (slots steps cap : Polynomial ℕ) (x : Word) :
    (univFuelPoly P slots steps (univSizePoly P slots cap)).eval x.length =
      univFuel P (slots.eval x.length) (cap.eval x.length) (steps.eval x.length) x := by
  simp only [univFuelPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, univSizePoly_eval,
    univFuel, bootBudget, rowBudget]

private theorem univ_initialized_length (P : BoolTable) (s cap t : ℕ) (x : Word) :
    (initialized (univConfig P s cap x) 0 (univFuel P s cap t x)).length =
      interpSize P cap (bootBefore P s x) [] + 3 + univFuel P s cap t x := by
  have h : (bootInitial P s cap x).data.length = interpSize P cap (bootBefore P s x) [] :=
    logBank_length _ _ _ _ (by simp [inputLog, StackLog.width])
  unfold initialized univConfig compileGap readyBank
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_replicate, bankTape, bankCells_length, Nat.zero_add, Nat.add_zero]
  change 1 + ((bootInitial P s cap x).data.length + 1 + 1) + univFuel P s cap t x = _
  omega

private theorem univ_reduction_polytime {N : ℕ} (e : Letter InterpAlphabet UnivState ≃ Fin N)
    (P : BoolTable) (slots steps : Polynomial ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (univReduction e P slots steps)) := by
  let cap := univCapacityPoly P slots steps
  let size := univSizePoly P slots cap
  let fuel := univFuelPoly P slots steps size
  let b := fun a => block (e a)
  let pack := fun a => pairPrefix (b a)
  let cell := fun a => pack (Letter.cell a)
  let start : UnivState := .run (.ready (.inl (.inl .guessing)))
  let before : List PadChunk :=
    [⟨0, [], pack (.ready start) ++ (univTapeHeader P).flatMap cell⟩,
      ⟨slots, cell (univTapeSlot P), []⟩]
  let after : List PadChunk :=
    [⟨cap, cell (univTapeBlank P), (univTapeTail P).flatMap cell⟩,
      ⟨fuel, pack .fuel, [false]⟩,
      ⟨size + 3 + fuel, b .win, []⟩]
  have he : univReduction e P slots steps =
      paddedStream before after (fun z => cell (univTapeBit P z)) := by
    funext x
    let cfg := univConfig P (slots.eval x.length) (cap.eval x.length) x
    let u := initialized cfg 0 (fuel.eval x.length)
    have hcap : cap.eval x.length = univCapacity P (slots.eval x.length)
        (steps.eval x.length) x.length := univCapacityPoly_eval P slots steps _
    have hfuel : fuel.eval x.length = univFuel P (slots.eval x.length) (cap.eval x.length)
        (steps.eval x.length) x := univFuelPoly_eval P slots steps cap x
    have hlen : u.length = size.eval x.length + 3 + fuel.eval x.length := by
      dsimp only [u, cfg, size]
      rw [hfuel, univSizePoly_eval, univ_initialized_length]
    have hu : u = [.ready start] ++ cfg.after.map Letter.cell ++
        List.replicate (fuel.eval x.length) .fuel := by
      simp [u, initialized, show cfg.before = [] by rfl, show cfg.state = start by rfl]
    have hp : pairPrefix (coded e u) = u.flatMap pack := by
      simp only [pairPrefix, coded, List.flatMap_assoc, pack, b]
    have hw : coded e (List.replicate u.length .win) = blocks u.length (b .win) := by
      simp only [coded, List.flatMap_replicate, blocks, b]
    have hraw : univReduction e P slots steps x =
        encodePair (coded e u, coded e (List.replicate u.length .win)) := by
      simp only [univReduction, u, cfg, hcap, hfuel]
    rw [hraw]
    change pairPrefix (coded e u) ++ [false] ++ coded e (List.replicate u.length .win) = _
    rw [hp, hw, hlen, hu, show cfg.after = _ from univ_config_layout P _ _ x]
    simp only [paddedStream, before, after, padWord, PadChunk.word, Polynomial.eval_zero,
      Polynomial.eval_add, Polynomial.eval_ofNat, blocks, List.replicate_zero, List.flatten_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_replicate,
      List.flatMap_map, Function.comp_def, cell, List.nil_append, List.append_nil,
      List.append_assoc]
  rw [he]
  exact paddedStream_polytime before after _

private theorem solutionAux :
    ∃ R : Rules, (∀ rule ∈ R, rule.1.length = rule.2.length) ∧
      NPComplete (ReachabilityLanguage R) := by
  let e := Fintype.equivFin (Letter InterpAlphabet UnivState)
  let R := binaryRules e univDelta univAccept
  have hlen := binaryRules_length e univDelta univAccept
  refine ⟨R, hlen, ?_, ?_⟩
  · exact reachability_inNP hlen (fun _ _ h => binary_bounded e h) (verifier_polytime _ hlen)
  · intro K hK
    obtain ⟨P, slots, steps, hP⟩ := inNP_logTable hK
    refine ⟨univReduction e P slots steps, univ_reduction_polytime e P slots steps, ?_⟩
    intro x
    let s := slots.eval x.length
    let t := steps.eval x.length
    let cap := univCapacity P s t x.length
    have hr : univReduction e P slots steps x ∈ ReachabilityLanguage R ↔
        Accepted univDelta univAccept (univConfig P s cap x) (univFuel P s cap t x) := by
      unfold univReduction
      rw [encoded_membership, binary_reach_iff e, clocked_simulation]
    rw [hr]
    constructor
    · intro hx
      obtain ⟨c, hc, n, hn, v, hv, ha⟩ := (hP x).1 hx
      exact univ_machine_complete P s cap t x c le_rfl hc hn hv ha
    · intro hx
      have hroom : (2 * x.length + 1 + s) * inputWidth P ≤ cap := Nat.le_add_right _ _
      obtain ⟨c, hc, n, v, hv, ha⟩ := univ_machine_sound P s cap x hroom _ hx
      exact (hP x).2 c n v hc hv ha

end OMA.Mo186369

theorem OMA.solution : type_of% @OMA.S_mo_186369.main := by
  exact OMA.Mo186369.solutionAux
