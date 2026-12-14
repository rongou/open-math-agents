import OMAStatements.S_mo_496393

-- Crux: for every game x with isNumber x, if for every n : ℕ we have
-- gameLT (natGame n) x, then isNumber (halfGame x), for every m : ℕ we have
-- gameLT (natGame m) (halfGame x), and gameLT (addGames (halfGame x) oneGame) x.

namespace Mo496393Proof

open OMA.S_mo_496393

local instance : LE PGame := ⟨gameLE⟩
local instance : LT PGame := ⟨gameLT⟩
local instance : Add PGame := ⟨addGames⟩
local instance : Neg PGame := ⟨negGame⟩
local instance : Sub PGame := ⟨subGames⟩
local instance : Zero PGame := ⟨zeroGame⟩
local instance : One PGame := ⟨oneGame⟩

private def Left (a x : PGame) : Prop :=
  match x with
  | .cut L _ l _ => ∃ i : L, l i = a

private def Right (a x : PGame) : Prop :=
  match x with
  | .cut _ R _ r => ∃ i : R, r i = a

private theorem moveWf : WellFounded (fun a x => Left a x ∨ Right a x) := by
  constructor
  intro x
  induction x with
  | cut L R l r il ir =>
    constructor
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact il i
    · exact ir i

private theorem gameInduction {motive : PGame → Prop} (x : PGame)
    (step : ∀ x, (∀ a, Left a x → motive a) → (∀ b, Right b x → motive b) → motive x) :
    motive x :=
  moveWf.induction x (fun x ih => step x (fun a ha => ih a (Or.inl ha))
    (fun b hb => ih b (Or.inr hb)))

private theorem compare_flip (x y : PGame) :
    (compareGames x y).1 = (compareGames y x).2 ∧
    (compareGames x y).2 = (compareGames y x).1 := by
  induction x generalizing y with
  | cut L R l r il ir =>
    induction y with
    | cut A B a b ia ib =>
      have hL (i : L) := (il i (.cut A B a b)).2
      have hR (j : R) := (ir j (.cut A B a b)).1
      have hA (i : A) := (ia i).1
      have hB (j : B) := (ib j).2
      constructor
      · change ((∀ i : L, ¬ (compareGames (l i) (.cut A B a b)).2) ∧
          ∀ j : B, ¬ (compareGames (.cut L R l r) (b j)).2) =
          ((∀ i : L, ¬ (compareGames (.cut A B a b) (l i)).1) ∧
          ∀ j : B, ¬ (compareGames (b j) (.cut L R l r)).1)
        simp only [hL, hB]
      · change ((∀ i : A, ¬ (compareGames (.cut L R l r) (a i)).1) ∧
          ∀ j : R, ¬ (compareGames (r j) (.cut A B a b)).1) =
          ((∀ i : A, ¬ (compareGames (a i) (.cut L R l r)).2) ∧
          ∀ j : R, ¬ (compareGames (.cut A B a b) (r j)).2)
        simp only [hA, hR]

private theorem compare_symm (x y : PGame) :
    (compareGames x y).2 = (compareGames y x).1 :=
  (compare_flip x y).2

private theorem cle (x y : PGame) :
    x ≤ y ↔ (∀ a, Left a x → ¬ y ≤ a) ∧ (∀ b, Right b y → ¬ b ≤ x) := by
  cases x with
  | cut L R l r =>
    cases y with
    | cut A B a b =>
      change ((∀ i : L, ¬ (compareGames (l i) (.cut A B a b)).2) ∧
        (∀ j : B, ¬ (compareGames (.cut L R l r) (b j)).2)) ↔ _
      simp only [compare_symm]
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨fun _ ⟨i, hi⟩ => hi ▸ hl i, fun _ ⟨j, hj⟩ => hj ▸ hr j⟩
      · rintro ⟨hl, hr⟩
        exact ⟨fun i => hl _ ⟨i, rfl⟩, fun j => hr _ ⟨j, rfl⟩⟩

private theorem not_le_left {x a : PGame} (ha : Left a x) (h : a ≤ a) : ¬ x ≤ a :=
  fun hx => (cle x a).1 hx |>.1 a ha h

private theorem not_right_le {x b : PGame} (hb : Right b x) (h : b ≤ b) : ¬ b ≤ x :=
  fun hx => (cle b x).1 hx |>.2 b hb h

private theorem gle_refl (x : PGame) : x ≤ x := by
  induction x using gameInduction with
  | step x il ir =>
    exact (cle x x).2 ⟨fun a ha => not_le_left ha (il a ha),
      fun b hb => not_right_le hb (ir b hb)⟩

private theorem transStep {x y z : PGame}
    (hl : ∀ a, Left a x → y ≤ z → z ≤ a → y ≤ a)
    (hr : ∀ b, Right b z → b ≤ x → x ≤ y → b ≤ y) :
    x ≤ y → y ≤ z → x ≤ z := by
  intro hxy hyz
  exact (cle x z).2
    ⟨fun a ha hza => (cle x y).1 hxy |>.1 a ha (hl a ha hyz hza),
     fun b hb hbx => (cle y z).1 hyz |>.2 b hb (hr b hb hbx hxy)⟩

-- Replacing an endpoint by an option rotates the comparison triple.
private theorem cyclicTrans (x y z : PGame) :
    (x ≤ y → y ≤ z → x ≤ z) ∧
    (y ≤ z → z ≤ x → y ≤ x) ∧ (z ≤ x → x ≤ y → z ≤ y) := by
  induction x using gameInduction generalizing y z with
  | step x il ir =>
    induction y using gameInduction generalizing z with
    | step y jl jr =>
      induction z using gameInduction with
      | step z kl kr =>
        exact ⟨transStep (fun a ha => (il a ha y z).2.1) (fun b hb => (kr b hb).2.2),
          transStep (fun a ha => (jl a ha z).2.2) (fun b hb => (ir b hb y z).1),
          transStep (fun a ha => (kl a ha).1) (fun b hb => (jr b hb z).2.1)⟩

private theorem gle_trans {x y z : PGame} : x ≤ y → y ≤ z → x ≤ z :=
  (cyclicTrans x y z).1

private theorem gnot_left {x a : PGame} (ha : Left a x) : ¬ x ≤ a :=
  not_le_left ha (gle_refl a)

private theorem gnot_right {x a : PGame} (ha : Right a x) : ¬ a ≤ x :=
  not_right_le ha (gle_refl a)

private theorem left_add (a x y : PGame) :
    Left a (x + y) ↔ (∃ b, Left b x ∧ b + y = a) ∨ (∃ b, Left b y ∧ x + b = a) := by
  cases x with
  | cut L R l r =>
    cases y with
    | cut A B s t =>
      change (∃ i : L ⊕ A, Sum.elim (fun i => l i + PGame.cut A B s t)
        (fun j => PGame.cut L R l r + s j) i = a) ↔
        (∃ b, (∃ i : L, l i = b) ∧ b + PGame.cut A B s t = a) ∨
          (∃ b, (∃ j : A, s j = b) ∧ PGame.cut L R l r + b = a)
      constructor
      · rintro ⟨i | j, h⟩
        · exact Or.inl ⟨l i, ⟨i, rfl⟩, h⟩
        · exact Or.inr ⟨s j, ⟨j, rfl⟩, h⟩
      · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩

private theorem right_add (a x y : PGame) :
    Right a (x + y) ↔ (∃ b, Right b x ∧ b + y = a) ∨ (∃ b, Right b y ∧ x + b = a) := by
  cases x with
  | cut L R l r =>
    cases y with
    | cut A B s t =>
      change (∃ i : R ⊕ B, Sum.elim (fun i => r i + PGame.cut A B s t)
        (fun j => PGame.cut L R l r + t j) i = a) ↔
        (∃ b, (∃ i : R, r i = b) ∧ b + PGame.cut A B s t = a) ∨
          (∃ b, (∃ j : B, t j = b) ∧ PGame.cut L R l r + b = a)
      constructor
      · rintro ⟨i | j, h⟩
        · exact Or.inl ⟨r i, ⟨i, rfl⟩, h⟩
        · exact Or.inr ⟨t j, ⟨j, rfl⟩, h⟩
      · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩

private theorem left_neg (a x : PGame) :
    Left a (-x) ↔ ∃ b, Right b x ∧ -b = a := by
  cases x with
  | cut L R l r =>
    change (∃ i : R, -r i = a) ↔ ∃ b, (∃ i : R, r i = b) ∧ -b = a
    exact ⟨fun ⟨i, h⟩ => ⟨r i, ⟨i, rfl⟩, h⟩, fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩⟩

private theorem right_neg (a x : PGame) :
    Right a (-x) ↔ ∃ b, Left b x ∧ -b = a := by
  cases x with
  | cut L R l r =>
    change (∃ i : L, -l i = a) ↔ ∃ b, (∃ i : L, l i = b) ∧ -b = a
    exact ⟨fun ⟨i, h⟩ => ⟨l i, ⟨i, rfl⟩, h⟩, fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩⟩

private theorem addOrderStep (x y z : PGame)
    (hl : ∀ a, Left a x → (y + z ≤ a + z ↔ y ≤ a))
    (hr : ∀ b, Right b y → (b + z ≤ x + z ↔ b ≤ x))
    (hzl : ∀ c, Left c z → (x + c ≤ y + c ↔ x ≤ y))
    (hzr : ∀ d, Right d z → (x + d ≤ y + d ↔ x ≤ y)) :
    x + z ≤ y + z ↔ x ≤ y := by
  constructor
  · intro h
    apply (cle x y).2
    exact ⟨fun a ha hya => (cle _ _).1 h |>.1 (a + z)
        ((left_add _ _ _).2 (Or.inl ⟨a, ha, rfl⟩)) ((hl a ha).2 hya),
      fun b hb hbx => (cle _ _).1 h |>.2 (b + z)
        ((right_add _ _ _).2 (Or.inl ⟨b, hb, rfl⟩)) ((hr b hb).2 hbx)⟩
  · intro h
    apply (cle _ _).2
    constructor
    · intro a ha
      rcases (left_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fun hyb => (cle _ _).1 h |>.1 b hb ((hl b hb).1 hyb)
      · intro hyc
        exact (cle _ _).1 hyc |>.1 (y + c)
          ((left_add _ _ _).2 (Or.inr ⟨c, hc, rfl⟩)) ((hzl c hc).2 h)
    · intro a ha
      rcases (right_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩
      · exact fun hbx => (cle _ _).1 h |>.2 b hb ((hr b hb).1 hbx)
      · intro hdx
        exact (cle _ _).1 hdx |>.2 (x + d)
          ((right_add _ _ _).2 (Or.inr ⟨d, hd, rfl⟩)) ((hzr d hd).2 h)

private theorem addOrder (x y z : PGame) :
    (x + z ≤ y + z ↔ x ≤ y) ∧ (y + z ≤ x + z ↔ y ≤ x) := by
  induction x using gameInduction generalizing y z with
  | step x il ir =>
    induction y using gameInduction generalizing z with
    | step y jl jr =>
      induction z using gameInduction with
      | step z kl kr =>
        exact ⟨addOrderStep x y z (fun a ha => (il a ha y z).2)
          (fun b hb => (jr b hb z).2) (fun c hc => (kl c hc).1) (fun d hd => (kr d hd).1),
          addOrderStep y x z (fun a ha => (jl a ha z).1)
          (fun b hb => (ir b hb y z).1) (fun c hc => (kl c hc).2) (fun d hd => (kr d hd).2)⟩

private theorem negOrderStep (x y : PGame)
    (hl : ∀ a, Left a x → (-a ≤ -y ↔ y ≤ a))
    (hr : ∀ b, Right b y → (-x ≤ -b ↔ b ≤ x)) :
    -y ≤ -x ↔ x ≤ y := by
  constructor
  · intro h
    exact (cle x y).2
      ⟨fun a ha hya => (cle _ _).1 h |>.2 (-a)
        ((right_neg _ _).2 ⟨a, ha, rfl⟩) ((hl a ha).2 hya),
       fun b hb hbx => (cle _ _).1 h |>.1 (-b)
        ((left_neg _ _).2 ⟨b, hb, rfl⟩) ((hr b hb).2 hbx)⟩
  · intro h
    apply (cle _ _).2
    constructor
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := (left_neg _ _).1 ha
      exact fun hnb => (cle _ _).1 h |>.2 b hb ((hr b hb).1 hnb)
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := (right_neg _ _).1 hb
      exact fun hna => (cle _ _).1 h |>.1 a ha ((hl a ha).1 hna)

private theorem negOrderPair (x y : PGame) :
    (-y ≤ -x ↔ x ≤ y) ∧ (-x ≤ -y ↔ y ≤ x) := by
  induction x using gameInduction generalizing y with
  | step x il ir =>
    induction y using gameInduction with
    | step y jl jr =>
      exact ⟨negOrderStep x y (fun a ha => (il a ha y).2) (fun b hb => (jr b hb).2),
        negOrderStep y x (fun a ha => (jl a ha).1) (fun b hb => (ir b hb y).1)⟩

private theorem negOrder (x y : PGame) : -y ≤ -x ↔ x ≤ y :=
  (negOrderPair x y).1

private def Same (x y : PGame) : Prop := x ≤ y ∧ y ≤ x

private theorem sameRefl (x : PGame) : Same x x := ⟨gle_refl x, gle_refl x⟩

private theorem Same.symm {x y : PGame} (h : Same x y) : Same y x := ⟨h.2, h.1⟩

private theorem Same.trans {x y z : PGame} (h : Same x y) (k : Same y z) : Same x z :=
  ⟨gle_trans h.1 k.1, gle_trans k.2 h.2⟩

private theorem le_of_moves {x y : PGame}
    (hl : ∀ a, Left a x → ∃ b, Left b y ∧ Same a b)
    (hr : ∀ b, Right b y → ∃ a, Right a x ∧ Same a b) : x ≤ y := by
  apply (cle x y).2
  constructor
  · intro a ha hya
    obtain ⟨b, hb, hab⟩ := hl a ha
    exact gnot_left hb (gle_trans hya hab.1)
  · intro b hb hbx
    obtain ⟨a, ha, hab⟩ := hr b hb
    exact gnot_right ha (gle_trans hab.1 hbx)

private theorem equiv_of_moves {x y : PGame}
    (hl : ∀ a, Left a x → ∃ b, Left b y ∧ Same a b)
    (hl' : ∀ b, Left b y → ∃ a, Left a x ∧ Same b a)
    (hr : ∀ a, Right a x → ∃ b, Right b y ∧ Same a b)
    (hr' : ∀ b, Right b y → ∃ a, Right a x ∧ Same b a) : Same x y :=
  ⟨le_of_moves hl (fun b hb => by
      obtain ⟨a, ha, h⟩ := hr' b hb
      exact ⟨a, ha, h.symm⟩),
   le_of_moves hl' (fun a ha => by
      obtain ⟨b, hb, h⟩ := hr a ha
      exact ⟨b, hb, h.symm⟩)⟩

private theorem commMoves {M : PGame → PGame → Prop}
    (move : ∀ a x y : PGame,
      M a (x + y) ↔ (∃ b, M b x ∧ b + y = a) ∨ (∃ b, M b y ∧ x + b = a))
    {x y : PGame} (hx : ∀ a, M a x → Same (a + y) (y + a))
    (hy : ∀ b, M b y → Same (x + b) (b + x)) :
    ∀ a, M a (x + y) → ∃ b, M b (y + x) ∧ Same a b := by
  intro a ha
  rcases (move _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨y + b, (move _ _ _).2 (Or.inr ⟨b, hb, rfl⟩), hx b hb⟩
  · exact ⟨c + x, (move _ _ _).2 (Or.inl ⟨c, hc, rfl⟩), hy c hc⟩

private theorem gadd_comm (x y : PGame) : Same (x + y) (y + x) := by
  induction x using gameInduction generalizing y with
  | step x il ir =>
    induction y using gameInduction with
    | step y jl jr =>
      apply equiv_of_moves
      · exact commMoves left_add (fun a ha => il a ha y) jl
      · exact commMoves left_add (fun b hb => (jl b hb).symm) (fun a ha => (il a ha y).symm)
      · exact commMoves right_add (fun a ha => ir a ha y) jr
      · exact commMoves right_add (fun b hb => (jr b hb).symm) (fun a ha => (ir a ha y).symm)

private theorem gadd_mono {x y z w : PGame} (h : x ≤ y) (k : z ≤ w) : x + z ≤ y + w := by
  have h₁ : x + z ≤ y + z := (addOrder x y z).1.2 h
  have h₂ : y + z ≤ y + w := gle_trans (gadd_comm y z).1
    (gle_trans ((addOrder z w y).1.2 k) (gadd_comm w y).1)
  exact gle_trans h₁ h₂

private theorem noLeftZero (a : PGame) : ¬ Left a 0 := by
  rintro ⟨i, _⟩
  exact i.elim

private theorem noRightZero (a : PGame) : ¬ Right a 0 := by
  rintro ⟨i, _⟩
  exact i.elim

private theorem zeroMoves {M : PGame → PGame → Prop}
    (move : ∀ a x y : PGame,
      M a (x + y) ↔ (∃ b, M b x ∧ b + y = a) ∨ (∃ b, M b y ∧ x + b = a))
    (empty : ∀ a, ¬ M a 0) (x : PGame) (ih : ∀ a, M a x → Same (a + 0) a) :
    (∀ a, M a (x + 0) → ∃ b, M b x ∧ Same a b) ∧
    (∀ b, M b x → ∃ a, M a (x + 0) ∧ Same b a) := by
  constructor
  · intro a ha
    rcases (move _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, _⟩
    · exact ⟨b, hb, ih b hb⟩
    · exact (empty b hb).elim
  · intro b hb
    exact ⟨b + 0, (move _ _ _).2 (Or.inl ⟨b, hb, rfl⟩), (ih b hb).symm⟩

private theorem gadd_zero (x : PGame) : Same (x + 0) x := by
  induction x using gameInduction with
  | step x il ir =>
    have hl := zeroMoves left_add noLeftZero x il
    have hr := zeroMoves right_add noRightZero x ir
    exact equiv_of_moves hl.1 hl.2 hr.1 hr.2

private theorem assocMoves {M : PGame → PGame → Prop}
    (move : ∀ a x y : PGame,
      M a (x + y) ↔ (∃ b, M b x ∧ b + y = a) ∨ (∃ b, M b y ∧ x + b = a))
    {x y z : PGame}
    (hx : ∀ a, M a x → Same ((a + y) + z) (a + (y + z)))
    (hy : ∀ b, M b y → Same ((x + b) + z) (x + (b + z)))
    (hz : ∀ c, M c z → Same ((x + y) + c) (x + (y + c))) :
    (∀ a, M a ((x + y) + z) → ∃ b, M b (x + (y + z)) ∧ Same a b) ∧
    (∀ b, M b (x + (y + z)) → ∃ a, M a ((x + y) + z) ∧ Same b a) := by
  constructor
  · intro a ha
    rcases (move _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases (move _ _ _).1 hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact ⟨d + (y + z), (move _ _ _).2 (Or.inl ⟨d, hd, rfl⟩), hx d hd⟩
      · exact ⟨x + (d + z), (move _ _ _).2 (Or.inr
          ⟨d + z, (move _ _ _).2 (Or.inl ⟨d, hd, rfl⟩), rfl⟩), hy d hd⟩
    · exact ⟨x + (y + c), (move _ _ _).2 (Or.inr
        ⟨y + c, (move _ _ _).2 (Or.inr ⟨c, hc, rfl⟩), rfl⟩), hz c hc⟩
  · intro a ha
    rcases (move _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨(b + y) + z, (move _ _ _).2 (Or.inl
        ⟨b + y, (move _ _ _).2 (Or.inl ⟨b, hb, rfl⟩), rfl⟩), (hx b hb).symm⟩
    · rcases (move _ _ _).1 hc with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact ⟨(x + d) + z, (move _ _ _).2 (Or.inl
          ⟨x + d, (move _ _ _).2 (Or.inr ⟨d, hd, rfl⟩), rfl⟩), (hy d hd).symm⟩
      · exact ⟨(x + y) + d, (move _ _ _).2 (Or.inr ⟨d, hd, rfl⟩), (hz d hd).symm⟩

private theorem gadd_assoc (x y z : PGame) : Same ((x + y) + z) (x + (y + z)) := by
  induction x using gameInduction generalizing y z with
  | step x il ir =>
    induction y using gameInduction generalizing z with
    | step y jl jr =>
      induction z using gameInduction with
      | step z kl kr =>
        have hl := assocMoves left_add (fun a ha => il a ha y z) (fun b hb => jl b hb z) kl
        have hr := assocMoves right_add (fun a ha => ir a ha y z) (fun b hb => jr b hb z) kr
        exact equiv_of_moves hl.1 hl.2 hr.1 hr.2

private theorem gadd_neg (x : PGame) : Same (x + -x) 0 := by
  induction x using gameInduction with
  | step x il ir =>
    constructor
    · apply (cle _ _).2
      refine ⟨?_, fun a ha => (noRightZero a ha).elim⟩
      intro a ha h
      rcases (left_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact (cle _ _).1 h |>.2 (b + -b)
          ((right_add _ _ _).2 (Or.inr ⟨-b, (right_neg _ _).2 ⟨b, hb, rfl⟩, rfl⟩))
          (il b hb).1
      · obtain ⟨b, hb, rfl⟩ := (left_neg _ _).1 hc
        exact (cle _ _).1 h |>.2 (b + -b)
          ((right_add _ _ _).2 (Or.inl ⟨b, hb, rfl⟩)) (ir b hb).1
    · apply (cle _ _).2
      refine ⟨fun a ha => (noLeftZero a ha).elim, ?_⟩
      intro a ha h
      rcases (right_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact (cle _ _).1 h |>.1 (b + -b)
          ((left_add _ _ _).2 (Or.inr ⟨-b, (left_neg _ _).2 ⟨b, hb, rfl⟩, rfl⟩))
          (ir b hb).2
      · obtain ⟨b, hb, rfl⟩ := (right_neg _ _).1 hc
        exact (cle _ _).1 h |>.1 (b + -b)
          ((left_add _ _ _).2 (Or.inl ⟨b, hb, rfl⟩)) (il b hb).2

private def gameSetoid : Setoid PGame where
  r := Same
  iseqv := ⟨sameRefl, Same.symm, Same.trans⟩

private structure Value where
  rep : Quotient gameSetoid

private def val (x : PGame) : Value := ⟨Quotient.mk gameSetoid x⟩

private theorem valueInduction {motive : Value → Prop} (x : Value)
    (step : ∀ a : PGame, motive (val a)) : motive x := by
  cases x with
  | mk q => exact Quotient.inductionOn q step

private theorem val_eq {x y : PGame} : val x = val y ↔ Same x y :=
  ⟨fun h => @Quotient.exact PGame gameSetoid x y (congrArg Value.rep h),
    fun h => congrArg Value.mk (@Quotient.sound PGame gameSetoid x y h)⟩

private def valueAdd (x y : Value) : Value :=
  Quotient.liftOn₂ x.rep y.rep (fun a b => val (a + b))
    (fun _ _ _ _ ha hb => val_eq.2 ⟨gadd_mono ha.1 hb.1, gadd_mono ha.2 hb.2⟩)

private def valueNeg (x : Value) : Value :=
  Quotient.liftOn x.rep (fun a => val (-a))
    (fun a b h => val_eq.2 ⟨(negOrder b a).2 h.2, (negOrder a b).2 h.1⟩)

private theorem valueComm (x y : Value) : valueAdd x y = valueAdd y x := by
  induction x using valueInduction with
  | step a =>
    induction y using valueInduction with
    | step b => exact val_eq.2 (gadd_comm a b)

private theorem valueAssoc (x y z : Value) :
    valueAdd (valueAdd x y) z = valueAdd x (valueAdd y z) := by
  induction x using valueInduction with
  | step a =>
    induction y using valueInduction with
    | step b =>
      induction z using valueInduction with
      | step c => exact val_eq.2 (gadd_assoc a b c)

private theorem valueZero (x : Value) : valueAdd x (val 0) = x := by
  induction x using valueInduction with
  | step a => exact val_eq.2 (gadd_zero a)

private theorem valueNegCancel (x : Value) : valueAdd (valueNeg x) x = val 0 := by
  rw [valueComm]
  induction x using valueInduction with
  | step a => exact val_eq.2 (gadd_neg a)

local instance : Zero Value := ⟨val 0⟩
local instance : Add Value := ⟨valueAdd⟩
local instance : Neg Value := ⟨valueNeg⟩

private local instance : AddCommGroup Value where
  add := valueAdd
  add_assoc := valueAssoc
  zero := val 0
  zero_add x := (valueComm _ _).trans (valueZero x)
  add_zero := valueZero
  neg := valueNeg
  neg_add_cancel := valueNegCancel
  add_comm := valueComm
  nsmul := nsmulRec
  zsmul := zsmulRec

private def valueLE (x y : Value) : Prop :=
  Quotient.liftOn₂ x.rep y.rep gameLE (fun a b c d hac hbd => propext
    ⟨fun h => gle_trans hac.2 (gle_trans h hbd.1),
     fun h => gle_trans hac.1 (gle_trans h hbd.2)⟩)

private local instance : PartialOrder Value where
  le := valueLE
  lt x y := valueLE x y ∧ ¬ valueLE y x
  le_refl x := valueInduction (motive := fun a => valueLE a a) x gle_refl
  le_trans x y z := by
    induction x using valueInduction with
    | step a =>
      induction y using valueInduction with
      | step b =>
        induction z using valueInduction with
        | step c => exact gle_trans
  le_antisymm x y := by
    induction x using valueInduction with
    | step a =>
      induction y using valueInduction with
      | step b => exact fun h k => val_eq.2 ⟨h, k⟩

private theorem valueAddOrder (x y z : Value) :
    valueLE (valueAdd x z) (valueAdd y z) ↔ valueLE x y := by
  induction x using valueInduction with
  | step a =>
    induction y using valueInduction with
    | step b =>
      induction z using valueInduction with
      | step c => exact (addOrder a b c).1

private local instance : IsOrderedCancelAddMonoid Value where
  add_le_add_left x y h z := (valueAddOrder x y z).2 h
  le_of_add_le_add_left x y z h := by
    change valueLE (valueAdd x y) (valueAdd x z) at h
    rw [valueComm x y, valueComm x z] at h
    exact (valueAddOrder y z x).1 h

private theorem val_le {x y : PGame} : val x ≤ val y ↔ x ≤ y := Iff.rfl

private theorem val_lt {x y : PGame} : val x < val y ↔ x < y := Iff.rfl

private theorem val_add (x y : PGame) : val (x + y) = val x + val y := rfl

private theorem val_sub (x y : PGame) : val (x - y) = val x - val y := rfl

private theorem number_iff (x : PGame) :
    isNumber x ↔ (∀ a, Left a x → ∀ b, Right b x → a < b) ∧
      (∀ a, Left a x → isNumber a) ∧ (∀ b, Right b x → isNumber b) := by
  cases x with
  | cut L R l r =>
    change ((∀ i : L, ∀ j : R, l i < r j) ∧
      (∀ i : L, isNumber (l i)) ∧ (∀ j : R, isNumber (r j))) ↔ _
    constructor
    · rintro ⟨h, hl, hr⟩
      exact ⟨fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ => hi ▸ hj ▸ h i j,
        fun _ ⟨i, hi⟩ => hi ▸ hl i, fun _ ⟨j, hj⟩ => hj ▸ hr j⟩
    · rintro ⟨h, hl, hr⟩
      exact ⟨fun i j => h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩,
        fun i => hl _ ⟨i, rfl⟩, fun j => hr _ ⟨j, rfl⟩⟩

private theorem number_bounds (x : PGame) : isNumber x →
    (∀ a, Left a x → a < x) ∧ (∀ b, Right b x → x < b) := by
  induction x using gameInduction with
  | step x il ir =>
    intro hx
    obtain ⟨h, hl, hr⟩ := (number_iff x).1 hx
    constructor
    · intro a ha
      have hn := gnot_left ha
      refine ⟨(cle a x).2 ⟨?_, fun b hb => (h a ha b hb).2⟩, hn⟩
      intro b hb hxb
      exact hn (gle_trans hxb ((il a ha (hl a ha)).1 b hb).1)
    · intro b hb
      have hn := gnot_right hb
      refine ⟨(cle x b).2 ⟨fun a ha => (h a ha b hb).2, ?_⟩, hn⟩
      intro a ha hax
      exact hn (gle_trans ((ir b hb (hr b hb)).2 a ha).1 hax)

private theorem number_total {x y : PGame} (hx : isNumber x) (hy : isNumber y) :
    x ≤ y ∨ y ≤ x := by
  classical
  by_cases h : x ≤ y
  · exact Or.inl h
  · apply Or.inr
    by_contra hn
    apply h
    exact (cle x y).2
      ⟨fun a ha hya => hn (gle_trans hya ((number_bounds x hx).1 a ha).1),
       fun b hb hbx => hn (gle_trans ((number_bounds y hy).2 b hb).1 hbx)⟩

private theorem number_add (x y : PGame) : isNumber x → isNumber y → isNumber (x + y) := by
  induction x using gameInduction generalizing y with
  | step x il ir =>
    induction y using gameInduction with
    | step y jl jr =>
      intro hx hy
      obtain ⟨_, hxl, hxr⟩ := (number_iff x).1 hx
      obtain ⟨_, hyl, hyr⟩ := (number_iff y).1 hy
      have hl (a : PGame) (ha : Left a (x + y)) : val a < val (x + y) := by
        rcases (left_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · simpa only [val_add] using add_lt_add_left (val_lt.2 ((number_bounds x hx).1 b hb)) (val y)
        · simpa only [val_add] using add_lt_add_right (val_lt.2 ((number_bounds y hy).1 b hb)) (val x)
      have hr (a : PGame) (ha : Right a (x + y)) : val (x + y) < val a := by
        rcases (right_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · simpa only [val_add] using add_lt_add_left (val_lt.2 ((number_bounds x hx).2 b hb)) (val y)
        · simpa only [val_add] using add_lt_add_right (val_lt.2 ((number_bounds y hy).2 b hb)) (val x)
      apply (number_iff _).2
      refine ⟨fun a ha b hb => val_lt.1 ((hl a ha).trans (hr b hb)), ?_, ?_⟩
      · intro a ha
        rcases (left_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · exact il b hb y (hxl b hb) hy
        · exact jl b hb hx (hyl b hb)
      · intro a ha
        rcases (right_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · exact ir b hb y (hxr b hb) hy
        · exact jr b hb hx (hyr b hb)

private theorem number_neg (x : PGame) : isNumber x → isNumber (-x) := by
  induction x using gameInduction with
  | step x il ir =>
    intro hx
    obtain ⟨h, hl, hr⟩ := (number_iff x).1 hx
    apply (number_iff _).2
    constructor
    · intro a ha b hb
      obtain ⟨r, hr', rfl⟩ := (left_neg _ _).1 ha
      obtain ⟨l, hl', rfl⟩ := (right_neg _ _).1 hb
      exact ⟨(negOrder l r).2 (h l hl' r hr').1, fun h' =>
        (h l hl' r hr').2 ((negOrder r l).1 h')⟩
    · constructor
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := (left_neg _ _).1 ha
        exact ir b hb (hr b hb)
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := (right_neg _ _).1 ha
        exact il b hb (hl b hb)

private theorem left_half (a x : PGame) :
    Left a (halfGame x) ↔ (∃ b, Left b x ∧ halfGame b = a) ∨
      (∃ b, Right b x ∧ x + halfGame b - b = a) := by
  cases x with
  | cut L R l r =>
    constructor
    · rintro ⟨i | j, h⟩
      · exact Or.inl ⟨l i, ⟨i, rfl⟩, h⟩
      · exact Or.inr ⟨r j, ⟨j, rfl⟩, h⟩
    · rintro (⟨_, ⟨i, rfl⟩, h⟩ | ⟨_, ⟨j, rfl⟩, h⟩)
      · exact ⟨Sum.inl i, h⟩
      · exact ⟨Sum.inr j, h⟩

private theorem right_half (a x : PGame) :
    Right a (halfGame x) ↔ (∃ b, Left b x ∧ x + halfGame b - b = a) ∨
      (∃ b, Right b x ∧ halfGame b = a) := by
  cases x with
  | cut L R l r =>
    constructor
    · rintro ⟨i | j, h⟩
      · exact Or.inl ⟨l i, ⟨i, rfl⟩, h⟩
      · exact Or.inr ⟨r j, ⟨j, rfl⟩, h⟩
    · rintro (⟨_, ⟨i, rfl⟩, h⟩ | ⟨_, ⟨j, rfl⟩, h⟩)
      · exact ⟨Sum.inl i, h⟩
      · exact ⟨Sum.inr j, h⟩

private theorem strict_of_double {a b : PGame} (ha : isNumber a) (hb : isNumber b)
    (h : val a + val a < val b + val b) : a < b := by
  have hn : ¬ b ≤ a := fun hba => h.not_ge (add_le_add (val_le.2 hba) (val_le.2 hba))
  exact ⟨(number_total ha hb).resolve_right hn, hn⟩

private theorem double_sub_lt {a x : Value} (h : x < a + a) : (x - a) + (x - a) < x := by
  calc
    (x - a) + (x - a) = (x + x) - (a + a) := by abel
    _ < (x + x) - x := sub_lt_sub_left h _
    _ = x := by abel

private theorem lt_double_sub {a x : Value} (h : a + a < x) : x < (x - a) + (x - a) := by
  calc
    x = (x + x) - x := by abel
    _ < (x + x) - (a + a) := sub_lt_sub_left h _
    _ = (x - a) + (x - a) := by abel

private theorem le_of_bounds {x y : PGame}
    (hl : ∀ a, Left a x → val a < val y)
    (hr : ∀ b, Right b y → val x < val b) : val x ≤ val y :=
  val_le.2 ((cle x y).2
    ⟨fun a ha h => (hl a ha).not_ge (val_le.2 h),
      fun b hb h => (hr b hb).not_ge (val_le.2 h)⟩)

private theorem half_spec (x : PGame) : isNumber x →
    isNumber (halfGame x) ∧ val (halfGame x) + val (halfGame x) = val x := by
  induction x using gameInduction with
  | step x il ir =>
    intro hx
    obtain ⟨_, hxl, hxr⟩ := (number_iff x).1 hx
    obtain ⟨hbelow, habove⟩ := number_bounds x hx
    have leftIH (a : PGame) (ha : Left a x) := il a ha (hxl a ha)
    have rightIH (b : PGame) (hb : Right b x) := ir b hb (hxr b hb)
    have cross (a : PGame) (h : val (halfGame a) + val (halfGame a) = val a) :
        val (x + halfGame a - a) = val x - val (halfGame a) := by
      rw [val_sub, val_add, ← h]
      abel
    have crossNumber (a : PGame) (ha : isNumber a) (hh : isNumber (halfGame a)) :
        isNumber (x + halfGame a - a) :=
      number_add _ _ (number_add _ _ hx hh) (number_neg a ha)
    -- Each option of the half cut is paired with an opposite option whose
    -- value adds to it to give the value of x.
    have leftData (a : PGame) (ha : Left a (halfGame x)) :
        isNumber a ∧ val a + val a < val x ∧
        ∃ b, Right b (halfGame x) ∧ val a + val b = val x := by
      rcases (left_half _ _).1 ha with ⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩
      · obtain ⟨hn, hd⟩ := leftIH l hl
        refine ⟨hn, by rw [hd]; exact val_lt.2 (hbelow l hl), x + halfGame l - l,
          (right_half _ _).2 (Or.inl ⟨l, hl, rfl⟩), ?_⟩
        rw [cross l hd]
        abel
      · obtain ⟨hn, hd⟩ := rightIH r hr
        have h : val x < val (halfGame r) + val (halfGame r) := by
          rw [hd]
          exact val_lt.2 (habove r hr)
        refine ⟨crossNumber r (hxr r hr) hn, ?_, halfGame r,
          (right_half _ _).2 (Or.inr ⟨r, hr, rfl⟩), ?_⟩
        · rw [cross r hd]
          exact double_sub_lt h
        · rw [cross r hd]
          abel
    have rightData (b : PGame) (hb : Right b (halfGame x)) :
        isNumber b ∧ val x < val b + val b ∧
        ∃ a, Left a (halfGame x) ∧ val a + val b = val x := by
      rcases (right_half _ _).1 hb with ⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩
      · obtain ⟨hn, hd⟩ := leftIH l hl
        have h : val (halfGame l) + val (halfGame l) < val x := by
          rw [hd]
          exact val_lt.2 (hbelow l hl)
        refine ⟨crossNumber l (hxl l hl) hn, ?_, halfGame l,
          (left_half _ _).2 (Or.inl ⟨l, hl, rfl⟩), ?_⟩
        · rw [cross l hd]
          exact lt_double_sub h
        · rw [cross l hd]
          abel
      · obtain ⟨hn, hd⟩ := rightIH r hr
        refine ⟨hn, by rw [hd]; exact val_lt.2 (habove r hr), x + halfGame r - r,
          (left_half _ _).2 (Or.inr ⟨r, hr, rfl⟩), ?_⟩
        rw [cross r hd]
        abel
    have hh : isNumber (halfGame x) := (number_iff _).2
      ⟨fun a ha b hb => strict_of_double (leftData a ha).1 (rightData b hb).1
        ((leftData a ha).2.1.trans (rightData b hb).2.1),
        fun a ha => (leftData a ha).1, fun b hb => (rightData b hb).1⟩
    obtain ⟨hhl, hhr⟩ := number_bounds _ hh
    have lowerSum (a : PGame) (ha : Left a (halfGame x)) :
        val a + val (halfGame x) < val x := by
      obtain ⟨b, hb, he⟩ := (leftData a ha).2.2
      rw [← he]
      exact add_lt_add_right (val_lt.2 (hhr b hb)) _
    have upperSum (b : PGame) (hb : Right b (halfGame x)) :
        val x < val (halfGame x) + val b := by
      obtain ⟨a, ha, he⟩ := (rightData b hb).2.2
      rw [← he]
      exact add_lt_add_left (val_lt.2 (hhl a ha)) _
    refine ⟨hh, le_antisymm ?_ ?_⟩
    · change val (halfGame x + halfGame x) ≤ val x
      apply le_of_bounds
      · intro a ha
        rcases (left_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · simpa only [val_add] using lowerSum b hb
        · simpa only [val_add, add_comm (val (halfGame x)) (val b)] using lowerSum b hb
      · intro b hb
        have h := val_lt.2 (hhr (halfGame b) ((right_half _ _).2 (Or.inr ⟨b, hb, rfl⟩)))
        rw [val_add, ← (rightIH b hb).2]
        exact add_lt_add h h
    · change val x ≤ val (halfGame x + halfGame x)
      apply le_of_bounds
      · intro a ha
        have h := val_lt.2 (hhl (halfGame a) ((left_half _ _).2 (Or.inl ⟨a, ha, rfl⟩)))
        rw [val_add, ← (leftIH a ha).2]
        exact add_lt_add h h
      · intro a ha
        rcases (right_add _ _ _).1 ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · simpa only [val_add, add_comm (val b) (val (halfGame x))] using upperSum b hb
        · simpa only [val_add] using upperSum b hb

private theorem number_cut {L R : Type} {l : L → PGame} {r : R → PGame}
    (hl : ∀ i, isNumber (l i)) (hr : ∀ j, isNumber (r j))
    (h : ∀ i j, val (l i) < val (r j)) : isNumber (.cut L R l r) :=
  ⟨fun i j => val_lt.1 (h i j), hl, hr⟩

private theorem number_zero : isNumber (0 : PGame) :=
  number_cut (fun i : PEmpty => i.elim) (fun i : PEmpty => i.elim)
    (fun (i : PEmpty) _ => i.elim)

private theorem number_one : isNumber (1 : PGame) :=
  number_cut (fun _ : Unit => number_zero) (fun i : PEmpty => i.elim)
    (fun _ (i : PEmpty) => i.elim)

private theorem one_pos : (0 : Value) < val (1 : PGame) :=
  val_lt.2 ((number_bounds _ number_one).1 0 ⟨(), rfl⟩)

private theorem nat_number (n : ℕ) : isNumber (natGame n) := by
  induction n with
  | zero => exact number_zero
  | succ n ih => exact number_add _ _ ih number_one

private theorem val_nat_succ (n : ℕ) :
    val (natGame (n + 1)) = val (natGame n) + val (1 : PGame) := rfl

private theorem val_nat_one : val (natGame 1) = val (1 : PGame) := by
  rw [val_nat_succ]
  exact zero_add _

private theorem val_nat_add (m n : ℕ) :
    val (natGame (m + n)) = val (natGame m) + val (natGame n) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [Nat.add_succ, val_nat_succ, ih, val_nat_succ, add_assoc]

private def AboveNaturals (x : PGame) : Prop :=
  ∀ m : ℕ, val (natGame m) < val x

private theorem half_infinite {x : PGame} (hx : isNumber x) (hi : AboveNaturals x) :
    isNumber (halfGame x) ∧ AboveNaturals (halfGame x) ∧
      val (halfGame x) + val (1 : PGame) < val x := by
  obtain ⟨hn, he⟩ := half_spec x hx
  have hinf : AboveNaturals (halfGame x) := by
    intro m
    apply val_lt.2
    apply strict_of_double (nat_number m) hn
    rw [← val_nat_add, he]
    exact hi (m + m)
  refine ⟨hn, hinf, ?_⟩
  calc
    val (halfGame x) + val (1 : PGame) < val (halfGame x) + val (halfGame x) :=
      add_lt_add_right (val_nat_one ▸ hinf 1) _
    _ = val x := he

private theorem dyadic_spec {x : PGame} (hx : isNumber x) (hi : AboveNaturals x) (n : ℕ) :
    isNumber (dyadicScale x n) ∧ AboveNaturals (dyadicScale x n) := by
  induction n with
  | zero => exact ⟨hx, hi⟩
  | succ n ih =>
    have h := half_infinite ih.1 ih.2
    exact ⟨h.1, h.2.1⟩

private theorem left_omega (n m : ℕ) : Left (natGame m) (omegaAtDyadic n) := by
  cases n <;> exact ⟨m, rfl⟩

private theorem omega_spec (n : ℕ) : isNumber (omegaAtDyadic n) ∧ AboveNaturals (omegaAtDyadic n) := by
  induction n with
  | zero =>
    have hn : isNumber (omegaAtDyadic 0) :=
      number_cut nat_number (fun j : PEmpty => j.elim) (fun _ (j : PEmpty) => j.elim)
    exact ⟨hn, fun m => val_lt.2 ((number_bounds _ hn).1 _ (left_omega 0 m))⟩
  | succ n ih =>
    have h (j : ℕ) := dyadic_spec ih.1 ih.2 j
    have hn : isNumber (omegaAtDyadic (n + 1)) :=
      number_cut nat_number (fun j => (h j).1) (fun i j => (h j).2 i)
    exact ⟨hn, fun m => val_lt.2 ((number_bounds _ hn).1 _ (left_omega (n + 1) m))⟩

-- The right option at index 1 is half of the preceding monomial.
private theorem omega_below_half (n : ℕ) :
    val (omegaAtDyadic (n + 1)) < val (halfGame (omegaAtDyadic n)) :=
  val_lt.2 ((number_bounds _ (omega_spec (n + 1)).1).2 _ ⟨1, rfl⟩)

private theorem log_number : isNumber logOmega :=
  number_cut nat_number (fun j => (omega_spec j).1) (fun i j => (omega_spec j).2 i)

private theorem shifted_log_lower (m : ℕ) : val (natGame m) < val (logOmega - 1) := by
  have h : val (natGame (m + 1)) < val logOmega :=
    val_lt.2 ((number_bounds _ log_number).1 _ ⟨m + 1, rfl⟩)
  rw [val_sub, lt_sub_iff_add_lt, ← val_nat_succ]
  exact h

private theorem shifted_log_upper (n : ℕ) : val (logOmega + 1) < val (omegaAtDyadic n) := by
  have h : val logOmega < val (omegaAtDyadic (n + 1)) :=
    val_lt.2 ((number_bounds _ log_number).2 _ ⟨n + 1, rfl⟩)
  have hg := half_infinite (omega_spec n).1 (omega_spec n).2
  rw [val_add]
  exact (add_lt_add_left (h.trans (omega_below_half n)) _).trans hg.2.2

private theorem shift_cut_eq {x : PGame}
    (hl : ∀ a, Left a x → val a ≤ val (x - 1))
    (hr : ∀ b, Right b x → val (x + 1) ≤ val b) :
    Same x (.cut Unit Unit (fun _ => x - 1) (fun _ => x + 1)) := by
  let c := PGame.cut Unit Unit (fun _ => x - 1) (fun _ => x + 1)
  have hSub : val (x - 1) < val x := by
    rw [val_sub]
    exact sub_lt_self _ one_pos
  have hAdd : val x < val (x + 1) := by
    rw [val_add]
    exact lt_add_of_pos_right _ one_pos
  change Same x c
  constructor
  · apply (cle x c).2
    constructor
    · intro a ha hca
      exact (cle c a).1 hca |>.1 (x - 1) ⟨(), rfl⟩ (val_le.1 (hl a ha))
    · rintro _ ⟨_, rfl⟩
      exact fun h => hAdd.not_ge (val_le.2 h)
  · apply (cle c x).2
    constructor
    · rintro _ ⟨_, rfl⟩
      exact fun h => hSub.not_ge (val_le.2 h)
    · intro b hb hbc
      exact (cle b c).1 hbc |>.2 (x + 1) ⟨(), rfl⟩ (val_le.1 (hr b hb))

private theorem log_shift_eq :
    Same logOmega (.cut Unit Unit (fun _ => logOmega - 1) (fun _ => logOmega + 1)) :=
  shift_cut_eq
    (fun _ ⟨m, hm⟩ => hm ▸ (shifted_log_lower m).le)
    (fun _ ⟨m, hm⟩ => hm ▸ (shifted_log_upper m).le)

end Mo496393Proof

open OMA.S_mo_496393 Mo496393Proof in
theorem OMA.solution : type_of% @OMA.S_mo_496393.main := by
  exact ⟨log_number, log_shift_eq.1, log_shift_eq.2⟩
