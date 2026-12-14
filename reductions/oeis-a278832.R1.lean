import OMAStatements.S_oeis_a278832

/-
# A finite reduction for A278832, with a two-point bound

The formalization is by @mbilenko03. The relevance of quiet promotions
and the candidate game for the plateau were discussed by @ckpxgfnksd-max:
https://github.com/lefttosolve2/open-math-agents/pull/228890#issuecomment-7606554051

We establish the following facts directly from the rules in the statement.
* Black cannot increase the material difference. A quiet move from a
  live maximizing prefix limits the possible drop to two, since any
  quiet promotion can be changed to a knight promotion without exposing
  Black's king. A quiet non-promotion gives equality outright.
* The global cap is 103, or at most 102 if a black pawn is still present.
* No black promotion can occur before ply ten. Every reachable game
  has length at most 19350 plies, from a decreasing pawn-and-piece count
  and the 150-ply clock. We do not need a sharp bound on game length.
* A single reachable position at 247 plies with full clock and score
  103 implies the exact maximum at each ply from 97 to 247 by rewinding.

The first task is to certify that endpoint. The other two are finite
odd-ply comparisons restricted to the remaining promotion case. They
involve no supremum and require no search of successor positions.
-/

namespace OMA.R_oeis_a278832_R1
open OMA.S_oeis_a278832
open Finset
open scoped Classical
/- Board accounting. Use one identity for arbitrary square weights,
specialized below to material, promotion potential and remaining moves. -/
private lemma change_square (w : Square → Option Piece → ℤ) (b : Board)
    (a : Square) (pc : Option Piece) :
    (∑ s : Square, w s (Function.update b a pc s)) =
      (∑ s : Square, w s (b s)) - w a (b a) + w a pc := by
  have eq : ∑ s ∈ univ.erase a, w s (Function.update b a pc s) =
      ∑ s ∈ univ.erase a, w s (b s) := by
    apply sum_congr rfl
    exact fun s hs => congrArg _ (Function.update_of_ne (mem_erase.mp hs).1 _ _)
  rw [← sum_erase_add _ _ (mem_univ a),eq,Function.update_self]
  rw [← sum_erase_add univ (fun s => w s (b s)) (mem_univ a)]
  ring

private lemma rook_shift (w : Square → Option Piece → ℤ) (empty : ∀ s, w s none=0)
    (rook : ∀ a b col, w a (some ⟨col,.rook⟩) = w b (some ⟨col,.rook⟩))
    {b : Board} {x y : Square} {c : Color} (start : b x=some ⟨c,.rook⟩) (finish : b y=none) :
    (∑ s : Square, w s (Function.update (Function.update b x none) y (some ⟨c,.rook⟩) s)) =
      ∑ s : Square, w s (b s) := by
  have ne : y ≠ x := by rintro rfl; rw [finish] at start; contradiction
  rw [change_square,change_square,Function.update_of_ne ne,start,finish,empty,empty,rook x y]
  ring

private lemma king_cases {p : Position} {m : Move} (h : PseudoLegal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) :
    KingStep m.src m.dst ∨ CastleShort p m ∨ CastleLong p m := by
  obtain ⟨pc,hs,_,_,go⟩ := h
  have e := Option.some.inj (hs.symm.trans king)
  subst pc
  rw [if_neg (by decide : Kind.king ≠ Kind.pawn)] at go
  exact go.2.imp_right And.right

private lemma short_case {p : Position} {m : Move} (h : PseudoLegal p m)
    (hs : p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src=(4,homeRank p.turn) ∧
      m.dst=(6,homeRank p.turn)) :
    p.board (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ ∧
    p.board (5,homeRank p.turn) = none := by
  rcases king_cases h hs.1 with ⟨_,step,_⟩|castle|long
  · rw [hs.2.1,hs.2.2] at step
    norm_num [fileDist,fileOf] at step
  · exact ⟨castle.2.2.2.2.1,castle.2.2.2.2.2.1⟩
  · have := long.2.1.symm.trans hs.2.2
    exact ((by decide : (2:Fin 8) ≠ 6) (congrArg Prod.fst this)).elim

private lemma long_case {p : Position} {m : Move} (h : PseudoLegal p m)
    (hs : p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src=(4,homeRank p.turn) ∧
      m.dst=(2,homeRank p.turn)) :
    p.board (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ ∧
    p.board (3,homeRank p.turn) = none := by
  rcases king_cases h hs.1 with ⟨_,step,_⟩|short|castle
  · rw [hs.2.1,hs.2.2] at step
    norm_num [fileDist,fileOf] at step
  · have := short.2.1.symm.trans hs.2.2
    exact ((by decide : (6:Fin 8) ≠ 2) (congrArg Prod.fst this)).elim
  · exact ⟨castle.2.2.2.2.1,castle.2.2.2.2.2.2.2.1⟩

private lemma pawn_case {p : Position} {m : Move} (h : PseudoLegal p m)
    (pawn : p.board m.src=some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc,hs,_,_,go⟩ := h
  have e := Option.some.inj (hs.symm.trans pawn)
  subst pc
  exact (if_pos rfl).mp go

private lemma pawn_moves {p : Position} {m : Move} (h : PawnMove p m) :
    rankOf m.dst = rankOf m.src + forward p.turn ∨
      (m.src.2=pawnRank p.turn ∧ rankOf m.dst=rankOf m.src + 2*forward p.turn) := by
  rcases h.1 with one|two|diag
  · exact .inl one.2.1
  · exact .inr ⟨two.2.1,two.2.2.1⟩
  · exact .inl diag.1.2

private lemma different {p : Position} {m : Move} (h : PseudoLegal p m) :
    m.dst ≠ m.src := by
  obtain ⟨pc,hs,turn,dst,_⟩ := h
  exact fun e => dst pc (e.symm ▸ hs) turn

private lemma not_pawn {p : Position} {m : Move} (h : PseudoLegal p m)
    (np : p.board m.src ≠ some ⟨p.turn,.pawn⟩) : m.promotion=none := by
  obtain ⟨pc,hs,c,_,go⟩ := h
  have ne : pc.kind≠.pawn := by
    intro e
    apply np
    rw [hs]
    exact congrArg some (by cases pc; simp_all)
  rw [if_neg ne] at go
  exact go.1

private lemma promoted {p : Position} {m : Move} (h : PseudoLegal p m)
    (ne : m.promotion ≠ none) : p.board m.src=some ⟨p.turn,.pawn⟩ ∧
    m.dst.2=lastRank p.turn ∧ (m.promotion=some .queen ∨ m.promotion=some .rook ∨
      m.promotion=some .bishop ∨ m.promotion=some .knight) := by
  have s := of_not_not (fun np => ne (not_pawn h np))
  have e := (pawn_case h s).2
  split at e
  · exact ⟨s,by assumption,e⟩
  · exact (ne e).elim

private lemma accounting (w : Square → Option Piece → ℤ) (empty : ∀ s, w s none=0)
    (rook : ∀ a b col, w a (some ⟨col,.rook⟩) = w b (some ⟨col,.rook⟩))
    {p : Position} {m : Move} (h : PseudoLegal p m) :
    let moved := (p.board m.src).map fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece)
      | none => pc
    (∑ s : Square, w s ((play p m).board s)) =
      (∑ s : Square, w s (p.board s)) - w m.src (p.board m.src) - w m.dst (p.board m.dst)
      + w m.dst moved -
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none
       then w (m.dst.1,m.src.2) (p.board (m.dst.1,m.src.2)) else 0) := by
  intro moved
  let b₁ := Function.update (Function.update p.board m.src none) m.dst moved
  let ep := p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none
  let b₂ : Board := if ep then Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have base : (∑ s : Square, w s (b₁ s)) =
      (∑ s : Square, w s (p.board s)) - w m.src (p.board m.src) - w m.dst (p.board m.dst)
      + w m.dst moved := by
    unfold b₁
    rw [change_square,change_square,Function.update_of_ne (different h),empty,add_zero]
  have after : (∑ s : Square, w s (b₂ s)) = (∑ s : Square, w s (b₁ s)) -
      (if ep then w (m.dst.1,m.src.2) (p.board (m.dst.1,m.src.2)) else 0) := by
    by_cases e : ep
    · have ns : (m.dst.1,m.src.2) ≠ m.src := fun eq => e.2.1 (congrArg Prod.fst eq).symm
      have nd : (m.dst.1,m.src.2) ≠ m.dst := by
        intro eq
        have er : rankOf m.src=rankOf m.dst := by
          have := congrArg Prod.snd eq
          simp only [rankOf,← this]
        have a := pawn_moves (pawn_case h e.1)
        cases ec : p.turn <;> rw [ec] at a <;> simp only [forward] at a <;> omega
      have hit : b₁ (m.dst.1,m.src.2) = p.board (m.dst.1,m.src.2) := by
        unfold b₁
        rw [Function.update_of_ne nd,Function.update_of_ne ns]
      rw [show b₂ = Function.update b₁ (m.dst.1,m.src.2) none from if_pos e,
          change_square,hit,empty,add_zero,if_pos e]
    · rw [show b₂=b₁ from if_neg e,if_neg e,sub_zero]
  have ordinary (king : p.board m.src=some ⟨p.turn,.king⟩) : b₂=b₁ := by
    have ne : ¬ep := fun he => by have := he.1; simp [king] at this
    exact if_neg ne
  rw [← base]
  apply Eq.trans _ after
  let row := homeRank p.turn
  let moveRook (x y : Fin 8) : Board :=
    Function.update (Function.update b₂ (x,row) none) (y,row) (some ⟨p.turn,.rook⟩)
  change (∑ s : Square, w s ((if p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src=(4,row) ∧
    m.dst=(6,row) then moveRook 7 5 else
    if p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src=(4,row) ∧ m.dst=(2,row)
    then moveRook 0 3 else b₂) s)) = _
  split_ifs with sh lg
  · obtain ⟨hr,hf⟩ := short_case h sh
    apply rook_shift w empty rook
    · simpa [ordinary sh.1,b₁,Function.update_apply,sh.2.1,sh.2.2,row] using hr
    · simpa [ordinary sh.1,b₁,Function.update_apply,sh.2.1,sh.2.2,row] using hf
  · obtain ⟨hr,hf⟩ := long_case h lg
    apply rook_shift w empty rook
    · simpa [ordinary lg.1,b₁,Function.update_apply,lg.2.1,lg.2.2,row] using hr
    · simpa [ordinary lg.1,b₁,Function.update_apply,lg.2.1,lg.2.2,row] using hf
  · rfl

private lemma turn_at {k : ℕ} {g : Game} (h : Reachable k g) :
    g.pos.turn = if k%2=0 then .white else .black := by
  induction h with
  | zero => rfl
  | @step k g m _ _ _ ih =>
    change g.pos.turn.other = _
    rw [ih]
    split_ifs <;> first | rfl | omega

private lemma value_change {p : Position} {m : Move} (h : PseudoLegal p m) :
    materialDiff (play p m).board =
      materialDiff p.board - squareValue p.board m.dst -
        (if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none
         then squareValue p.board (m.dst.1,m.src.2) else 0) +
        (if p.turn = .white then 1 else -1) *
          (match m.promotion with | none => 0 | some k => pieceValue k-1) := by
  let v : Option Piece → ℤ := fun pc => match pc with
    | none => 0
    | some q => if q.color = .white then pieceValue q.kind else -pieceValue q.kind
  have e := accounting (fun _ pc => v pc) (fun _ => rfl) (fun _ _ _ => rfl) h
  dsimp only at e
  have moved :
      v ((p.board m.src).map (fun pc => match m.promotion with
        | some k => (⟨pc.color,k⟩ : Piece) | none => pc)) =
      v (p.board m.src) + (if p.turn = .white then 1 else -1) *
        (match m.promotion with | none => 0 | some k => pieceValue k-1) := by
    cases pm : m.promotion with
    | none => simp
    | some k =>
      have src := (promoted h (by simp [pm])).1
      rw [src]
      cases ht : p.turn <;> simp [v,pieceValue]
      ring
  rw [moved] at e
  have d (b : Board) : materialDiff b = ∑ s : Square, v (b s) := rfl
  have sq (b : Board) (i) : squareValue b i = v (b i) := rfl
  rw [d,d,sq,sq,e]
  ring

private lemma neutral {p : Position} {m : Move} (h : PseudoLegal p m)
    (quiet : ¬ IsCapture p m) (none : m.promotion=Option.none) :
    materialDiff (play p m).board = materialDiff p.board := by
  obtain ⟨free,ep⟩ := not_or.mp quiet
  have dst : p.board m.dst = Option.none := of_not_not free
  rw [value_change h,if_neg ep,none]
  simp [squareValue,dst]

/- A black en passant opportunity must come immediately after a white
double move. Read the victim from that last move, not from an arbitrary
position with an untrusted en passant field. -/
private lemma ep_victim {k : ℕ} {g : Game} {s : Square} (hg : Reachable k g)
    (turn : g.pos.turn=.black) (ep : g.pos.enPassant = some s) :
    s.2=2 ∧ g.pos.board (s.1,3) = some ⟨.white,.pawn⟩ := by
  cases hg with
  | zero => change Color.white = .black at turn; contradiction
  | @step k g m _ _ legal =>
    change g.pos.turn.other=.black at turn
    have white : g.pos.turn=.white := by
      cases t : g.pos.turn <;> simp_all only [Color.other,reduceCtorEq]
    change (if g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∧
        m.src.2=pawnRank g.pos.turn ∧ rankDist m.src m.dst=2
      then some (m.src.1,passedRank g.pos.turn) else none) = some s at ep
    split at ep
    case isFalse => contradiction
    next double =>
      have pawn := pawn_case legal.1 double.1
      have sy : m.src.2=1 := by rw [double.2.1,white]; rfl
      have dist := double.2.2
      have dy : m.dst.2=3 := by
        apply Fin.ext
        simp only [rankDist,rankOf,sy] at dist
        norm_num at dist ⊢
        omega
      have files : m.src.1=m.dst.1 := by
        rcases pawn.1 with one|two|diag
        · exact Fin.ext (by exact_mod_cast (show (m.src.1.val:ℤ)=m.dst.1.val from one.1.symm))
        · exact Fin.ext (by exact_mod_cast (show (m.src.1.val:ℤ)=m.dst.1.val from two.1.symm))
        · have e := diag.1.2
          norm_num [white,forward,rankOf,sy,dy] at e
      have prom : m.promotion=none := by
        have po := pawn.2
        simpa [white,dy,lastRank] using po
      have es := Option.some.inj ep
      subst s
      constructor
      · rw [white];rfl
      · change (play g.pos m).board (m.src.1,3)=_
        rw [show (m.src.1,(3:Fin 8))=m.dst from Prod.ext files dy.symm]
        simp [play,double.1,files,white,prom]

private lemma ep_cost {k : ℕ} {g : Game} {m : Move} (hg : Reachable k g)
    (turn : g.pos.turn=.black) (h : PseudoLegal g.pos m)
    (ep : g.pos.board m.src=some ⟨g.pos.turn,.pawn⟩ ∧
      m.src.1≠m.dst.1 ∧ g.pos.board m.dst=none) :
    squareValue g.pos.board (m.dst.1,m.src.2)=1 := by
  have pawn := pawn_case h ep.1
  have no : fileOf m.dst ≠ fileOf m.src := by
    intro e
    exact ep.2.1 (Fin.ext (by exact_mod_cast (show (m.src.1.val:ℤ)=m.dst.1.val from e.symm)))
  rcases pawn.1 with one|two|diag
  · exact (no one.1).elim
  · exact (no two.1).elim
  rcases diag.2 with ⟨q,hq,_⟩|ep'
  · rw [ep.2.2] at hq; contradiction
  obtain ⟨rank,victim⟩ := ep_victim hg turn ep'
  have eq := diag.1.2
  have rs : m.src.2=3 := by
    apply Fin.ext
    norm_num [turn,forward,rankOf,rank] at eq ⊢
    omega
  rw [rs,squareValue,victim]
  rfl

private lemma black_step {k : ℕ} {g : Game} {m : Move} (hg : Reachable k g)
    (turn : g.pos.turn=.black) (h : PseudoLegal g.pos m) :
    materialDiff (play g.pos m).board ≤ materialDiff g.pos.board := by
  have dst : 0 ≤ squareValue g.pos.board m.dst := by
    cases he : g.pos.board m.dst with
    | none => simp [squareValue,he]
    | some q =>
      obtain ⟨_,_,_,other,_⟩ := h
      have wb : q.color=.white := by
        have nq := other q he
        cases nc : q.color
        · rfl
        · exact (nq (nc.trans turn.symm)).elim
      simp [squareValue,he,wb]
      cases q.kind <;> decide
  have bonus : 0 ≤ (match m.promotion with | none => (0:ℤ) | some k => pieceValue k-1) := by
    by_cases no : m.promotion=none
    · rw [no]
    rcases (promoted h no).2.2 with e|e|e|e <;> rw [e] <;> decide
  rw [value_change h,if_neg (show g.pos.turn≠.white by simp [turn])]
  split
  · next ep => rw [ep_cost hg turn h ep]; omega
  · omega

/- Charge a white pawn its maximum eventual value from the outset.
Black pieces contribute nothing to this upper bound. -/
theorem material_cap {k : ℕ} {g : Game} (hg : Reachable k g) :
    materialDiff g.pos.board ≤ 103 ∧
      ∀ s, g.pos.board s = some ⟨.black,.pawn⟩ → materialDiff g.pos.board ≤ 102 := by
  let w : Square → Option Piece → ℤ := fun _ op => match op with
    | none => (0 : ℤ)
    | some pc => if pc.color = Color.black then 0 else
        if pc.kind = Kind.pawn then 9 else pieceValue pc.kind
  have nonneg (s op) : 0 ≤ w s op := by
    rcases op with _|⟨c,t⟩
    · exact le_rfl
    · cases c <;> cases t <;> decide
  have mono (p : Position) (m : Move) (legal : PseudoLegal p m) :
      (∑ s : Square, w s ((play p m).board s)) ≤ ∑ s : Square, w s (p.board s) := by
    have a := accounting w (fun _ => rfl) (fun _ _ _ => rfl) legal
    dsimp only at a
    rw [a]
    have moved :
        w m.dst ((p.board m.src).map (fun pc => match m.promotion with
          | some t => (⟨pc.color,t⟩ : Piece) | none => pc)) ≤ w m.src (p.board m.src) := by
      by_cases none : m.promotion=Option.none
      · simp [w,none]
      have src := (promoted legal none).1
      rw [src]
      rcases (promoted legal none).2.2 with e|e|e|e <;>
        rw [e] <;> cases col : p.turn <;> decide
    have := nonneg m.dst (p.board m.dst)
    have := nonneg (m.dst.1,m.src.2) (p.board (m.dst.1,m.src.2))
    by_cases ep : p.board m.src=some ⟨p.turn,.pawn⟩ ∧ m.src.1≠m.dst.1 ∧ p.board m.dst=none
    · rw [if_pos ep]; omega
    · rw [if_neg ep]; omega
  have credit {j : ℕ} {q : Game} (reach : Reachable j q) :
      (∑ s : Square, w s (q.pos.board s)) ≤ 103 := by
    induction reach with
    | zero => decide +kernel
    | step m _ _ legal ih => exact (mono _ _ legal.1).trans ih
  have le (s : Square) (_ : s ∈ (univ : Finset Square)) :
      squareValue g.pos.board s ≤ w s (g.pos.board s) := by
    unfold squareValue
    rcases g.pos.board s with _|⟨c,t⟩
    · exact le_rfl
    · cases c <;> cases t <;> decide
  refine ⟨(sum_le_sum le).trans (credit hg),?_⟩
  intro s hs
  have strict : materialDiff g.pos.board < 103 :=
    lt_of_lt_of_le (sum_lt_sum le ⟨s,mem_univ s,by
      rw [squareValue,hs];decide⟩) (credit hg)
  omega

/- One unit for each piece and one for each rank a pawn still has to
travel. Moving a pawn or capturing spends a unit. Other moves advance
the clock, which must be below 150 before play continues. -/
theorem horizon {k : ℕ} {g : Game} (hg : Reachable k g) : k ≤ 19350 := by
  let w : Square → Option Piece → ℤ := fun s op => match op with
    | none => (0:ℤ)
    | some q => if q.kind=Kind.pawn then
        if q.color=Color.white then 8-rankOf s else 1+rankOf s
      else 1
  have one (s q) : 1 ≤ w s (some q) := by
    have ub := s.2.isLt
    dsimp [w,rankOf]
    split_ifs <;> omega
  have nonneg (s op) : 0 ≤ w s op := by
    rcases op with _|q
    · exact le_rfl
    · exact le_trans (by decide) (one s q)
  have next (p : Position) (m : Move) (legal : PseudoLegal p m) :
      (∑ s : Square, w s ((play p m).board s)) +
        (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 1 else 0) ≤
        ∑ s : Square, w s (p.board s) := by
    have a := accounting w (fun _ => rfl) (fun _ _ _ => rfl) legal
    dsimp only at a
    rw [a]
    let moved := (p.board m.src).map (fun pc => match m.promotion with
      | some t => (⟨pc.color,t⟩ : Piece) | none => pc)
    have spent :
        w m.dst moved + (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
          then 1 else 0) ≤ w m.src (p.board m.src) + w m.dst (p.board m.dst) := by
      by_cases pawn : p.board m.src=some ⟨p.turn,.pawn⟩
      · have rank := pawn_moves (pawn_case legal pawn)
        have d := nonneg m.dst (p.board m.dst)
        rw [if_pos (.inl pawn),pawn]
        apply le_trans _ (le_add_of_nonneg_right d)
        have ub := m.dst.2.isLt
        have ub' := m.src.2.isLt
        unfold moved
        rw [pawn]
        cases t : p.turn <;> rw [t] at rank <;>
          cases pm : m.promotion <;> simp [w,rankOf,forward] at rank ⊢ <;> (try split_ifs) <;> omega
      · have e : w m.dst moved = w m.src (p.board m.src) := by
          have prom := not_pawn legal pawn
          obtain ⟨pc,hsrc,col,_⟩ := legal
          have no : pc.kind ≠ .pawn := by
            intro h; apply pawn
            rw [hsrc]
            exact congrArg some (by cases pc; simp_all)
          simp [moved,hsrc,prom,w,no]
        rw [e]
        apply add_le_add_right
        split
        · next used =>
          obtain ⟨pc,eq⟩ := Option.ne_none_iff_exists'.mp (used.resolve_left pawn)
          rw [eq]; exact one ..
        · exact nonneg ..
    have := nonneg (m.dst.1,m.src.2) (p.board (m.dst.1,m.src.2))
    dsimp only [moved] at spent
    by_cases ep : p.board m.src=some ⟨p.turn,.pawn⟩ ∧ m.src.1≠m.dst.1 ∧ p.board m.dst=none
    · rw [if_pos ep]; omega
    · rw [if_neg ep]; omega
  have total {j : ℕ} {q : Game} (r : Reachable j q) : q.clock ≤ 150 ∧
      (j:ℤ) + 150*(∑ s : Square, w s (q.pos.board s)) ≤ 19200 + q.clock := by
    induction r with
    | zero => decide +kernel
    | @step n q m _ live legal ih =>
      have before : q.clock<150 := lt_of_not_ge fun h => live (.inr (.inr (.inr (.inr h))))
      have step := next q.pos m legal.1
      simp only [Game.next,Nat.cast_succ]
      split_ifs at step ⊢ <;> omega
  have positive : 0 ≤ ∑ s : Square, w s (g.pos.board s) := sum_nonneg fun s _ => nonneg s _
  have := total hg
  omega

private lemma rewind {k : ℕ} {g : Game} (hg : Reachable k g) (t : ℕ) (ht : t ≤ g.clock) :
    ∃ u : Game, Reachable (k-t) u ∧ materialDiff u.pos.board = materialDiff g.pos.board := by
  induction hg generalizing t with
  | zero =>
    have e : t=0 := Nat.eq_zero_of_le_zero ht
    exact ⟨initial,by simpa [e] using Reachable.zero,rfl⟩
  | @step k q m h live leg ih =>
    cases t with
    | zero => exact ⟨q.next m,Reachable.step m h live leg,rfl⟩
    | succ t =>
      simp only [Game.next] at ht
      split at ht
      · omega
      · next e =>
        obtain ⟨np,free⟩ := not_or.mp e
        obtain ⟨u,hu,score⟩ := ih t (by omega)
        have quiet : ¬ IsCapture q.pos m := fun cap => cap.elim free (fun ep => np ep.1)
        exact ⟨u,by rwa [Nat.succ_sub_succ_eq_sub],
          score.trans (neutral leg.1 quiet (not_pawn leg.1 np)).symm⟩

/- Replacing a black promotion by a knight changes neither the location
of a black king nor any square occupied by a white attacker. -/
private lemma knight_safe (b : Board) (s : Square) (t : Kind)
    (before : ¬ InCheck (Function.update b s (some ⟨.black,t⟩)) .black) :
    ¬ InCheck (Function.update b s (some ⟨.black,.knight⟩)) .black := by
  let u := Function.update b s (some (⟨.black,.knight⟩ : Piece))
  let v := Function.update b s (some (⟨.black,t⟩ : Piece))
  rintro ⟨k,hk,a,q,hq,col,go⟩
  have ks : k ≠ s := by rintro rfl; simp at hk
  have as' : a ≠ s := by
    intro e
    rw [e,Function.update_self] at hq
    rw [← Option.some.inj hq] at col
    contradiction
  have clear : Clear u a k → Clear v a k := by
    intro h j hj
    have x := h j hj
    by_cases e : j=s
    · simp [u,e] at x
    · simpa [u,v,Function.update_of_ne e] using x
  rw [Function.update_of_ne ks] at hk
  rw [Function.update_of_ne as'] at hq
  apply before
  refine ⟨k,by rwa [Function.update_of_ne ks],a,q,by rwa [Function.update_of_ne as'],col,?_⟩
  change Reaches u q a k at go
  change Reaches v q a k
  unfold Reaches at go ⊢
  cases e : q.kind <;> rw [e] at go <;> first | exact go | exact ⟨go.1,clear go.2⟩

private lemma underpromote {p : Position} {m : Move} (turn : p.turn=.black)
    (h : Legal p m) (quiet : ¬ IsCapture p m) (pr : m.promotion≠none) :
    ∃ u : Move, Legal p u ∧ ¬ IsCapture p u ∧ u.promotion=some .knight ∧
      materialDiff (play p u).board = materialDiff p.board-2 := by
  obtain ⟨src,rank,_⟩ := promoted h.1 pr
  let u : Move := {m with promotion := some .knight}
  have q : ¬ IsCapture p u := quiet
  have step : PseudoLegal p u := by
    obtain ⟨pc,_,_,dest,_⟩ := h.1
    refine ⟨⟨p.turn,.pawn⟩,src,rfl,dest,?_⟩
    rw [if_pos rfl]
    refine ⟨(pawn_case h.1 src).1,?_⟩
    simp [u,rank]
  have ep := (not_or.mp quiet).2
  have dst := of_not_not (not_or.mp quiet).1
  have free : ¬ (p.board m.src=some ⟨p.turn,.pawn⟩ ∧ m.src.1≠m.dst.1 ∧ p.board m.dst=none) := ep
  have same (n : Move) (k : Kind) (s : n.src=m.src) (d : n.dst=m.dst) (pm : n.promotion=some k) :
      (play p n).board = Function.update (Function.update p.board m.src none) m.dst
        (some ⟨.black,k⟩) := by
    have f : m.src.1=m.dst.1 := by by_contra no; exact free ⟨src,no,dst⟩
    simp [play,s,d,pm,src,f,turn]
  have safe : ¬ InCheck (play p u).board p.turn := by
    obtain ⟨k,eq⟩ := Option.ne_none_iff_exists'.mp pr
    have old := h.2
    rw [same m k rfl rfl eq,turn] at old
    rw [same u .knight rfl rfl rfl,turn]
    exact knight_safe _ _ _ old
  refine ⟨u,⟨step,safe⟩,q,rfl,?_⟩
  rw [value_change step,if_neg (not_or.mp q).2]
  simp [u,turn,squareValue,dst,pieceValue]
  ring

private lemma keep_pawn {b : Board} {s z : Square} {pc : Option Piece}
    (no : pc ≠ some ⟨.black,.pawn⟩)
    (h : Function.update b s pc z = some ⟨.black,.pawn⟩) :
    b z = some ⟨.black,.pawn⟩ := by
  by_cases e : z=s
  · rw [e,Function.update_self] at h; exact (no h).elim
  · rwa [Function.update_of_ne e] at h

private lemma pawn_origin {p : Position} {m : Move} {z : Square} (h : PseudoLegal p m)
    (e : (play p m).board z=some ⟨.black,.pawn⟩) :
    p.board z=some ⟨.black,.pawn⟩ ∨
      (m.dst=z ∧ p.turn=.black ∧ p.board m.src=some ⟨.black,.pawn⟩ ∧ PawnMove p m) := by
  let moved := (p.board m.src).map fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece)
    | none => pc
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  have trace : b₁ z=some ⟨.black,.pawn⟩ := by
    have undo (b : Board) (x y : Square)
        (u : Function.update (Function.update b x none) y
            (some ⟨p.turn,.rook⟩) z=some ⟨.black,.pawn⟩) : b z=some ⟨.black,.pawn⟩ :=
      keep_pawn (by simp) (keep_pawn (by simp) u)
    dsimp only [play] at e
    split_ifs at e <;>
      first | exact e | exact undo _ _ _ e | exact keep_pawn (by simp) e |
        exact keep_pawn (by simp) (undo _ _ _ e)
  by_cases atD : z=m.dst
  · right
    rw [atD] at trace
    have t : moved = some ⟨.black,.pawn⟩ := by simpa [b₁] using trace
    have no : m.promotion=none := by
      by_contra pr
      obtain ⟨s,_,choices⟩ := promoted h pr
      rcases choices with c|c|c|c <;> simp [moved,s,c] at t
    have src : p.board m.src=some ⟨.black,.pawn⟩ := by simpa [moved,no] using t
    have turn : p.turn=.black := by
      obtain ⟨pc,hs,co,_⟩ := h
      rw [src] at hs
      rw [← Option.some.inj hs] at co
      exact co.symm
    refine ⟨atD.symm,turn,src,?_⟩
    exact pawn_case h (by rwa [turn])
  · left
    unfold b₁ at trace
    rw [Function.update_of_ne atD] at trace
    exact keep_pawn (by simp) trace

/- Even a pawn taking its initial two-square move cannot reach rank
zero on any of Black's first four moves. -/
private lemma pawn_rank {k : ℕ} {g : Game} (hg : Reachable k g) {z : Square}
    (pawn : g.pos.board z=some ⟨.black,.pawn⟩) : 5 ≤ z.2.val + k/2 := by
  induction hg generalizing z with
  | zero =>
    change initialBoard z = _ at pawn
    unfold initialBoard at pawn
    split_ifs at pawn <;> simp_all
  | @step k g m hg _ h ih =>
    rcases pawn_origin h.1 pawn with stay | ⟨dest,turn,src,move⟩
    · have := ih stay; omega
    subst z
    have prev := ih src
    have odd := turn_at hg
    rw [turn] at odd
    have hk : k%2 ≠ 0 := by intro eq; rw [if_pos eq] at odd; contradiction
    have change := pawn_moves move
    rw [turn] at change
    norm_num [forward,pawnRank,rankOf] at change
    rcases change with e | ⟨e,q⟩
    · omega
    · rw [e] at q; norm_num at q; omega

private lemma first_possible {n : ℕ} {g : Game} {m : Move}
    (hg : Reachable (2*n-1) g) (turn : g.pos.turn=.black)
    (h : PseudoLegal g.pos m) (pr : m.promotion≠none) : 5 ≤ n := by
  obtain ⟨pawn,dst,_⟩ := promoted h pr
  have step := pawn_moves (pawn_case h pawn)
  rw [turn] at pawn dst step
  have v := pawn_rank hg pawn
  rw [show lastRank .black = 0 by rfl] at dst
  norm_num [forward,pawnRank,rankOf,dst] at step
  rcases step with e | ⟨e,u⟩
  · omega
  · rw [e] at u; norm_num at u

private lemma bounded (k : ℕ) : BddAbove {d : ℤ | ∃ g : Game, Reachable k g ∧
    materialDiff g.pos.board = d} := by
  refine ⟨103,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (material_cap hg).1

private lemma below {k : ℕ} {g : Game} (h : Reachable k g) :
    materialDiff g.pos.board ≤ a k :=
  le_csSup (bounded k) ⟨g,h,rfl⟩

private lemma has_max {k : ℕ} (h : ∃ g : Game, Reachable k g) :
    ∃ g : Game, Reachable k g ∧ materialDiff g.pos.board = a k := by
  let S := {d : ℤ | ∃ g : Game, Reachable k g ∧ materialDiff g.pos.board = d}
  obtain ⟨g,hg⟩ := h
  have ne : S.Nonempty := ⟨_,g,hg,rfl⟩
  obtain ⟨v,⟨q,hq,rfl⟩,hv⟩ :=
    exists_lt_of_lt_csSup ne (show a k-1 < a k by omega)
  have := below hq
  exact ⟨q,hq,by omega⟩

theorem black_upper (k : ℕ) (odd : k%2=1)
    (reach : ∃ g : Game, Reachable (k+1) g) : a (k+1) ≤ a k := by
  obtain ⟨q,hq,eq⟩ := has_max reach
  rw [← eq]
  cases hq with
  | @step k g m hg _ legal =>
    have turn : g.pos.turn=.black := by rw [turn_at hg,if_neg (by omega)]
    exact (black_step hg turn legal.1).trans (below hg)

private lemma preserve {k : ℕ} {g : Game} {m : Move} (h : Reachable k g)
    (live : ¬ Ended g) (legal : Legal g.pos m) (quiet : ¬ IsCapture g.pos m)
    (pr : m.promotion=none) : materialDiff g.pos.board ≤ a (k+1) := by
  have le := below (Reachable.step m h live legal)
  change materialDiff (play g.pos m).board ≤ _ at le
  rwa [neutral legal.1 quiet pr] at le

/-- A quiet reply at a live maximizing prefix guarantees a loss of
at most two points. The two points pay for a knight underpromotion. -/
theorem score_band {k : ℕ} {g : Game} {m : Move} (odd : k%2=1)
    (h : Reachable k g) (live : ¬ Ended g) (best : materialDiff g.pos.board=a k)
    (legal : Legal g.pos m) (quiet : ¬ IsCapture g.pos m) :
    a k-2 ≤ a (k+1) ∧ a (k+1) ≤ a k := by
  refine ⟨?_,black_upper k odd ⟨_,Reachable.step m h live legal⟩⟩
  have turn : g.pos.turn=.black := by rw [turn_at h,if_neg (by omega)]
  by_cases no : m.promotion=none
  · have := preserve h live legal quiet no; omega
  obtain ⟨u,hu,_,_,drop⟩ := underpromote turn legal quiet no
  have le := below (Reachable.step u h live hu)
  change materialDiff (play g.pos u).board ≤ _ at le
  rw [drop,best] at le
  exact le

/- A single endpoint with the largest score and a full clock certifies
the entire preceding interval of 150 reversible plies. -/
theorem plateau {g : Game} (h : Reachable 247 g) (clock : 150 ≤ g.clock)
    (cap : materialDiff g.pos.board=103) (j : ℕ) (low : 97 ≤ j) (hi : j ≤ 247) :
    a j=103 := by
  obtain ⟨u,hu,score⟩ := rewind h (247-j) (by omega)
  rw [Nat.sub_sub_self hi] at hu
  have le := below hu
  obtain ⟨q,hq,best⟩ := has_max ⟨u,hu⟩
  have := (material_cap hq).1
  omega

/-- One endpoint certifies the plateau. The proposed 247-ply line and
its UCI digest were recorded by @ckpxgfnksd-max on PR #228890. -/
def H1 : Prop := ∃ g : Game, Reachable 247 g ∧ 150 ≤ g.clock ∧ materialDiff g.pos.board=103

/-- For the early window, dominate each candidate prefix with a quiet
knight promotion, or tie it at a prefix with a score-preserving move. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 48 → ∀ g : Game,
  Reachable (2*n-1) g → ¬ Ended g → materialDiff g.pos.board ≤ 102 →
  (∃ m : Move, Legal g.pos m ∧ ¬ IsCapture g.pos m ∧ m.promotion=some .knight) →
  ∃ h : Game, Reachable (2*n-1) h ∧
    (materialDiff g.pos.board < materialDiff h.pos.board ∨
    (materialDiff g.pos.board = materialDiff h.pos.board ∧ ¬ Ended h ∧
      ∃ m : Move, Legal h.pos m ∧ ¬ IsCapture h.pos m ∧ m.promotion=none))

/-- The same comparison in the finite late window. A terminal position
can give strict domination, but a tie requires a live continuation. -/
def H3 : Prop := ∀ n : ℕ, 124 ≤ n → n ≤ 9675 → ∀ g : Game,
  Reachable (2*n-1) g → ¬ Ended g → materialDiff g.pos.board ≤ 102 →
  (∃ m : Move, Legal g.pos m ∧ ¬ IsCapture g.pos m ∧ m.promotion=some .knight) →
  ∃ h : Game, Reachable (2*n-1) h ∧
    (materialDiff g.pos.board < materialDiff h.pos.board ∨
    (materialDiff g.pos.board = materialDiff h.pos.board ∧ ¬ Ended h ∧
      ∃ m : Move, Legal h.pos m ∧ ¬ IsCapture h.pos m ∧ m.promotion=none))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a278832.main := by
  rintro ⟨endgame,last,clock,cap⟩ early late n hn ⟨z,hz⟩ ⟨g,hg,openG,best,m,legal,quiet⟩
  have next : 2*n-1+1 = 2*n := by omega
  have odd : (2*n-1)%2=1 := by omega
  have top : a (2*n) ≤ a (2*n-1) :=
    next ▸ black_upper (2*n-1) odd (by rw [next]; exact ⟨z,hz⟩)
  apply le_antisymm top
  by_cases no : m.promotion=none
  · have b := preserve hg openG legal quiet no
    rwa [best,next] at b
  have turn : g.pos.turn=.black := by rw [turn_at hg,if_neg (by omega)]
  have low := first_possible hg turn legal.1 no
  have high := horizon hz
  have src := (promoted legal.1 no).1
  rw [turn] at src
  have bound := (material_cap hg).2 _ src
  obtain ⟨u,hu,free,prom,_⟩ := underpromote turn legal quiet no
  have tie (h : Game) (hh : Reachable (2*n-1) h)
      (e : materialDiff g.pos.board < materialDiff h.pos.board ∨
        (materialDiff g.pos.board = materialDiff h.pos.board ∧ ¬ Ended h ∧
         ∃ v : Move, Legal h.pos v ∧ ¬ IsCapture h.pos v ∧ v.promotion=none)) :
      a (2*n-1) ≤ a (2*n) := by
    rcases e with lt|⟨eq,live,v,leg,q,np⟩
    · have := below hh; omega
    · have le := preserve hh live leg q np
      rwa [←eq,best,next] at le
  by_cases small : n ≤ 48
  · obtain ⟨h,hh,e⟩ := early n low small g hg openG bound ⟨u,hu,free,prom⟩
    exact tie h hh e
  by_cases large : 124 ≤ n
  · obtain ⟨h,hh,e⟩ := late n large (by omega) g hg openG bound ⟨u,hu,free,prom⟩
    exact tie h hh e
  have sat := plateau last clock cap (2*n-1) (by omega) (by omega)
  omega


end OMA.R_oeis_a278832_R1
