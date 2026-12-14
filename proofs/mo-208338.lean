import OMAStatements.S_mo_208338
import Mathlib

-- Problem: mo-208338
-- Upstream: https://mathoverflow.net/questions/208338
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_208338
open OMA.S_mo_208338

variable (L : BLAlgebra)

theorem top_le_eq {x : L.carrier} (h : L.le L.top x) : x = L.top :=
  L.le_antisymm (L.le_top x) h

theorem mul_left_top (x : L.carrier) : L.mul L.top x = x := by rw [L.mul_comm, L.mul_top]

theorem imp_top_iff (x y : L.carrier) : L.imp x y = L.top ↔ L.le x y := by
  constructor
  · intro h
    have h' : L.le L.top (L.imp x y) := by rw [h]; exact L.le_refl _
    have := (L.residuation L.top x y).2 h'
    rwa [mul_left_top] at this
  · intro h
    apply top_le_eq
    apply (L.residuation _ _ _).1
    rwa [mul_left_top]

theorem mul_le_mul_right {x y : L.carrier} (h : L.le x y) (z : L.carrier) :
    L.le (L.mul x z) (L.mul y z) := by
  apply (L.residuation _ _ _).2
  exact L.le_trans h ((L.residuation _ _ _).1 (L.le_refl _))

theorem mul_le_left (x y : L.carrier) : L.le (L.mul x y) x := by
  have h := mul_le_mul_right L (L.le_top y) x
  rwa [L.mul_comm y x, mul_left_top] at h

theorem mul_le_right (x y : L.carrier) : L.le (L.mul x y) y := by
  rw [L.mul_comm]
  exact mul_le_left L _ _

theorem mul_bot (x : L.carrier) : L.mul x L.bot = L.bot :=
  L.le_antisymm (mul_le_right L _ _) (L.bot_le _)

theorem neg_bot : L.neg L.bot = L.top :=
  (imp_top_iff L _ _).2 (L.le_refl _)

theorem neg_top : L.neg L.top = L.bot := by
  apply L.le_antisymm _ (L.bot_le _)
  have h := (L.residuation (L.imp L.top L.bot) L.top L.bot).2 (L.le_refl _)
  rwa [L.mul_top] at h

theorem imp_top_left (x : L.carrier) : L.imp L.top x = x := by
  apply L.le_antisymm
  · have h := (L.residuation (L.imp L.top x) L.top x).2 (L.le_refl _)
    rwa [L.mul_top] at h
  · exact (L.residuation x L.top x).1 (by rw [L.mul_top]; exact L.le_refl _)

theorem mul_join (x y z : L.carrier) :
    L.mul (L.join x y) z = L.join (L.mul x z) (L.mul y z) := by
  apply L.le_antisymm
  · apply (L.residuation _ _ _).2
    exact L.join_le ((L.residuation _ _ _).1 (L.le_join_left _ _))
      ((L.residuation _ _ _).1 (L.le_join_right _ _))
  · exact L.join_le (mul_le_mul_right L (L.le_join_left _ _) z)
      (mul_le_mul_right L (L.le_join_right _ _) z)

theorem mul_neg (x : L.carrier) : L.mul (L.neg x) x = L.bot :=
  L.le_antisymm ((L.residuation _ _ _).2 (L.le_refl _)) (L.bot_le _)

theorem bool_idem (h : IsBooleanBL L) (x : L.carrier) : L.mul x x = x := by
  have e := mul_join L x (L.neg x) x
  rw [h x, mul_left_top, mul_neg] at e
  apply L.le_antisymm (mul_le_left L _ _) 
  conv_lhs => rw [e]
  exact L.join_le (L.le_refl _) (L.bot_le _)

theorem idem_meet (h : IsGodelBL L) (x y : L.carrier) : L.mul x y = L.meet x y := by
  apply L.le_antisymm (L.le_meet (mul_le_left L _ _) (mul_le_right L _ _))
  rw [← h (L.meet x y)]
  apply L.le_trans (mul_le_mul_right L (L.meet_le_left x y) _)
  rw [L.mul_comm x (L.meet x y), L.mul_comm x y]
  exact mul_le_mul_right L (L.meet_le_right x y) _

theorem finite_compact (n : Nat) (e : Fin n ≃ L.carrier) : IsCompactBL L := by
  classical
  let : Fintype L.carrier := Fintype.ofEquiv (Fin n) e
  let : TopologicalSpace L.carrier := ⊥
  let : DiscreteTopology L.carrier := ⟨rfl⟩
  let : CompactSpace L.carrier := Finite.compactSpace
  have hc (f : BLForm) : Continuous (fun v : Nat → L.carrier => evalBL L v f) := by
    induction f with
    | var k => exact continuous_apply k
    | bot => exact continuous_const
    | mul f g hf hg =>
      exact (continuous_of_discreteTopology (f := fun p : L.carrier × L.carrier => L.mul p.1 p.2)).comp (hf.prodMk hg)
    | imp f g hf hg =>
      exact (continuous_of_discreteTopology (f := fun p : L.carrier × L.carrier => L.imp p.1 p.2)).comp (hf.prodMk hg)
  intro Γ φ h
  by_contra hn
  push Not at hn
  let S (ψ : {ψ // Γ ψ}) : Set (Nat → L.carrier) :=
    {v | evalBL L v ψ = L.top}
  let T : Set (Nat → L.carrier) := {v | evalBL L v φ ≠ L.top}
  have hS (ψ) : IsClosed (S ψ) := isClosed_eq (hc ψ) continuous_const
  have hT : IsClosed T := (isOpen_discrete (s := {L.top})).preimage (hc φ) |>.isClosed_compl
  have hh : ∀ s : Finset {ψ // Γ ψ}, (T ∩ ⋂ i ∈ s, S i).Nonempty := by
    intro s
    have hh := hn (s.toList.map Subtype.val) (by
      intro ψ hm
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
      exact x.property)
    unfold EntailsBL at hh
    push Not at hh
    obtain ⟨v, hv, hvφ⟩ := hh
    exact ⟨v, hvφ, Set.mem_iInter₂.mpr (fun i hi => hv i (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩))⟩
  have H : (T ∩ ⋂ i, S i).Nonempty := by
    apply IsCompact.inter_iInter_nonempty hT.isCompact S hS
    exact hh
  obtain ⟨v, hv, hp⟩ := H
  exact hv (h v (fun ψ hψ => Set.mem_iInter.mp hp ⟨ψ,hψ⟩))


abbrev latticeBL : Lattice L.carrier where
  le := L.le
  le_refl := L.le_refl
  le_trans _ _ _ := L.le_trans
  le_antisymm _ _ := L.le_antisymm
  sup := L.join
  inf := L.meet
  le_sup_left := L.le_join_left
  le_sup_right := L.le_join_right
  sup_le _ _ _ := L.join_le
  inf_le_left := L.meet_le_left
  inf_le_right := L.meet_le_right
  le_inf _ _ _ := L.le_meet

theorem imp_join (h : IsBooleanBL L) (x y : L.carrier) :
    L.imp x y = L.join (L.neg x) y := by
  apply L.le_antisymm
  · have e := mul_join L x (L.neg x) (L.imp x y)
    rw [h x, mul_left_top, L.mul_comm x (L.imp x y)] at e
    conv_lhs => rw [e]
    apply L.join_le
    · exact L.le_trans ((L.residuation _ _ _).2 (L.le_refl _)) (L.le_join_right _ _)
    · exact L.le_trans (mul_le_left L _ _) (L.le_join_left _ _)
  · apply L.join_le
    · apply (L.residuation _ _ _).1
      rw [mul_neg]
      exact L.bot_le _
    · exact (L.residuation _ _ _).1 (mul_le_left L _ _)

theorem bool_separate (h : IsBooleanBL L) (a : L.carrier) (ha : a ≠ L.top) :
    ∃ f : L.carrier → Bool, f L.top = true ∧ f L.bot = false ∧ f a = false ∧
      (∀ x y, f (L.mul x y) = (f x && f y)) ∧
      (∀ x y, f (L.imp x y) = (!f x || f y)) := by
  classical
  let : Lattice L.carrier := latticeBL L
  let : DistribLattice L.carrier := DistribLattice.ofInfSupLe (by
    intro x y z
    change L.le (L.meet x (L.join y z)) (L.join (L.meet x y) (L.meet x z))
    simp only [← idem_meet L (bool_idem L h)]
    rw [L.mul_comm x (L.join y z), mul_join, L.mul_comm y x, L.mul_comm z x]
    exact L.le_refl _)
  let : Top L.carrier := ⟨L.top⟩
  let : OrderTop L.carrier := ⟨L.le_top⟩
  let : Bot L.carrier := ⟨L.bot⟩
  let : OrderBot L.carrier := ⟨L.bot_le⟩
  have hp : (Order.Ideal.principal a).IsProper := Order.Ideal.isProper_principal_iff.mpr ha
  obtain ⟨I, hI, hmax⟩ := hp.exists_le_maximal
  let : I.IsMaximal := hmax
  have hprime : I.IsPrime := inferInstance
  have ht : L.top ∉ I := hprime.toIsProper.top_notMem
  have hb : L.bot ∈ I := I.bot_mem
  have hneg (x : L.carrier) : L.neg x ∈ I ↔ x ∉ I := by
    constructor
    · intro hn hx
      apply ht
      rw [← h x]
      exact Order.Ideal.sup_mem hx hn
    · intro hx
      have hm : x ⊓ L.neg x ∈ I := by
        change L.meet x (L.neg x) ∈ I
        rw [← idem_meet L (bool_idem L h), L.mul_comm, mul_neg]
        exact hb
      exact (hprime.mem_or_mem hm).resolve_left hx
  let f : L.carrier → Bool := fun x => decide (x ∉ I)
  refine ⟨f, by simp [f, ht], by simp [f,hb], by simp [f, hI Order.Ideal.mem_principal_self], ?_, ?_⟩
  · intro x y
    have hm : L.mul x y ∈ I ↔ x ∈ I ∨ y ∈ I := by
      rw [idem_meet L (bool_idem L h)]
      exact ⟨hprime.mem_or_mem, fun H => H.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩
    simp [f, hm]
  · intro x y
    have hm : L.imp x y ∈ I ↔ L.neg x ∈ I ∧ y ∈ I := by
      rw [imp_join L h]
      exact Order.Ideal.sup_mem_iff
    simp [f, hm, hneg]

theorem eval_hom {A B : BLAlgebra} (f : A.carrier → B.carrier)
    (hb : f A.bot = B.bot) (hm : ∀ x y, f (A.mul x y) = B.mul (f x) (f y))
    (hi : ∀ x y, f (A.imp x y) = B.imp (f x) (f y))
    (v : Nat → A.carrier) (φ : BLForm) :
    f (evalBL A v φ) = evalBL B (f ∘ v) φ := by
  induction φ <;> simp_all [evalBL, Function.comp_def]

theorem bool_compact : IsCompactBL boolBL :=
  finite_compact boolBL 2 (finTwoEquiv)

theorem boolean_entails (hn : L.bot ≠ L.top) (h : IsBooleanBL L) (Γ φ) :
    EntailsBL L Γ φ ↔ EntailsBL boolBL Γ φ := by
  constructor
  · intro H v hv
    let f : boolBL.carrier → L.carrier := fun b => if (show Bool from b) = true then L.top else L.bot
    have hm : ∀ x y, f (boolBL.mul x y) = L.mul (f x) (f y) := by
      intro x y
      cases x <;> cases y <;> simp [f, boolBL, mul_bot, L.mul_top]
    have hi : ∀ x y, f (boolBL.imp x y) = L.imp (f x) (f y) := by
      intro x y
      cases x <;> cases y <;> simp [f, boolBL, imp_top_left, (imp_top_iff L _ _).2 (L.bot_le _)]
    have he := eval_hom f rfl hm hi v
    have ht := H (f ∘ v) (fun ψ hp => by rw [← he, hv ψ hp]; rfl)
    rw [← he] at ht
    cases hh : evalBL boolBL v φ
    · exact False.elim (hn (by simpa [f, hh] using ht))
    · rfl
  · intro H v hv
    by_contra ha
    obtain ⟨f, ht, hb, hf, hm, hi⟩ := bool_separate L h _ ha
    have he := eval_hom (B := boolBL) f hb hm hi v
    have HH := H (f ∘ v) (fun ψ hp => by rw [← he, hv ψ hp]; exact ht)
    rw [← he, hf] at HH
    contradiction

theorem boolean_compact (hn : L.bot ≠ L.top) (h : IsBooleanBL L) : IsCompactBL L := by
  intro Γ φ H
  obtain ⟨Δ, hd, he⟩ := bool_compact Γ φ ((boolean_entails L hn h Γ φ).mp H)
  exact ⟨Δ, hd, (boolean_entails L hn h _ _).mpr he⟩


theorem noncompact_seq (P : Nat → BLForm) (φ : BLForm)
    (h : EntailsBL L (fun ψ => ∃ i, P i = ψ) φ)
    (hf : ∀ N, ∃ v : Nat → L.carrier, evalBL L v φ ≠ L.top ∧
      ∀ i ≤ N, evalBL L v (P i) = L.top) : ¬ IsCompactBL L := by
  intro H
  obtain ⟨Δ, hd, he⟩ := H _ _ h
  have bound (D : List BLForm) (hs : ∀ ψ ∈ D, ∃ i, P i = ψ) :
      ∃ N, ∀ ψ ∈ D, ∃ i ≤ N, P i = ψ := by
    induction D with
    | nil => exact ⟨0, by simp⟩
    | cons a d ih =>
      obtain ⟨i, hi⟩ := hs a (by simp)
      obtain ⟨N, hN⟩ := ih (fun ψ hp => hs ψ (List.mem_cons_of_mem _ hp))
      refine ⟨max i N, ?_⟩
      intro ψ hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨i, le_max_left _ _, hi⟩
      · obtain ⟨j, hj, hj'⟩ := hN ψ hp
        exact ⟨j, hj.trans (le_max_right _ _), hj'⟩
  obtain ⟨N, hN⟩ := bound Δ hd
  obtain ⟨v, hv, hh⟩ := hf N
  apply hv (he v ?_)
  intro ψ hp
  obtain ⟨i, hi, rfl⟩ := hN ψ hp
  exact hh i hi

theorem meet_of_le_right {x y : L.carrier} (h : L.le y x) : L.meet x y = y :=
  L.le_antisymm (L.meet_le_right _ _) (L.le_meet h (L.le_refl _))

theorem meet_of_le_left {x y : L.carrier} (h : L.le x y) : L.meet x y = x :=
  L.le_antisymm (L.meet_le_left _ _) (L.le_meet (L.le_refl _) h)

theorem godel_imp (hg : IsGodelBL L) (hl : IsLinearBL L) {x y : L.carrier}
    (hy : L.le y x) (hne : y ≠ x) : L.imp x y = y := by
  have e := L.divisibility x y
  rw [meet_of_le_right L hy, idem_meet L hg] at e
  rcases hl x (L.imp x y) with h | h
  · rw [meet_of_le_left L h] at e
    exact False.elim (hne e)
  · rwa [meet_of_le_right L h, eq_comm] at e

theorem godel_noncompact (hg : IsGodelBL L) (hl : IsLinearBL L)
    (hw : NoInfDescBelowTop L) (ha : HasArbLongDescBelowTop L) : ¬ IsCompactBL L := by
  let P (n : Nat) : BLForm := .imp (.imp (.var (n+1)) (.var (n+2))) (.var 0)
  apply noncompact_seq L P (.var 0)
  · intro v hv
    change v 0 = L.top
    by_contra h
    have H (i : Nat) : L.le (L.imp (v (i+1)) (v (i+2))) (v 0) :=
      (imp_top_iff L _ _).1 (hv (P i) ⟨i,rfl⟩)
    have hlt (i : Nat) : ¬ L.le (v (i+1)) (v (i+2)) := by
      intro hi
      have hh := H i
      rw [(imp_top_iff L _ _).2 hi] at hh
      exact h (top_le_eq L hh)
    have hm (i : Nat) : L.le (v (i+2)) (v (i+1)) :=
      (hl _ _).resolve_left (hlt i)
    exact hw (fun i => v (i+2)) (fun e => hlt 0 (by rw [e]; exact L.le_top _))
      (fun i => ⟨hm (i+1), fun e => hlt (i+1) (by rw [e]; exact L.le_refl _)⟩)
  · intro N
    obtain ⟨f, h0, hle, hne⟩ := ha (N+1)
    let v : Nat → L.carrier := fun i => f (i-1)
    refine ⟨v, h0, ?_⟩
    have hf (i : Nat) : L.le (f i) (f 0) := by
      induction i with
      | zero => exact L.le_refl _
      | succ k ih => exact L.le_trans (hle k) ih
    intro i hi
    change L.imp (L.imp (f i) (f (i+1))) (f 0) = L.top
    rw [godel_imp L hg hl (hle i) (hne i (by omega))]
    exact (imp_top_iff L _ _).2 (hf _)

def negF (f : BLForm) : BLForm := .imp f .bot
def oplusF (f g : BLForm) : BLForm := negF (.mul (negF f) (negF g))
def topF : BLForm := .imp .bot .bot
def iterMF (f : BLForm) : Nat → BLForm
  | 0 => topF
  | n+1 => .mul f (iterMF f n)
def iterOF (f : BLForm) : Nat → BLForm
  | 0 => .bot
  | n+1 => oplusF f (iterOF f n)

theorem eval_iterMF (v) (f) (n) :
    evalBL L v (iterMF f n) = L.iterMul n (evalBL L v f) := by
  induction n with
  | zero => exact neg_bot L
  | succ n ih => simp [iterMF, evalBL, BLAlgebra.iterMul, ih]

theorem eval_iterOF (v) (f) (n) :
    evalBL L v (iterOF f n) = L.iterOplus n (evalBL L v f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterOF, oplusF, negF, evalBL, BLAlgebra.iterOplus, BLAlgebra.oplus, BLAlgebra.neg, ih]

theorem neg_antitone {x y : L.carrier} (h : L.le x y) : L.le (L.neg y) (L.neg x) := by
  apply (L.residuation _ _ _).1
  rw [L.mul_comm]
  apply L.le_trans (mul_le_mul_right L h _)
  rw [L.mul_comm, mul_neg]
  exact L.le_refl _

theorem oplus_ge_right (hin : IsInvolutiveBL L) (x y : L.carrier) :
    L.le y (L.oplus x y) := by
  have hh := neg_antitone L (mul_le_right L (L.neg x) (L.neg y))
  rw [hin y] at hh
  exact hh

theorem mv_noncompact (hin : IsInvolutiveBL L) (ha : IsArchimedeanMV L)
    (hs : HasArbSmallMV L) : ¬ IsCompactBL L := by
  let P (n : Nat) : BLForm := .imp (.var 0) (negF (iterOF (.var 0) n))
  apply noncompact_seq L P (negF (.var 0))
  · intro v hv
    change L.neg (v 0) = L.top
    by_cases he : v 0 = L.bot
    · rw [he, neg_bot]
    obtain ⟨n, hn⟩ := ha (v 0) he
    have H := hv (P n) ⟨n,rfl⟩
    change L.imp (v 0) (L.neg (evalBL L v (iterOF (.var 0) n))) = L.top at H
    rw [eval_iterOF, show evalBL L v (.var 0) = v 0 from rfl, hn, neg_top] at H
    exact False.elim (he (L.le_antisymm ((imp_top_iff L _ _).1 H) (L.bot_le _)))
  · intro N
    obtain ⟨x, hx, hN⟩ := hs N
    have mono (i j : Nat) (hij : i ≤ j) : L.le (L.iterOplus i x) (L.iterOplus j x) := by
      induction hij with
      | refl => exact L.le_refl _
      | step h ih => exact L.le_trans ih (oplus_ge_right L hin _ _)
    refine ⟨fun _ => x, ?_, ?_⟩
    · intro h
      exact hx (L.le_antisymm ((imp_top_iff L _ _).1 h) (L.bot_le _))
    · intro i hi
      change L.imp x (L.neg (evalBL L (fun _ => x) (iterOF (.var 0) i))) = L.top
      rw [eval_iterOF]
      exact (imp_top_iff L _ _).2 (L.le_trans hN (neg_antitone L (mono i N hi)))

theorem prod_noncompact (ha : IsArchimedeanProd L)
    (hs : HasNonNilpSubTop L) : ¬ IsCompactBL L := by
  let P (n : Nat) : BLForm := if n = 0 then negF (negF (.var 1))
    else .imp (.var 1) (iterMF (.var 0) n)
  apply noncompact_seq L P (.var 0)
  · intro v hv
    change v 0 = L.top
    by_contra hx
    have hy : L.neg (v 1) = L.bot := by
      have H := hv (P 0) ⟨0,rfl⟩
      change L.neg (L.neg (v 1)) = L.top at H
      exact L.le_antisymm ((imp_top_iff L _ _).1 H) (L.bot_le _)
    have H (n : Nat) : L.le (v 1) (L.iterMul n (v 0)) := by
      cases n with
      | zero => exact L.le_top _
      | succ n =>
        have hh := hv (P (n+1)) ⟨n+1,rfl⟩
        change L.imp (v 1) (evalBL L v (iterMF (.var 0) (n+1))) = L.top at hh
        rw [eval_iterMF] at hh
        exact (imp_top_iff L _ _).1 hh
    rw [ha _ _ hx H, neg_bot] at hy
    exact hx (L.le_antisymm (L.le_top _) (hy ▸ L.bot_le _))
  · intro N
    obtain ⟨x,y,hx,hy,hN⟩ := hs N
    let v : Nat → L.carrier := fun k => if k = 0 then x else y
    refine ⟨v, hx, ?_⟩
    have mono (i j : Nat) (hij : i ≤ j) : L.le (L.iterMul j x) (L.iterMul i x) := by
      induction hij with
      | refl => exact L.le_refl _
      | step h ih => exact L.le_trans (mul_le_right L _ _) ih
    intro i hi
    cases i with
    | zero =>
      change L.neg (L.neg y) = L.top
      rw [hy, neg_bot]
    | succ i =>
      change L.imp y (evalBL L v (iterMF (.var 0) (i+1))) = L.top
      rw [eval_iterMF]
      exact (imp_top_iff L _ _).2 (L.le_trans hN (mono _ _ hi))


abbrev godelBL (α : Type) [LinearOrder α] [BoundedOrder α] : BLAlgebra where
  carrier := α
  le := (· ≤ ·)
  meet := min
  join := max
  mul := min
  imp := fun x y => if x ≤ y then ⊤ else y
  bot := ⊥
  top := ⊤
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  bot_le := fun _ => bot_le
  le_top := fun _ => le_top
  meet_le_left := min_le_left
  meet_le_right := min_le_right
  le_meet := le_min
  le_join_left := le_max_left
  le_join_right := le_max_right
  join_le := max_le
  mul_assoc := min_assoc
  mul_comm := min_comm
  mul_top := fun _ => min_eq_left le_top
  residuation := by
    intro x y z
    by_cases h : y ≤ z
    · simp [h, (min_le_right x y).trans h]
    · simp [h]
  divisibility := by
    intro x y
    by_cases h : x ≤ y
    · simp [h]
    · simp [h]
  prelinearity := by
    intro x y
    rcases le_total x y with h | h
    · simp [h]
    · simp [h]

theorem godel_is (α : Type) [LinearOrder α] [BoundedOrder α] : IsGodelBL (godelBL α) :=
  fun x => min_self x

theorem godel_linear (α : Type) [LinearOrder α] [BoundedOrder α] : IsLinearBL (godelBL α) :=
  le_total

theorem godel_wf : NoInfDescBelowTop (godelBL (WithTop Nat)) := by
  intro f h0 hf
  change f 0 ≠ (⊤ : WithTop Nat) at h0
  have hstep (i : Nat) : f (i+1) < f i := lt_of_le_of_ne (hf i).1 (hf i).2
  have hn (i : Nat) : f i ≠ (⊤ : WithTop Nat) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact ne_top_of_lt (hstep i)
  let g (i : Nat) : Nat := (f i).untop (hn i)
  have he (i : Nat) : WithTop.some (g i) = f i := WithTop.coe_untop _ _
  have hg (i : Nat) : g (i+1) < g i := by
    exact (@WithTop.coe_lt_coe Nat _ _ _).mp (by rw [he (i+1),he i]; exact hstep i)
  have hb (i : Nat) : g i + i ≤ g 0 := by
    induction i with
    | zero => simp
    | succ i ih => have := hg i; omega
  have := hb (g 0 + 1)
  omega

theorem godel_long : HasArbLongDescBelowTop (godelBL (WithTop Nat)) := by
  intro N
  refine ⟨fun i => ((N-i : Nat) : WithTop Nat), ?_, ?_, ?_⟩
  · exact WithTop.coe_ne_top
  · intro i
    change ((N-(i+1) : Nat) : WithTop Nat) ≤ ((N-i : Nat) : WithTop Nat)
    exact (@WithTop.coe_le_coe Nat _ _ _).mpr (Nat.sub_le_sub_left (Nat.le_succ i) N)
  · intro i hi h
    change ((N-(i+1) : Nat) : WithTop Nat) = ((N-i : Nat) : WithTop Nat) at h
    have hh : N-(i+1) = N-i := (@WithTop.coe_injective Nat) h
    omega

abbrev booleanBL (α : Type) [BooleanAlgebra α] : BLAlgebra where
  carrier := α
  le := (· ≤ ·)
  meet := (· ⊓ ·)
  join := (· ⊔ ·)
  mul := (· ⊓ ·)
  imp := (· ⇨ ·)
  bot := ⊥
  top := ⊤
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  bot_le := fun _ => bot_le
  le_top := fun _ => le_top
  meet_le_left := fun _ _ => inf_le_left
  meet_le_right := fun _ _ => inf_le_right
  le_meet := le_inf
  le_join_left := fun _ _ => le_sup_left
  le_join_right := fun _ _ => le_sup_right
  join_le := sup_le
  mul_assoc := inf_assoc
  mul_comm := inf_comm
  mul_top := inf_top_eq
  residuation := fun _ _ _ => le_himp_iff.symm
  divisibility := fun _ _ => (inf_himp _ _).symm
  prelinearity := by
    intro x y
    rw [himp_eq, himp_eq]
    apply top_unique
    rw [← sup_compl_eq_top (x := x)]
    exact sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_right)

theorem boolean_is (α : Type) [BooleanAlgebra α] : IsBooleanBL (booleanBL α) := by
  intro x
  change x ⊔ (x ⇨ ⊥) = ⊤
  rw [himp_eq, bot_sup_eq, sup_compl_eq_top]

theorem godel_finite_nonbool : ¬ IsBooleanBL (godelBL (Fin 3)) := by
  intro h
  have e := h (1 : Fin 3)
  change max (1 : Fin 3) (if (1 : Fin 3) ≤ 0 then ⊤ else 0) = ⊤ at e
  exact (by decide : ¬ max (1 : Fin 3) (if (1 : Fin 3) ≤ 0 then ⊤ else 0) = ⊤) e


noncomputable section

def mvM (x y : unitInterval) : unitInterval :=
  ⟨max 0 ((x : ℝ) + y - 1), ⟨le_max_left _ _, max_le (by norm_num) (by linarith [x.2.2, y.2.2])⟩⟩

def mvI (x y : unitInterval) : unitInterval :=
  ⟨min 1 (1 - (x : ℝ) + y), ⟨le_min (by norm_num) (by linarith [x.2.2, y.2.1]), min_le_left _ _⟩⟩

abbrev mvBL : BLAlgebra :=
  { godelBL unitInterval with
    mul := mvM
    imp := mvI
    mul_assoc := by
      intro x y z
      apply Subtype.ext
      change max 0 (max 0 ((x : ℝ) + y - 1) + z - 1) =
        max 0 ((x : ℝ) + max 0 ((y : ℝ) + z - 1) - 1)
      simp only [max_def]
      split_ifs <;> linarith [x.2.2, y.2.2, z.2.2]
    mul_comm := by
      intro x y
      apply Subtype.ext
      change max 0 ((x : ℝ) + y - 1) = max 0 ((y : ℝ) + x - 1)
      rw [add_comm (x : ℝ)]
    mul_top := by
      intro x
      apply Subtype.ext
      change max 0 ((x : ℝ) + 1 - 1) = x
      rw [add_sub_cancel_right, max_eq_right x.2.1]
    residuation := by
      intro x y z
      change max 0 ((x : ℝ) + y - 1) ≤ (z : ℝ) ↔ (x : ℝ) ≤ min 1 (1 - (y : ℝ) + z)
      rw [max_le_iff, le_min_iff]
      constructor
      · intro h
        exact ⟨x.2.2, by linarith [h.2]⟩
      · intro h
        exact ⟨z.2.1, by linarith [h.2]⟩
    divisibility := by
      intro x y
      apply Subtype.ext
      change min (x : ℝ) (y : ℝ) = max 0 ((x : ℝ) + min 1 (1 - (x : ℝ) + y) - 1)
      simp only [min_def, max_def]
      split_ifs <;> linarith [x.2.1, y.2.1]
    prelinearity := by
      intro x y
      apply Subtype.ext
      change max (min 1 (1 - (x : ℝ) + y)) (min 1 (1 - (y : ℝ) + x)) = 1
      simp only [min_def, max_def]
      split_ifs <;> linarith }

theorem mv_neg_val (x : unitInterval) : (mvBL.neg x : ℝ) = 1 - (x : ℝ) := by
  change min 1 (1 - (x : ℝ) + 0) = _
  rw [add_zero, min_eq_right (by linarith [x.2.1])]

theorem mv_inv : IsInvolutiveBL mvBL := by
  intro x
  apply Subtype.ext
  rw [mv_neg_val, mv_neg_val]
  ring

theorem mv_oplus_val (x y : unitInterval) :
    (mvBL.oplus x y : ℝ) = min 1 ((x : ℝ) + y) := by
  unfold BLAlgebra.oplus
  rw [mv_neg_val]
  change 1 - max 0 (((mvBL.neg x : unitInterval) : ℝ) + (mvBL.neg y : ℝ) - 1) = _
  rw [mv_neg_val, mv_neg_val]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem mv_iter_val (x : unitInterval) (n : Nat) :
    (mvBL.iterOplus n x : ℝ) = min 1 ((n : ℝ) * x) := by
  induction n with
  | zero =>
    change (0 : ℝ) = min 1 (((0 : Nat) : ℝ) * x)
    norm_num
  | succ n ih =>
    rw [BLAlgebra.iterOplus, mv_oplus_val, ih, Nat.cast_succ]
    simp only [min_def]
    split_ifs <;> nlinarith [x.2.1]

theorem mv_arch : IsArchimedeanMV mvBL := by
  intro x hx
  have hp : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun h => hx (Subtype.ext h.symm))
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (x : ℝ))
  have hn' := (div_le_iff₀ hp).mp hn
  refine ⟨n, Subtype.ext ?_⟩
  rw [mv_iter_val, min_eq_left hn']
  rfl

theorem mv_small : HasArbSmallMV mvBL := by
  intro n
  have hp : 0 < (n : ℝ) + 1 := by positivity
  let x : unitInterval := ⟨1 / ((n : ℝ) + 1), ⟨by positivity, (div_le_iff₀ hp).2 (by linarith)⟩⟩
  refine ⟨x, ?_, ?_⟩
  · intro h
    have h' : (x : ℝ) = 0 := congrArg Subtype.val h
    exact (ne_of_gt (one_div_pos.mpr hp)) h'
  · change (x : ℝ) ≤ (mvBL.neg (mvBL.iterOplus n x) : ℝ)
    rw [mv_neg_val, mv_iter_val]
    have he : ((n : ℝ) + 1) * (x : ℝ) = 1 := by
      change _ * (1 / _) = _
      field_simp
    have hnx : (n : ℝ) * (x : ℝ) ≤ 1 := by nlinarith [x.2.1]
    rw [min_eq_right hnx]
    nlinarith

def prodI (x y : unitInterval) : unitInterval :=
  if h : x ≤ y then 1 else
    ⟨(y : ℝ) / x, unitInterval.div_mem y.2.1 x.2.1 (le_of_lt (lt_of_not_ge h))⟩

abbrev prodBL : BLAlgebra :=
  { godelBL unitInterval with
    mul := (· * ·)
    imp := prodI
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    mul_top := mul_one
    residuation := by
      intro x y z
      by_cases h : y ≤ z
      · have hh : x * y ≤ z := unitInterval.mul_le_right.trans h
        simp [prodI, h, hh, show x ≤ (1 : unitInterval) from x.2.2]
      · have hp : 0 < (y : ℝ) := lt_of_le_of_lt z.2.1 (lt_of_not_ge h)
        simp only [prodI, dif_neg h]
        change (x : ℝ) * y ≤ (z : ℝ) ↔ (x : ℝ) ≤ (z : ℝ) / y
        exact (le_div_iff₀ hp).symm
    divisibility := by
      intro x y
      by_cases h : x ≤ y
      · simp [prodI, h]
      · have hp : 0 < (x : ℝ) := lt_of_le_of_lt y.2.1 (lt_of_not_ge h)
        change min x y = x * prodI x y
        rw [min_eq_right (le_of_lt (lt_of_not_ge h)), prodI, dif_neg h]
        apply Subtype.ext
        change (y : ℝ) = (x : ℝ) * ((y : ℝ) / x)
        field_simp
    prelinearity := by
      intro x y
      rcases le_total x y with h | h
      · rw [prodI, dif_pos h]
        exact max_eq_left (show prodI y x ≤ (1 : unitInterval) from (prodI y x).2.2)
      · rw [show prodI y x = 1 from dif_pos h]
        exact max_eq_right (show prodI x y ≤ (1 : unitInterval) from (prodI x y).2.2) }

theorem prod_iter_val (x : unitInterval) (n : Nat) :
    (prodBL.iterMul n x : ℝ) = (x : ℝ) ^ n := by
  induction n with
  | zero => exact Eq.symm (pow_zero (x : ℝ))
  | succ n ih =>
    change (x : ℝ) * (prodBL.iterMul n x : ℝ) = (x : ℝ) ^ (n+1)
    rw [ih, pow_succ']

theorem prod_arch : IsArchimedeanProd prodBL := by
  intro x y hx hy
  by_contra h
  have hxp : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun e => hx (Subtype.ext e))
  have hyp : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun e => h (Subtype.ext e.symm))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hyp hxp
  have hh := hy n
  change (y : ℝ) ≤ (prodBL.iterMul n x : ℝ) at hh
  rw [prod_iter_val] at hh
  exact (not_lt_of_ge hh) hn

theorem prod_non_nilp : HasNonNilpSubTop prodBL := by
  intro n
  let x : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let y := prodBL.iterMul n x
  have hx : (x : ℝ) = 1/2 := rfl
  have hy : (y : ℝ) = (1/2 : ℝ)^n := by rw [prod_iter_val, hx]
  have hp : 0 < (y : ℝ) := by rw [hy]; positivity
  refine ⟨x, y, ?_, ?_, prodBL.le_refl y⟩
  · intro h
    have h' : (x : ℝ) = 1 := congrArg Subtype.val h
    norm_num [hx] at h'
  · change prodI y 0 = 0
    have h : ¬ y ≤ (0 : unitInterval) := not_le_of_gt hp
    rw [prodI, dif_neg h]
    apply Subtype.ext
    change (0 : ℝ) / y = 0
    exact zero_div _

end

end OMA.Aux_mo_208338

open OMA.S_mo_208338 OMA.Aux_mo_208338 in
theorem OMA.solution : type_of% @OMA.S_mo_208338.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro L n _ e
    exact finite_compact L n e
  · intro L hn h
    exact ⟨boolean_entails L hn h, boolean_compact L hn h⟩
  · exact godel_noncompact
  · refine ⟨godelBL (WithTop Nat), godel_is _, godel_linear _, godel_wf, godel_long, ?_⟩
    exact godel_noncompact _ (godel_is _) (godel_linear _) godel_wf godel_long
  · exact mv_noncompact
  · exact ⟨mvBL, mv_inv, mv_arch, mv_small, mv_noncompact _ mv_inv mv_arch mv_small⟩
  · exact prod_noncompact
  · exact ⟨prodBL, prod_arch, prod_non_nilp, prod_noncompact _ prod_arch prod_non_nilp⟩
  · have hn : (booleanBL (Set Nat)).bot ≠ (booleanBL (Set Nat)).top := by
      change (∅ : Set Nat) ≠ Set.univ
      exact Set.empty_ne_univ
    exact ⟨booleanBL (Set Nat), fun n => {n}, Set.singleton_injective,
      hn, boolean_is _, boolean_compact _ hn (boolean_is _)⟩
  · exact ⟨godelBL (Fin 3), 3, by omega, Equiv.refl _, godel_finite_nonbool,
      finite_compact _ 3 (Equiv.refl _)⟩
