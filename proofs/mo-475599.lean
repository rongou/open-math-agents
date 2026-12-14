import OMAStatements.S_mo_475599
import Mathlib

open OMA.S_mo_475599

private theorem transfer {M Eq : Type} (sat : M → Eq → Prop) (E A B : Eq → Bool)
    (h : AlmostSub A B) (m : M) (hm : ModES sat E B m) : ModES sat E A m := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨K,hK⟩ := hm.2
  refine ⟨hm.1,L ++ K,?_⟩
  intro x hx hn
  simp only [List.mem_append, not_or] at hn
  exact hK x (hL x hx hn.1) hn.2

private theorem finiteMin {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop)
    (V : M → Prop) (E F : Eq → Bool) (hf : IsFinite F)
    (hv : ClassEq (ModES sat E F) V)
    (hi : ∀ e, E e = true → ∃ m, ¬ V m ∧ ∀ x, E x = true → x ≠ e → sat m x) :
    IsMinimalES sat V E F := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨hv,?_⟩
  intro E' F' he hf' hv'
  refine ⟨?_,⟨L,fun x hx hn => False.elim (hn (hL x hx))⟩⟩
  intro e
  cases h : E e
  · cases h' : E' e
    · rfl
    · have hh := he e h'
      simp [h] at hh
  · by_contra hn
    obtain ⟨m,hm,hs⟩ := hi e h
    apply hm
    apply (hv' m).mp
    refine ⟨?_,L,?_⟩
    · intro x hx
      apply hs x (he x hx)
      rintro rfl
      exact hn hx.symm
    · intro x hx hnx
      exact False.elim (hnx (hL x (hf' x hx)))

private theorem listBound {α : Type} (idx : α → Nat) (L : List α) :
    ∃ b : Nat, ∀ x ∈ L, idx x < b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max (idx a + 1) b,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
    · exact lt_of_lt_of_le (hb x hx) (le_max_right ..)

private theorem stableTail {M Eq : Type} (sat : M → Eq → Prop) (seq : Nat → Eq)
    (hs : ∀ m n, sat m (seq n) → sat m (seq (n+1))) (m : M) (b : Nat)
    (hb : sat m (seq b)) : ∀ n, b ≤ n → sat m (seq n) := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => simpa using hb
  | succ d ih => exact hs m (b+d) ih

private theorem obstruction {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop)
    (E : Eq → Bool) (seq : Nat → Eq) (idx : Eq → Nat)
    (hl : ∀ n, idx (seq n) = n)
    (hs : ∀ m n, sat m (seq n) → sat m (seq (n+1))) :
    let F : Eq → Bool := fun e => decide (seq (idx e) = e)
    let G : Eq → Bool := fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0)
    SubSet G F ∧ IsInfinite (diffSet F G) ∧
      ClassEq (ModES sat E G) (ModES sat E F) ∧
      ¬ IsMinimalES sat (ModES sat E F) E F := by
  dsimp only
  have sub : SubSet (fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0))
      (fun e => decide (seq (idx e) = e)) := by
    intro x hx
    simpa using (of_decide_eq_true hx).1
  have inf : IsInfinite (diffSet (fun e => decide (seq (idx e) = e))
      (fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0))) := by
    intro L
    obtain ⟨b,hb⟩ := listBound idx L
    refine ⟨seq (2*b+1),?_,?_⟩
    · have hh : (2*b+1)%2 ≠ 0 := by omega
      simp [diffSet,hl,hh]
    · intro h
      have := hb _ h
      rw [hl] at this
      omega
  refine ⟨sub,inf,?_,?_⟩
  · intro m
    constructor
    · rintro ⟨hE,L,hL⟩
      obtain ⟨b,hb⟩ := listBound idx L
      have hnot : seq (2*b) ∉ L := by
        intro h
        have := hb _ h
        rw [hl] at this
        omega
      have hh := hL (seq (2*b)) (by simp [hl]) hnot
      refine ⟨hE,(List.range (2*b)).map seq,?_⟩
      intro x hx hn
      have he : seq (idx x) = x := of_decide_eq_true hx
      have hge : 2*b ≤ idx x := by
        by_contra! h
        apply hn
        exact List.mem_map.mpr ⟨idx x,List.mem_range.mpr h,he⟩
      rw [← he]
      exact stableTail sat seq hs m _ hh _ hge
    · rintro ⟨hE,L,hL⟩
      exact ⟨hE,L,fun x hx hn => hL x (sub x hx) hn⟩
  · intro hm
    have hclass : ClassEq (ModES sat E (fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0)))
        (ModES sat E (fun e => decide (seq (idx e) = e))) := by
      intro m
      constructor
      · rintro ⟨hE,L,hL⟩
        obtain ⟨b,hb⟩ := listBound idx L
        have hnot : seq (2*b) ∉ L := by
          intro h
          have := hb _ h
          rw [hl] at this
          omega
        have hh := hL (seq (2*b)) (by simp [hl]) hnot
        refine ⟨hE,(List.range (2*b)).map seq,?_⟩
        intro x hx hn
        have he : seq (idx x) = x := of_decide_eq_true hx
        have hge : 2*b ≤ idx x := by
          by_contra! h
          apply hn
          exact List.mem_map.mpr ⟨idx x,List.mem_range.mpr h,he⟩
        rw [← he]
        exact stableTail sat seq hs m _ hh _ hge
      · rintro ⟨hE,L,hL⟩
        exact ⟨hE,L,fun x hx hn => hL x (sub x hx) hn⟩
    obtain ⟨L,hL⟩ := (hm.2 E _ (fun _ h => h) sub hclass).2
    obtain ⟨x,hx,hn⟩ := inf L
    have ha : decide (seq (idx x) = x) = true := (Bool.and_eq_true_iff.mp hx).1
    have hg := hL x ha hn
    simpa [diffSet,hg] using hx

private theorem factPos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem powAdd (S : FinSemigroup) (x : Fin S.size) (a b : Nat) :
    S.powSucc x (a+b+1) = S.mul (S.powSucc x a) (S.powSucc x b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a+(b+1)+1 = (a+b+1)+1 by omega,FinSemigroup.powSucc,ih,
      FinSemigroup.powSucc,S.mul_assoc]

private theorem groupUp (S : FinSemigroup) (n : Nat) :
    sgSat S (SemigroupEq.eqGroup n) → sgSat S (SemigroupEq.eqGroup (n+1)) := by
  intro h x y
  let k := natFact (n+1)
  have hk : 0 < k := factPos _
  have hp (t : Nat) : S.powSucc x ((t+1)*k-1) = S.powSucc x (k-1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hh : (t+1+1)*k-1 = ((t+1)*k-1)+(k-1)+1 := by
        have : 0 < (t+1)*k := Nat.mul_pos (Nat.succ_pos _) hk
        rw [Nat.add_mul]
        omega
      rw [hh,powAdd,ih]
      exact (h x (S.powSucc x (k-1))).1
  change S.mul (S.powSucc x ((n+2)*k-1)) y = y ∧
    S.mul y (S.powSucc x ((n+2)*k-1)) = y
  rw [hp (n+1)]
  exact h x y

private def sgIdx : SemigroupEq → Nat
  | .eqComm => 0
  | .eqGroup n => n

theorem OMA.solution : type_of% @OMA.S_mo_475599.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro M Eq sat E F G hF hG m
    exact ⟨transfer sat E G F hG m,transfer sat E F G hF m⟩
  · intro M Eq sat E F h m
    obtain ⟨L,hL⟩ := h
    exact ⟨fun hm => ⟨hm.1,[],by simp [emptySet]⟩,
      fun hm => ⟨hm.1,L,fun x hx hn => False.elim (hn (hL x hx))⟩⟩
  · exact @finiteMin
  · intro M Eq _ sat V E F hm
    constructor
    · intro e he hc
      have hsub : SubSet (eraseSet E e) E := fun x hx => (Bool.and_eq_true_iff.mp hx).1
      have hh := (hm.2 _ F hsub (fun _ h => h) hc).1 e
      simp [eraseSet,he] at hh
    · intro D hD hi hc
      have hsub : SubSet (diffSet F D) F := fun x hx => (Bool.and_eq_true_iff.mp hx).1
      obtain ⟨L,hL⟩ := (hm.2 E _ (fun _ h => h) hsub hc).2
      obtain ⟨x,hx,hn⟩ := hi L
      have := hL x (hD x hx) hn
      simp [diffSet,hx] at this
  · exact @obstruction
  · have hz : ModES sgSat eqSetComm emptySet sgZ2 := by
      refine ⟨?_,[],by simp [emptySet]⟩
      intro e he
      cases e with
      | eqComm =>
        intro x y
        apply Fin.ext
        exact congrArg (fun a : Nat => a % 2) (Nat.add_comm x.val y.val)
      | eqGroup n => cases he
    have hl : ¬ ModES sgSat eqSetComm emptySet sgL2 := by
      intro h
      have hh := h.1 SemigroupEq.eqComm rfl (0 : Fin 2) (1 : Fin 2)
      exact (by decide : (0 : Fin 2) ≠ 1) hh
    have hempty : IsFinite (emptySet : SemigroupEq → Bool) := ⟨[],by simp [emptySet]⟩
    refine ⟨hz,hl,?_,groupUp,?_,?_,?_⟩
    · apply finiteMin _ _ _ _ hempty (fun _ => Iff.rfl)
      intro e he
      cases e with
      | eqComm =>
        refine ⟨sgL2,hl,?_⟩
        intro x hx hn
        cases x with
        | eqComm => exact False.elim (hn rfl)
        | eqGroup n => cases hx
      | eqGroup n => cases he
    · have hbase : sgSat sgZ2 (SemigroupEq.eqGroup 1) := by
        intro x y
        fin_cases x <;> fin_cases y <;> decide
      refine ⟨by simp [emptySet],[SemigroupEq.eqGroup 0],?_⟩
      intro x hx hn
      cases x with
      | eqComm => cases hx
      | eqGroup n =>
        apply stableTail sgSat SemigroupEq.eqGroup groupUp sgZ2 1 hbase
        by_contra! hh
        have : n = 0 := by omega
        subst n
        simp at hn
    · intro h
      obtain ⟨L,hL⟩ := h.2
      obtain ⟨b,hb⟩ := listBound sgIdx L
      have hn : SemigroupEq.eqGroup b ∉ L := by
        intro hh
        have := hb _ hh
        change b < b at this
        omega
      have hzero := (hL _ rfl hn) (0 : Fin 2) (0 : Fin 2)
      have hone := (hL _ rfl hn) (0 : Fin 2) (1 : Fin 2)
      exact (by decide : (0 : Fin 2) ≠ 1) (hzero.1.symm.trans hone.1)
    · have H := (obstruction sgSat emptySet SemigroupEq.eqGroup sgIdx (fun _ => rfl) groupUp).2.2.2
      have he : (fun e => decide (SemigroupEq.eqGroup (sgIdx e) = e)) = eqSetGroupSeq := by
        funext e
        cases e <;> simp [sgIdx,eqSetGroupSeq]
      rwa [he] at H
