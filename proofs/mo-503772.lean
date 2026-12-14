import OMAStatements.S_mo_503772
import Mathlib

-- Problem: mo-503772
-- Upstream: https://mathoverflow.net/questions/503772
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_503772
open OMA.S_mo_503772

def appendMax {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O k) (a : K) (ha : TupleBelow a t) : IncTuple O (k+1) where
  val := Fin.snoc t.val a
  strictMono := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h
        exact (Nat.lt_irrefl _ h).elim
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ha i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h
        exact (not_lt_of_ge (Nat.le_of_lt j.isLt) h).elim
      · intro h
        simpa only [Fin.snoc_castSucc] using t.strictMono i j h

def tupleInit {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) : IncTuple O k where
  val := Fin.init t.val
  strictMono := fun i j h => t.strictMono i.castSucc j.castSucc h

theorem tupleInitBelow {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) : TupleBelow (t.val (Fin.last k)) (tupleInit t) :=
  fun i => t.strictMono i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)

theorem append_tupleInit {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) :
    appendMax (tupleInit t) (t.val (Fin.last k)) (tupleInitBelow t) = t := by
  cases t with
  | mk v h =>
    simp only [appendMax, tupleInit, Fin.snoc_init_self]

theorem tupleInitIn {K : Type} {O : StrictLinOrder K} {k : Nat}
    {D : K -> Prop} {t : IncTuple O (k+1)} (h : TupleIn D t) :
    TupleIn D (tupleInit t) :=
  fun i => h i.castSucc

theorem homMin {K : Type} {O : StrictLinOrder K} {I : (K -> Prop) -> Prop}
    {n : Nat} {A : K -> Prop} (h : HasHomProp O I n A) :
    HasMinCoordProp O I n A := by
  intro c
  obtain ⟨D, i, hs, hp, hh⟩ := h c
  exact ⟨D, hs, hp, fun _ => i, hh⟩

theorem liftHom {K : Type} {O : StrictLinOrder K}
    {I J : (K -> Prop) -> Prop} {n : Nat} {A : K -> Prop}
    (ih : ∀ B, IdealPos J B -> HasHomProp O I n B)
    (h : IdealPos (listIdeal O (n+1) J) A) : HasHomProp O I (n+1) A := by
  classical
  intro c
  let L : LocalList O (n+1) := fun a t ha => c (appendMax t a ha)
  have hb : ∃ b, IdealPos J (coherenceSet A L b) := by
    by_contra hn
    apply h
    refine ⟨L, fun b => ?_⟩
    by_contra hbad
    exact hn ⟨b, hbad⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨D, i, hs, hp, hh⟩ := ih _ hb b
  refine ⟨D, i, fun x hx => (hs x hx).1, hp, ?_⟩
  intro t ht
  have hc := (hs _ (ht (Fin.last (n+1)))).2 (tupleInit t) (tupleInitBelow t)
  change b (tupleInit t) = c (appendMax (tupleInit t) _ (tupleInitBelow t)) at hc
  rw [append_tupleInit] at hc
  exact hc.symm.trans (hh _ (tupleInitIn ht))

theorem liftMin {K : Type} {O : StrictLinOrder K}
    {I J : (K -> Prop) -> Prop} {n : Nat} {A : K -> Prop}
    (ih : ∀ B, IdealPos J B -> HasMinCoordProp O I n B)
    (h : IdealPos (listIdeal O (n+1) J) A) : HasMinCoordProp O I (n+1) A := by
  classical
  intro c
  let L : LocalList O (n+1) := fun a t ha => c (appendMax t a ha)
  have hb : ∃ b, IdealPos J (coherenceSet A L b) := by
    by_contra hn
    apply h
    refine ⟨L, fun b => ?_⟩
    by_contra hbad
    exact hn ⟨b, hbad⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨D, hs, hp, g, hg⟩ := ih _ hb b
  refine ⟨D, fun x hx => (hs x hx).1, hp, g, ?_⟩
  intro t ht
  have hc := (hs _ (ht (Fin.last (n+1)))).2 (tupleInit t) (tupleInitBelow t)
  change b (tupleInit t) = c (appendMax (tupleInit t) _ (tupleInitBelow t)) at hc
  rw [append_tupleInit] at hc
  exact hc.symm.trans (hg _ (tupleInitIn ht))

theorem baseHom {K : Type} {O : StrictLinOrder K} {I : (K -> Prop) -> Prop}
    {A : K -> Prop} (h : IdealPos (homIdeal O 2 I) A) : HasHomProp O I 1 A := by
  classical
  intro c
  by_contra hn
  apply h
  refine ⟨c, fun B i hs hh => ?_⟩
  by_contra hp
  exact hn ⟨B, i, hs, hp, hh⟩

theorem baseMin {K : Type} {O : StrictLinOrder K} {I : (K -> Prop) -> Prop}
    {A : K -> Prop} (h : IdealPos (colMinIdeal O I) A) : HasMinCoordProp O I 1 A := by
  classical
  intro c
  by_contra hn
  apply h
  refine ⟨c, fun B hs hh => ?_⟩
  by_contra hp
  exact hn ⟨B, hs, hp, hh⟩

theorem iterHom {K : Type} (O : StrictLinOrder K) (I : (K -> Prop) -> Prop)
    (m : Nat) : ∀ A, IdealPos (iterHomIdeal O I (m+1)) A -> HasHomProp O I (m+1) A := by
  induction m with
  | zero => exact fun _ h => baseHom h
  | succ m ih => exact fun _ h => liftHom ih h

theorem iterMin {K : Type} (O : StrictLinOrder K) (I : (K -> Prop) -> Prop)
    (m : Nat) : ∀ A, IdealPos (iterMinIdeal O I (m+1)) A -> HasMinCoordProp O I (m+1) A := by
  induction m with
  | zero => exact fun _ h => baseMin h
  | succ m ih => exact fun _ h => liftMin ih h

end OMA.Aux_mo_503772

open OMA.S_mo_503772 OMA.Aux_mo_503772 in
theorem OMA.solution : type_of% @OMA.S_mo_503772.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K O I A h
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => false, fun B hs _ => I.downward A B hs h⟩
    · intro k
      exact ⟨fun _ => false, fun B _ hs _ => I.downward A B hs h⟩
    · intro k
      exact ⟨fun _ _ _ => false, fun b => I.downward A _ (fun _ hx => hx.1) h⟩
  · intro K O I J h
    refine ⟨?_, ?_, ?_⟩
    · intro A
      rintro ⟨f, hf⟩
      exact ⟨f, fun B hs hh => h B (hf B hs hh)⟩
    · intro k A
      rintro ⟨f, hf⟩
      exact ⟨f, fun B i hs hh => h B (hf B i hs hh)⟩
    · intro k A
      rintro ⟨L, hL⟩
      exact ⟨L, fun b => h _ (hL b)⟩
  · intro K O I A B hs
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, fun C hc hh => hf C (fun x hx => hs x (hc x hx)) hh⟩
    · intro k
      rintro ⟨f, hf⟩
      exact ⟨f, fun C i hc hh => hf C i (fun x hx => hs x (hc x hx)) hh⟩
    · intro k
      rintro ⟨L, hL⟩
      exact ⟨L, fun b => I.downward _ _ (fun x hx => ⟨hs x hx.1, hx.2⟩) (hL b)⟩
  · intro K O I h
    have hh := liftHom (fun _ h' => baseHom h') h
    exact ⟨hh, homMin hh⟩
  · intro K O I n A hn h
    cases n with
    | zero => omega
    | succ m => exact iterMin O I.mem m A h
  · intro K O I n A hn h
    cases n with
    | zero => omega
    | succ m =>
      have hh := iterHom O I.mem m A h
      exact ⟨hh, homMin hh⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨N, hN⟩
      have he : evenSet (2*(N+1)) := by
        unfold evenSet
        omega
      have hh := hN _ he
      omega
    · intro i hi
      let t0 : IncTuple natOrder 3 :=
        ⟨fun j => j.val, by intro j k h; exact h⟩
      let t1 : IncTuple natOrder 3 :=
        ⟨fun j => j.val + 1, by intro j k h; exact Nat.add_lt_add_right h 1⟩
      have h0 : true = i := hi t0 (fun _ => trivial)
      have h1 : false = i := hi t1 (fun _ => trivial)
      cases i <;> contradiction
    · intro t ht
      exact decide_eq_true (ht ⟨0, by decide⟩)
    · rintro ⟨g, hg⟩
      let t0 : IncTuple natOrder 2 :=
        ⟨fun j => 2 * j.val, by intro j k h; change 2 * j.val < 2 * k.val; omega⟩
      let t1 : IncTuple natOrder 2 :=
        ⟨fun j => j.val, by intro j k h; exact h⟩
      have h0 : true = g 0 := by
        simpa [t0, secondParityColor2] using hg t0 (fun _ => trivial)
      have h1 : false = g 0 := hg t1 (fun _ => trivial)
      exact Bool.noConfusion (h0.trans h1.symm)
    · intro t ht
      exact decide_eq_true (ht ⟨1, by decide⟩)
