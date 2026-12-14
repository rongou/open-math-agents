import OMAReductions.R_oeis_a288992_R2

-- Credit: @Deldor14. Pair substitution and numerical targets from the merged parent.
namespace OMA.R_oeis_a288992_R2_H2_R1
open OMA.S_oeis_a288992 OMA.R_oeis_a288992_R2

private inductive Buffer | empty | zero | one
  deriving DecidableEq

private instance : Fintype Buffer where
  elems := {.empty,.zero,.one}
  complete := by intro b; cases b <;> simp

private def decode : Buffer → List ℕ
  | .empty => []
  | .zero => [0]
  | .one => [1]

private def pending : List ℕ → Buffer
  | [] => .empty
  | [x] => if x=0 then .zero else .one
  | _::_::t => pending t

private def Binary (w : List ℕ) := ∀ n ∈ w, n ≤ 1

private theorem binary_append {a b : List ℕ} (ha : Binary a) (hb : Binary b) :
    Binary (a++b) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact ha n h
  · exact hb n h

private theorem binary_decode (s : Buffer) : Binary (decode s) := by
  cases s <;> simp [Binary,decode]

private theorem binary_step : ∀ w : List ℕ, Binary (step w)
  | [] => by simp [step,Binary]
  | [_] => by simp [step,Binary]
  | a::b::t => by
    rw [step_cons]
    apply binary_append _ (binary_step t)
    rcases blk_cases a b with h|h|h|h <;> simp [h,Binary]

private theorem split_pair : ∀ (u v : List ℕ), Binary u →
    pending (u++v) = pending (decode (pending u)++v) ∧
    step (u++v) = step u ++ step (decode (pending u)++v)
  | [],v,_ => by simp [pending,decode,step]
  | [x],v,h => by
    have bound := h x (by simp)
    interval_cases x <;> simp [pending,decode,step]
  | a::b::t,v,h => by
    have tail : Binary t := fun n hn => h n (by simp [hn])
    obtain ⟨hb,ho⟩ := split_pair t v tail
    constructor
    · exact hb
    · rw [List.cons_append,List.cons_append,step_cons a b (t++v),step_cons a b t,ho,List.append_assoc]
      rfl

private def State : ℕ → Type
  | 0 => Unit
  | d+1 => Buffer × State d

private def initial : (d : ℕ) → State d
  | 0 => ()
  | d+1 => (.empty,initial d)

/-- Continue a finite cascade from its saved buffers. The second component is exactly
the new output word; already emitted letters are never reconstructed. -/
private def feed : (d : ℕ) → State d → List ℕ → State d × List ℕ
  | 0,_,w => ((),w)
  | d+1,(b,s),w =>
    let input := decode b ++ w
    let next := feed d s (step input)
    ((pending input,next.1),next.2)

theorem from_initial (d : ℕ) (w : List ℕ) :
    (feed d (initial d) w).2 = step^[d] w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simpa [feed,initial,decode,Function.iterate_succ_apply] using ih (step w)

/-- Streaming two words separately gives the same final state and concatenated output
as streaming their concatenation, at every depth. -/
theorem feed_append (d : ℕ) (s : State d) (u v : List ℕ) (hu : Binary u) :
    feed d s (u++v) =
      let a := feed d s u
      let b := feed d a.1 v
      (b.1,a.2++b.2) := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    rcases s with ⟨b,s⟩
    obtain ⟨hb,ho⟩ := split_pair (decode b++u) v (binary_append (binary_decode b) hu)
    simp only [feed,← List.append_assoc,hb,ho]
    rw [ih s _ _ (binary_step _)]

private def token (p : Fin 3) : List ℕ :=
  if p=0 then [0,0,1,0] else if p=1 then [0,0,1] else [0,0,0]

theorem binary_tokens (p : List (Fin 3)) : Binary (p.flatMap token) := by
  induction p with
  | nil => simp [Binary]
  | cons a t ih =>
    apply binary_append _ ih
    fin_cases a <;> norm_num [token,Binary]

/-- Exact output added by a packet, with the whole preceding prefix represented by
its finite state. -/
theorem packet (d : ℕ) (p q : List (Fin 3)) :
    step^[d] ((p++q).flatMap token) =
      step^[d] (p.flatMap token) ++
        (feed d (feed d (initial d) (p.flatMap token)).1 (q.flatMap token)).2 := by
  rw [← from_initial,List.flatMap_append,feed_append _ _ _ _ (binary_tokens p)]
  simp [from_initial]


private instance stateFintype : (d : ℕ) → Fintype (State d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => by
    letI := stateFintype d
    exact inferInstanceAs (Fintype (Buffer × State d))

theorem state_card (d : ℕ) : Fintype.card (State d) = 3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Buffer × State d) = _
    rw [Fintype.card_prod,ih,pow_succ,Nat.mul_comm]
    rfl

theorem feed_nil (d : ℕ) (s : State d) : feed d s [] = (s,[]) := by
  induction d with
  | zero => cases s; rfl
  | succ d ih =>
    rcases s with ⟨b,s⟩
    cases b <;> simp [feed,decode,pending,step,ih]

private def machine (d : ℕ) : DFA (Fin 3) (State d) where
  step s a := (feed d s (token a)).1
  start := initial d
  accept := Set.univ

theorem eval_feed (d : ℕ) (s : State d) (p : List (Fin 3)) :
    (machine d).evalFrom s p = (feed d s (p.flatMap token)).1 := by
  induction p generalizing s with
  | nil => simp [feed_nil]
  | cons a t ih =>
    have good : Binary (token a) := by simpa using binary_tokens [a]
    rw [DFA.evalFrom_cons,List.flatMap_cons,feed_append _ _ _ _ good,ih]
    rfl

private theorem bounded_word {α σ : Type} [Fintype σ] (M : DFA α σ) (s : σ)
    (p : List α) : ∃ t : List α, t.length < Fintype.card σ ∧ M.evalFrom s t = M.evalFrom s p := by
  by_cases small : p.length < Fintype.card σ
  · exact ⟨p,small,rfl⟩
  · obtain ⟨q,a,b,c,hp,_,hb,ha,_,hc⟩ := M.evalFrom_split (by omega) (rfl : M.evalFrom s p = _)
    have drop : (a++c).length < p.length := by
      rw [hp]
      have hpos : 0 < b.length := List.length_pos_iff.mpr hb
      simp only [List.length_append]
      omega
    obtain ⟨t,ht,he⟩ := bounded_word M s (a++c)
    exact ⟨t,ht,by rw [he,DFA.evalFrom_of_append,ha,hc]⟩
termination_by p.length
decreasing_by simpa only [List.length_append] using drop

/-- Every prefix has a representative of length strictly less than 3^d with the same
increment for every continuation. -/
theorem short_prefix (d : ℕ) (p : List (Fin 3)) : ∃ t : List (Fin 3), t.length < 3^d ∧
    (feed d (initial d) (t.flatMap token)).1 = (feed d (initial d) (p.flatMap token)).1 := by
  obtain ⟨t,ht,he⟩ := bounded_word (machine d) (initial d) p
  exact ⟨t,state_card d ▸ ht,by simpa only [eval_feed] using he⟩

private def delta (d : ℕ) (p q : List (Fin 3)) :=
  (feed d (feed d (initial d) (p.flatMap token)).1 (q.flatMap token)).2

private def weight (w : List ℕ) : ℤ := 100000*(w.length:ℤ)-128001*(w.count 0:ℤ)

private theorem weight_append (u v : List ℕ) : weight (u++v) = weight u + weight v := by
  simp [weight,List.length_append,List.count_append]
  ring

theorem finite_test : OMA.R_oeis_a288992_R2.H2 ↔
    ∀ p q : List (Fin 3), p.length < 3^20 → q.length=28 →
      0 ≤ weight (delta 20 p q) ∧ (delta 20 p q).length ≤ 28*528511 := by
  change (∀ p q : List (Fin 3), q.length=28 →
    weight (step^[20] (p.flatMap token)) ≤ weight (step^[20] ((p++q).flatMap token)) ∧
    (step^[20] ((p++q).flatMap token)).length ≤ (step^[20] (p.flatMap token)).length+28*528511) ↔ _
  simp only [packet,weight_append,List.length_append,le_add_iff_nonneg_right,Nat.add_le_add_iff_left]
  constructor
  · exact fun h p q _ hq => h p q hq
  · intro h p q hq
    obtain ⟨t,ht,he⟩ := short_prefix 20 p
    simpa only [delta,he] using h t q ht hq


private def edge (d : ℕ) (s : State d) (a : Fin 3) := feed d s (token a)

private def minimumCost (d : ℕ) (cost : List ℕ → ℤ) : ℕ → State d → ℤ
  | 0,_ => 0
  | k+1,s =>
    let c := fun a : Fin 3 => cost (edge d s a).2 + minimumCost d cost k (edge d s a).1
    min (c 0) (min (c 1) (c 2))

private theorem three_min (x : ℤ) (c : Fin 3 → ℤ) :
    x ≤ min (c 0) (min (c 1) (c 2)) ↔ ∀ a, x ≤ c a := by
  constructor
  · intro h a
    rw [le_min_iff,le_min_iff] at h
    fin_cases a <;> tauto
  · intro h
    exact le_min (h 0) (le_min (h 1) (h 2))

/-- This recurrence computes the exact worst additive output cost, including for
negative costs. It uses three transitions per state and layer. -/
theorem minimumCost_iff (d : ℕ) (cost : List ℕ → ℤ) (nilCost : cost []=0)
    (addCost : ∀ u v, cost (u++v) = cost u + cost v) (k : ℕ) (s : State d) (x : ℤ) :
    x ≤ minimumCost d cost k s ↔
      ∀ q : List (Fin 3), q.length=k → x ≤ cost (feed d s (q.flatMap token)).2 := by
  induction k generalizing s x with
  | zero =>
    simp [minimumCost,feed_nil,nilCost]
  | succ k ih =>
    change (x ≤ min _ (min _ _)) ↔ _
    rw [three_min x (fun a : Fin 3 => cost (edge d s a).2 + minimumCost d cost k (edge d s a).1)]
    constructor
    · intro h q hq
      cases q with
      | nil => simp at hq
      | cons a t =>
        have ht : t.length=k := by simpa using hq
        have hmin : x - cost (edge d s a).2 ≤ minimumCost d cost k (edge d s a).1 := by
          have := h a
          omega
        have hrest := (ih _ _).mp hmin t ht
        have hb : Binary (token a) := by simpa using binary_tokens [a]
        simp only [List.flatMap_cons,feed_append _ _ _ _ hb,addCost]
        change x ≤ cost (edge d s a).2 + cost (feed d (edge d s a).1 (List.flatMap token t)).2
        omega
    · intro h a
      have hmin : x - cost (edge d s a).2 ≤ minimumCost d cost k (edge d s a).1 := by
        apply (ih _ _).mpr
        intro t ht
        have hh := h (a::t) (by simp [ht])
        have hb : Binary (token a) := by simpa using binary_tokens [a]
        simp only [List.flatMap_cons,feed_append _ _ _ _ hb,addCost] at hh
        change x ≤ cost (edge d s a).2 + cost (feed d (edge d s a).1 (t.flatMap token)).2 at hh
        omega
      omega

private def negLength (w : List ℕ) : ℤ := -(w.length:ℤ)

private theorem negLength_append (u v : List ℕ) : negLength (u++v) = negLength u + negLength v := by
  simp [negLength,List.length_append,add_comm]

private def prefixState (p : List (Fin 3)) := (feed 20 (initial 20) (p.flatMap token)).1

theorem bellman_test : OMA.R_oeis_a288992_R2.H2 ↔
    (∀ p : List (Fin 3), p.length < 3^20 → 0 ≤ minimumCost 20 weight 28 (prefixState p)) ∧
    (∀ p : List (Fin 3), p.length < 3^20 → -(28*528511:ℤ) ≤ minimumCost 20 negLength 28 (prefixState p)) := by
  rw [finite_test]
  have hw := minimumCost_iff 20 weight (by simp [weight]) weight_append 28
  have hl := minimumCost_iff 20 negLength (by simp [negLength]) negLength_append 28
  constructor
  · intro h
    constructor
    · intro p hp
      exact (hw _ _).mpr (fun q hq => (h p q hp hq).1)
    · intro p hp
      apply (hl _ _).mpr
      intro q hq
      have len := (h p q hp hq).2
      change -(28*528511:ℤ) ≤ -((delta 20 p q).length:ℤ)
      exact neg_le_neg (by exact_mod_cast len)
  · rintro ⟨hwit,hlit⟩ p q hp hq
    refine ⟨(hw _ _).mp (hwit p hp) q hq,?_⟩
    have len := (hl _ _).mp (hlit p hp) q hq
    change -(28*528511:ℤ) ≤ -((delta 20 p q).length:ℤ) at len
    exact_mod_cast (neg_le_neg_iff.mp len)


/-- Minimum output score over each 28-token packet from a reachable cascade state. -/
def H1 : Prop := ∀ p : List (Fin 3), p.length < 3^20 →
    0 ≤ minimumCost 20 weight 28 (prefixState p)

/-- The same finite transition system bounds the maximum emitted packet length. -/
def H2 : Prop := ∀ p : List (Fin 3), p.length < 3^20 →
    -(28*528511:ℤ) ≤ minimumCost 20 negLength 28 (prefixState p)

theorem main : H1 → H2 → OMA.R_oeis_a288992_R2.H2 :=
  fun hscore hlength => bellman_test.mpr ⟨hscore,hlength⟩

end OMA.R_oeis_a288992_R2_H2_R1
