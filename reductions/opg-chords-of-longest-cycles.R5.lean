import OMAStatements.S_opg_chords_of_longest_cycles

namespace OMA.R_opg_chords_of_longest_cycles_R5

open OMA.S_opg_chords_of_longest_cycles
open Finset

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_pairing {α : Type} [Fintype α] (f : α → α)
    (hinv : Function.Involutive f) (hfixed : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  classical
  let G : SimpleGraph α := {
    Adj := fun x y => f x = y
    symm := ⟨fun {x y} h => by simpa [← h] using hinv x⟩
    loopless := ⟨hfixed⟩
  }
  have hneigh (a : α) : G.neighborFinset a = {f a} := by
    ext b
    simp [G, eq_comm]
  have hodd : (univ.filter (fun v => Odd (G.degree v))) = univ := by
    apply filter_true_of_mem
    intro a _
    rw [← G.card_neighborFinset_eq_degree, hneigh, card_singleton]
    decide
  simpa [hodd] using G.even_card_odd_degree_vertices

/-- In a finite set partitioned into states with an even number of ports, the unpaired
ports have even cardinality when all remaining ports are paired. -/
private theorem even_unpaired_ports {S : Type} [Fintype S] (P : S → Type)
    [∀ s, Fintype (P s)] (localEven : ∀ s, Even (Fintype.card (P s)))
    (exit : (Σ s, P s) → Prop) [DecidablePred exit]
    (pair : {p : (Σ s, P s) // ¬exit p} → {p : (Σ s, P s) // ¬exit p})
    (hinv : Function.Involutive pair) (hfree : ∀ p, pair p ≠ p) :
    Even (Fintype.card {p : (Σ s, P s) // exit p}) := by
  classical
  have hTotal : Even (Fintype.card (Σ s, P s)) := by
    rw [Fintype.card_sigma]
    exact Finset.even_sum (fun s => Fintype.card (P s)) (fun s _ => localEven s)
  have hPair := even_card_of_pairing pair hinv hfree
  have hSplit :
      Fintype.card {p : (Σ s, P s) // exit p} +
      Fintype.card {p : (Σ s, P s) // ¬exit p} = Fintype.card (Σ s, P s) := by
    simpa using Fintype.card_congr (Equiv.sumCompl exit)
  rw [← hSplit] at hTotal
  exact (Nat.even_add.mp hTotal).mpr hPair

/-- Reversing the initial segment of an end-to-start path is a legal rotation
when the current endpoint is adjacent to the pivot and the pivot is not the start. -/
private theorem rotate_path {V : Type} (G : SimpleGraph V) (front tail : List V) (u z : V)
    (hmem : front.head? = some u) (hadj : G.Adj u z)
    (hpath : List.IsChain G.Adj (front ++ z :: tail))
    (hnodup : (front ++ z :: tail).Nodup) :
    List.IsChain G.Adj (front.reverse ++ z :: tail) ∧
      (front.reverse ++ z :: tail).Nodup ∧
      (front.reverse ++ z :: tail).Perm (front ++ z :: tail) := by
  have he := (List.reverse_perm front).append_right (z :: tail)
  refine ⟨List.isChain_split.mpr ⟨?_, (List.isChain_split.mp hpath).2⟩,
    he.nodup_iff.mpr hnodup, he⟩
  cases front with
  | nil => simp at hmem
  | cons x xs =>
    have hx : x = u := by simpa using hmem
    subst x
    have hf : List.IsChain G.Adj (u :: xs) :=
      ((List.isChain_split.mp hpath).1).left_of_append
    have hr : List.IsChain G.Adj (u :: xs).reverse :=
      List.isChain_reverse.mpr (hf.imp (fun _ _ h => h.symm))
    rw [List.reverse_cons, List.append_assoc]
    change List.IsChain G.Adj (xs.reverse ++ u :: [z])
    exact List.isChain_split.mpr ⟨by simpa using hr, List.isChain_pair.mpr hadj⟩

/-- Choosing the first occurrence of a pivot by its index makes the reverse move
computationally deterministic. -/
private theorem rotation_involutive_at_split {V : Type} [DecidableEq V]
    (u : List V) (z : V) (v : List V) (hz : z ∉ u) :
    let f := fun l : List V => (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)
    f (f (u ++ z :: v)) = u ++ z :: v := by
  dsimp
  have hi : (u ++ z :: v).idxOf z = u.length := by
    rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self, Nat.add_zero]
  have hr : z ∉ u.reverse := by simpa using hz
  have hj : (u.reverse ++ z :: v).idxOf z = u.reverse.length := by
    rw [List.idxOf_append_of_notMem hr, List.idxOf_cons_self, Nat.add_zero]
  simp [hi, hj]



open Finset

variable {V : Type} [DecidableEq V]

/-- A rooted path is stored backwards, with the first two chosen vertices at
the end, and contains every vertex of the designated set. -/
private def IsState (G : SimpleGraph V) (a b : V) (R : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ (∃ q : List V, p = q ++ [b,a]) ∧
    3 ≤ p.length ∧ ∀ v ∈ R, v ∈ p

private def State (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {p : List V // IsState G a b R p}

variable {G : SimpleGraph V} {a b : V} {R : Finset V}

private instance [Finite V] : Finite (State G a b R) := by
  classical
  let := Fintype.ofFinite V
  exact Finite.of_injective (fun p : State G a b R => (⟨p.val, p.property.1⟩ : {l : List V // l.Nodup}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {l : List V // l.Nodup} => p.val) h))

private noncomputable instance [Fintype V] : Fintype (State G a b R) := by
  classical
  exact Fintype.ofFinite (State G a b R)

private theorem two_head_vertices (p : State G a b R) : ∃ u v w q, p.val = u :: v :: w :: q := by
  rcases p with ⟨p, hp⟩
  have hl : 3 ≤ p.length := hp.2.2.2.1
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w,q⟩⟩⟩ <;> simp_all

private def head (p : State G a b R) : V :=
  p.val.head (by have h := p.property.2.2.2.1; intro hn; simp [hn] at h)

private def pred (p : State G a b R) : V :=
  p.val.tail.head (by obtain ⟨u,v,w,q,h⟩ := two_head_vertices p; simp [h])

private theorem head_adj_pred (p : State G a b R) : G.Adj (head p) (pred p) := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  have hc := p.property.2.1
  rw [h, List.isChain_cons_cons] at hc
  simpa [head, pred, h] using hc.1

private theorem anchor_not_pred (p : State G a b R) : pred p ≠ a := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have ht : p.val.getLast? = some a := by simp [hs]
  suffices hne : v ≠ a by simpa [pred,h] using hne
  have hn := p.property.1
  rw [h] at ht hn
  simp only [List.getLast?_cons_cons] at ht
  have hm : a ∈ w :: q := List.mem_of_mem_getLast? (by rw [ht]; simp)
  have hv : v ∉ w :: q := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  intro e
  exact hv (e.symm ▸ hm)

private theorem heads_not_anchor (p : State G a b R) : head p ≠ a ∧ head p ≠ b := by
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have hn := p.property.1
  have hl := p.property.2.2.2.1
  rw [hs] at hn hl
  have hsne : s ≠ [] := by intro h; simp [h] at hl
  rcases s with _ | ⟨u, us⟩
  · cases hsne rfl
  have hnot : u ∉ us ++ [b,a] := (List.nodup_cons.mp hn).1
  constructor
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]

/-- Ordinary ports choose an incident forward edge different from the predecessor.
There is also a single deletion port if the endpoint is not required. -/
private def Port (p : State G a b R) :=
  { w : V // G.Adj (head p) w ∧ w ≠ pred p } ⊕ { u : Unit // head p ∉ R }

private instance [Fintype V] [DecidableRel G.Adj] (p : State G a b R) : Fintype (Port p) := by
  unfold Port
  infer_instance

private theorem port_card_even [Fintype V] [DecidableRel G.Adj]
    (parity : ∀ v, v ≠ a → v ≠ b → (Odd (G.degree v) ↔ v ∈ R))
    (p : State G a b R) : Even (Fintype.card (Port p)) := by
  have hpred := head_adj_pred p
  have he := heads_not_anchor p
  have hpar := parity (head p) he.1 he.2
  let S := (G.neighborFinset (head p)).erase (pred p)
  let e : { w : V // G.Adj (head p) w ∧ w ≠ pred p } ≃ ↥S :=
    Equiv.subtypeEquivRight fun w => by simp [S, and_comm]
  have h1 : Fintype.card { w : V // G.Adj (head p) w ∧ w ≠ pred p } =
      G.degree (head p) - 1 := by
    rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hpred),
      G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree (head p) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨pred p, (G.mem_neighborFinset _ _).mpr hpred⟩
  unfold Port
  rw [Fintype.card_sum, h1]
  by_cases hr : head p ∈ R
  · have h0 : Fintype.card { u : Unit // head p ∉ R } = 0 := by
      letI : IsEmpty { u : Unit // head p ∉ R } := ⟨fun x => x.property hr⟩
      exact Fintype.card_eq_zero
    rw [h0, Nat.add_zero]
    obtain ⟨k,hk⟩ := hpar.mpr hr
    exact ⟨k, by omega⟩
  · have hU : Fintype.card { u : Unit // head p ∉ R } = 1 := by
      let E : { u : Unit // head p ∉ R } ≃ Unit :=
        ⟨Subtype.val, fun _ => ⟨(),hr⟩, fun _ => Subtype.ext (Subsingleton.elim _ _),
          fun _ => Subsingleton.elim _ _⟩
      simp [Fintype.card_congr E]
    rw [hU, Nat.sub_add_cancel hpos]
    exact Nat.not_odd_iff_even.mp (fun h => hr (hpar.mp h))


private theorem head_eq_of_cons (p : State G a b R) {x : V} {xs : List V}
    (h : p.val = x :: xs) : head p = x := by simp [head, h]

private theorem pred_eq_of_cons_cons (p : State G a b R) {x y : V} {xs : List V}
    (h : p.val = x :: y :: xs) : pred p = y := by simp [pred, h]

private theorem head_not_mem_tail (p : State G a b R) :
    head p ∉ p.val.tail := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [head_eq_of_cons p h, h]
  have hn := p.property.1
  rw [h] at hn
  exact (List.nodup_cons.mp hn).1

private theorem anchor_in_state (p : State G a b R) : a ∈ p.val := by
  obtain ⟨q,hq⟩ := p.property.2.2.1
  simp [hq]

private theorem extend_state (p : State G a b R) (v : V)
    (hv : v ∉ p.val) (ha : G.Adj (head p) v) : IsState G a b R (v :: p.val) := by
  obtain ⟨u,w,x,l,he⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  refine ⟨List.nodup_cons.mpr ⟨hv,p.property.1⟩, ?_,
    ⟨v :: q, by simp [hq]⟩, ?_, fun z hz => List.mem_cons_of_mem _ (p.property.2.2.2.2 _ hz)⟩
  · have hc := p.property.2.1
    have hp : G.Adj v u := by simpa [head,he] using ha.symm
    simpa [he, List.isChain_cons_cons] using And.intro hp (show (u :: w :: x :: l).IsChain G.Adj by rwa [he] at hc)
  · have h := p.property.2.2.2.1
    simp only [List.length_cons]
    omega

private theorem delete_state (hR : 3 ≤ R.card) (p : State G a b R)
    (hr : head p ∉ R) : IsState G a b R p.val.tail := by
  classical
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s,hs⟩ := p.property.2.2.1
  have hsn : s ≠ [] := by
    intro hnil
    have hl := p.property.2.2.2.1
    simp [hs, hnil] at hl
  have hRmem : ∀ x ∈ R, x ∈ p.val.tail := by
    intro x hx
    have hm := p.property.2.2.2.2 x hx
    rw [h] at hm ⊢
    rcases List.mem_cons.mp hm with he | he
    · exact (hr ((head_eq_of_cons p h).trans he.symm ▸ hx)).elim
    · exact he
  have hlen : 3 ≤ p.val.tail.length := hR.trans
    ((card_le_card (show R ⊆ p.val.tail.toFinset from
       fun x hx => List.mem_toFinset.mpr (hRmem x hx))).trans (List.toFinset_card_le _))
  refine ⟨p.property.1.tail, p.property.2.1.tail, ?_, hlen, hRmem⟩
  cases s with
  | nil => contradiction
  | cons x xs => exact ⟨xs, by simp [hs]⟩

/-- A rotation at a pivot other than the first prescribed vertex preserves the root edge. -/
private theorem rotate_state_of_split (p : State G a b R) (front back : List V) (z : V)
    (hsplit : p.val = front ++ z :: back) (hne : front ≠ [])
    (hza : z ≠ a) (hAdj : G.Adj (head p) z) :
    IsState G a b R (front.reverse ++ z :: back) := by
  have hfront : front.head? = some (head p) := by
    cases front with
    | nil => contradiction
    | cons u us => simp [head,hsplit]
  obtain ⟨hchain, hn, he⟩ := rotate_path G front back (head p) z hfront hAdj
    (hsplit ▸ p.property.2.1) (hsplit ▸ p.property.1)
  have hstate : (front.reverse ++ z :: back).length = p.val.length :=
    he.length_eq.trans (congrArg List.length hsplit).symm
  have hRmem (x : V) (hx : x ∈ R) : x ∈ front.reverse ++ z :: back :=
    he.mem_iff.mpr (hsplit ▸ p.property.2.2.2.2 _ hx)
  refine ⟨hn, hchain, ?_, hstate.symm ▸ p.property.2.2.2.1, hRmem⟩
  obtain ⟨q,hq⟩ := p.property.2.2.1
  have hpivot : z ∈ q ++ [b,a] := by rw [← hq, hsplit]; simp
  rcases List.mem_append.mp hpivot with hqz | hab
  · obtain ⟨l₁,l₂,hq'⟩ := List.mem_iff_append.mp hqz
    have hfront' : z ∉ front := by
      intro h
      have hn' := p.property.1
      rw [hsplit] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₁ : p.val.idxOf z = front.length := by
      rw [hsplit, List.idxOf_append_of_notMem hfront', List.idxOf_cons_self, Nat.add_zero]
    have hl : z ∉ l₁ := by
      intro h
      have hn' := p.property.1
      rw [hq,hq',List.append_assoc] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₂ : p.val.idxOf z = l₁.length := by
      rw [hq,hq',List.append_assoc, List.idxOf_append_of_notMem hl]
      simp
    have heq : front.length = l₁.length := h₁.symm.trans h₂
    have htail : z :: back = (z :: l₂) ++ [b,a] := by
      have h₃ := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
      rw [hq', List.append_assoc, heq] at h₃
      simpa [heq] using h₃
    exact ⟨front.reverse ++ z :: l₂, by rw [htail,← List.append_assoc]⟩
  · have hb : z = b := by simpa [hza] using hab
    subst z
    have hz : b ∉ front := by
      intro h
      have hnp := p.property.1
      rw [hsplit] at hnp
      exact (hnp.disjoint h (by simp) : False)
    have hzq : b ∉ q := by
      intro h
      exact ((hq ▸ p.property.1).disjoint h (by simp) : False)
    have hlen : front.length = q.length := by
      have h₁ : p.val.idxOf b = front.length := by
        rw [hsplit,List.idxOf_append_of_notMem hz,List.idxOf_cons_self,Nat.add_zero]
      have h₂ : p.val.idxOf b = q.length := by
        rw [hq,List.idxOf_append_of_notMem hzq,List.idxOf_cons_self,Nat.add_zero]
      exact h₁.symm.trans h₂
    have ht := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
    have hbck : b :: back = [b,a] := by simpa [hlen] using ht
    exact ⟨front.reverse, congrArg (fun l => front.reverse ++ l) hbck⟩


private def rotating (z : V) (l : List V) : List V :=
  (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)

private theorem rotate_partner (p : State G a b R) (z : V)
    (hz : z ∈ p.val) (hza : z ≠ a) (hzp : z ≠ pred p) (ha : G.Adj (head p) z) :
    ∃ q : State G a b R, q.val = rotating z p.val ∧ G.Adj (head q) z ∧
      z ≠ pred q ∧ z ∈ q.val ∧ q ≠ p ∧ rotating z q.val = p.val := by
  obtain ⟨f,s,hs⟩ := List.mem_iff_append.mp hz
  have hf : 2 ≤ f.length := by
    rcases f with _ | ⟨u, _ | ⟨v,fs⟩⟩
    · have hhead : head p = z := by simp [head,hs]
      exact False.elim (G.loopless.irrefl z (hhead ▸ ha))
    · have hpred : pred p = z := by simp [pred,hs]
      exact False.elim (hzp hpred.symm)
    · simp
  have hzmem : z ∉ f := by
    intro h
    exact ((hs ▸ p.property.1).disjoint h (by simp) : False)
  have hrot : rotating z p.val = f.reverse ++ z :: s := by
    rw [rotating,hs,List.idxOf_append_of_notMem hzmem,List.idxOf_cons_self,Nat.add_zero]
    simp
  let q : State G a b R := ⟨_, rotate_state_of_split p f s z hs (by intro hn; simp [hn] at hf) hza ha⟩
  have hq : q.val = f.reverse ++ z :: s := rfl
  have hzmem' : z ∉ f.reverse := by simpa using hzmem
  have hrl : 2 ≤ f.reverse.length := by simpa using hf
  obtain ⟨y,v,tl,hrev⟩ : ∃ y v tl, f.reverse = y :: v :: tl := by
    generalize he : f.reverse = l at hrl
    rcases l with _ | ⟨y, _ | ⟨v,tl⟩⟩ <;> simp_all
  have hq' : q.val = y :: v :: (tl ++ z :: s) := by simp [hq,hrev]
  have hqhand : G.Adj (head q) z := by
    have hp := p.property.2.1
    rw [hs] at hp
    have hchain : (f ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr ((List.isChain_split.mp hp).1.imp (fun _ _ h => h.symm))
    rw [List.reverse_append,hrev] at hchain
    have hr : G.Adj z y := (List.isChain_cons_cons.mp hchain).1
    rw [head_eq_of_cons q hq']
    exact hr.symm
  have hqpred : z ≠ pred q := by
    rw [pred_eq_of_cons_cons q hq']
    intro he
    exact hzmem' (by simp [hrev, he])
  have hneq : q ≠ p := by
    intro he
    have len := hf
    rcases f with _ | ⟨u,us⟩
    · simp at len
    have hphead : head p = u := by simp [head,hs]
    have hqhead : head q = u := he ▸ hphead
    have htail := head_not_mem_tail q
    rw [hqhead] at htail
    apply htail
    have hspos : 0 < us.reverse.length := by simp at len ⊢; omega
    have hrev' : q.val = us.reverse ++ u :: z :: s := by simp [hq,List.reverse_cons]
    rw [hrev']
    generalize h' : us.reverse = t at hspos ⊢
    cases t with
    | nil => simp at hspos
    | cons k ks => simp
  refine ⟨q,hrot.symm,hqhand,hqpred,by simp [hq],hneq,?_⟩
  have hi : rotating z (rotating z (f ++ z :: s)) = f ++ z :: s := rotation_involutive_at_split f z s hzmem
  have hfirst : rotating z (f ++ z :: s) = q.val := by rw [← hs]; exact hrot.trans hq.symm
  exact (congrArg (rotating z) hfirst.symm).trans (hi.trans hs.symm)


private def Port.key {p : State G a b R} (k : Port p) : Option V :=
  Sum.elim (fun w => some w.val) (fun _ => none) k

private theorem Port.key_injective {p : State G a b R} : Function.Injective (Port.key (p := p)) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext (Option.some.inj h))
    | inr v => cases h
  | inr u =>
    cases v with
    | inl v => cases h
    | inr v => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim _ _))

private abbrev TotalPort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  Σ p : State G a b R, Port p

private def IsExit (q : TotalPort G a b R) : Prop := q.2.key = some a

private abbrev FreePort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {q : TotalPort G a b R // ¬IsExit q}

private def state (p : FreePort G a b R) : State G a b R := p.val.1
private def key (p : FreePort G a b R) : Option V := p.val.2.key

private theorem totalPort_ext {u v : TotalPort G a b R} (h : u.1 = v.1)
    (hk : u.2.key = v.2.key) : u = v := by
  rcases u with ⟨p,k⟩
  rcases v with ⟨q,l⟩
  dsimp at h
  subst q
  exact congrArg (Sigma.mk p) (Port.key_injective hk)

private theorem freePort_ext {u v : FreePort G a b R} (h : (state u).val = (state v).val)
    (hk : key u = key v) : u = v :=
  Subtype.ext (totalPort_ext (Subtype.ext h) hk)

private def endpointPort (p : State G a b R) (v : V) (ha : G.Adj (head p) v)
    (hp : v ≠ pred p) (hroot : v ≠ a) : FreePort G a b R :=
  ⟨⟨p, .inl ⟨v,ha,hp⟩⟩, fun h => hroot (Option.some.inj h)⟩

private def deletionPort (p : State G a b R) (hr : head p ∉ R) : FreePort G a b R :=
  ⟨⟨p, .inr ⟨(),hr⟩⟩, fun h => by change (none : Option V) = some a at h; cases h⟩

/-- The ports for a deletion and the reverse extension are paired. -/
private def DeletePair (u v : FreePort G a b R) : Prop :=
  key u = none ∧ key v = some (head (state u)) ∧
    (state u).val = head (state u) :: (state v).val

/-- The ports for the two orientations of the same path rotation are paired. -/
private def RotationPair (u v : FreePort G a b R) : Prop :=
  ∃ z : V, key u = some z ∧ key v = some z ∧ z ∈ (state u).val ∧ z ∈ (state v).val ∧
    (state v).val = rotating z (state u).val ∧ (state u).val = rotating z (state v).val ∧
    state u ≠ state v

private def PortPair (u v : FreePort G a b R) : Prop :=
  DeletePair u v ∨ DeletePair v u ∨ RotationPair u v

private theorem portPair_symm {u v : FreePort G a b R} (h : PortPair u v) : PortPair v u := by
  rcases h with h | h | ⟨z,hk,hl,hm,hn,hr,hs,hd⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z,hl,hk,hn,hm,hs,hr,hd.symm⟩)

private theorem portPair_ne {u v : FreePort G a b R} (h : PortPair u v) : u ≠ v := by
  intro eq
  subst v
  rcases h with ⟨hk,hl,_⟩ | ⟨hk,hl,_⟩ | ⟨_,_,_,_,_,_,_,hn⟩
  · rw [hk] at hl
    cases hl
  · rw [hk] at hl
    cases hl
  · exact hn rfl

private theorem delete_pair_key_absent {u v : FreePort G a b R} {z : V}
    (h : DeletePair v u) (hz : key u = some z) : z ∉ (state u).val := by
  have he := Option.some.inj (h.2.1.symm.trans hz)
  have hn := (state v).property.1
  rw [h.2.2,he] at hn
  exact (List.nodup_cons.mp hn).1

private theorem portPair_unique {u v w : FreePort G a b R} (hv : PortPair u v)
    (hw : PortPair u w) : v = w := by
  rcases hv with dv | ev | ⟨z,hzu,hzv,hzm,_,hv,_,_⟩
  · rcases hw with dw | ew | ⟨t,ht,_,_,_,_,_,_⟩
    · exact freePort_ext (List.cons.inj (dv.2.2.symm.trans dw.2.2)).2
        (dv.2.1.trans dw.2.1.symm)
    · cases dv.1.symm.trans ew.2.1
    · cases dv.1.symm.trans ht
  · rcases hw with dw | ew | ⟨t,ht,_,htm,_,_,_,_⟩
    · cases dw.1.symm.trans ev.2.1
    · have he := Option.some.inj (ev.2.1.symm.trans ew.2.1)
      exact freePort_ext (ev.2.2.trans (by rw [he]; exact ew.2.2.symm)) (ev.1.trans ew.1.symm)
    · exact (delete_pair_key_absent ev ht htm).elim
  · rcases hw with dw | ew | ⟨t,ht,htw,_,_,hw,_,_⟩
    · cases dw.1.symm.trans hzu
    · exact (delete_pair_key_absent ew hzu hzm).elim
    · have he := Option.some.inj (hzu.symm.trans ht)
      exact freePort_ext (hv.trans (by rw [he]; exact hw.symm)) (hzv.trans (by rw [he]; exact htw.symm))

private theorem pred_mem_state (p : State G a b R) : pred p ∈ p.val := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [pred_eq_of_cons_cons p h, h]
  simp

private theorem portPair_exists (hR : 3 ≤ R.card) (u : FreePort G a b R) :
    ∃ v, PortPair u v := by
  rcases u with ⟨⟨p, pport⟩, hport⟩
  cases pport with
  | inr deletion =>
    let q : State G a b R := ⟨_,delete_state hR p deletion.property⟩
    obtain ⟨x,y,z,l,hp⟩ := two_head_vertices p
    have hq : q.val = y :: z :: l := by simp [q,hp]
    have hpx := head_eq_of_cons p hp
    have hpy := pred_eq_of_cons_cons p hp
    have hadj : G.Adj (head q) (head p) := by
      rw [head_eq_of_cons q hq, hpx]
      simpa [hpx,hpy] using (head_adj_pred p).symm
    have hnp : head p ∉ q.val := head_not_mem_tail p
    have hpred : head p ≠ pred q := fun h => hnp (h.symm ▸ pred_mem_state q)
    let v := endpointPort q (head p) hadj hpred (heads_not_anchor p).1
    exact ⟨v,Or.inl ⟨rfl,rfl,by change p.val = head p :: q.val; rw [hp,hpx,hq]⟩⟩
  | inl slot =>
    have hz := slot.property
    have hza : slot.val ≠ a := fun h => hport (congrArg some h)
    by_cases hm : slot.val ∈ p.val
    · obtain ⟨q,hq,hadj,hp,hmq,hne,hi⟩ :=
        rotate_partner p slot.val hm hza hz.2 hz.1
      let v := endpointPort q slot.val hadj hp hza
      exact ⟨v,Or.inr (Or.inr ⟨slot.val,rfl,rfl,hm,hmq,hq,hi.symm,hne.symm⟩)⟩
    · let q : State G a b R := ⟨_,extend_state p slot.val hm hz.1⟩
      have hq : q.val = slot.val :: p.val := rfl
      have hqr : head q ∉ R := by
        rw [head_eq_of_cons q hq]
        exact fun h => hm (p.property.2.2.2.2 _ h)
      let v := deletionPort q hqr
      exact ⟨v,Or.inr (Or.inl ⟨rfl,by change some slot.val = some (head q); rw [head_eq_of_cons q hq],
        by change q.val = head q :: p.val; rw [hq,head_eq_of_cons q hq]⟩)⟩



/-- If all non-anchor vertices have odd degree precisely when required, any
closing rooted path through the required set has a different closing partner. -/
private theorem exists_second_closure [Fintype V] [DecidableRel G.Adj]
    (hR : 3 ≤ R.card)
    (parity : ∀ v, v ≠ a → v ≠ b → (Odd (G.degree v) ↔ v ∈ R))
    (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ q : State G a b R, q ≠ p ∧ G.Adj (head q) a := by
  classical
  let pair : FreePort G a b R → FreePort G a b R := fun u =>
    Classical.choose (portPair_exists hR u)
  have hpair (u : FreePort G a b R) : PortPair u (pair u) :=
    Classical.choose_spec (portPair_exists hR u)
  have hi : Function.Involutive pair := fun u =>
    portPair_unique (hpair (pair u)) (portPair_symm (hpair u))
  have hf (u : FreePort G a b R) : pair u ≠ u := (portPair_ne (hpair u)).symm
  have hEven : Even (Fintype.card {u : TotalPort G a b R // IsExit u}) :=
    even_unpaired_ports Port (port_card_even parity) IsExit pair hi hf
  by_contra! h
  let first : {u : TotalPort G a b R // IsExit u} :=
    ⟨⟨p, .inl ⟨a,hclose,(anchor_not_pred p).symm⟩⟩,rfl⟩
  have heq (u : {u : TotalPort G a b R // IsExit u}) : u = first := by
    have he : u.val.2.key = some a := u.property
    have ha : G.Adj (head u.val.1) a := by
      rcases u with ⟨⟨t,k⟩, hk⟩
      cases k with
      | inl c =>
        have eq : c.val = a := Option.some.inj hk
        simpa only [eq] using c.property.1
      | inr c => cases hk
    have hstate : u.val.1 = p := Classical.byContradiction fun hn => h u.val.1 hn ha
    exact Subtype.ext (totalPort_ext hstate he)
  let e : {u : TotalPort G a b R // IsExit u} ≃ Unit :=
    ⟨fun _ => (), fun _ => first, fun u => (heq u).symm, fun _ => Subsingleton.elim _ _⟩
  rw [Fintype.card_congr e] at hEven
  simp at hEven


/-- At most two neighbors in the selected vertex set force a path with prescribed
first edge and length to have a unique vertex sequence. -/
private theorem anchored_chains_unique
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (x y : V) (xs ys : List V)
    (hxs : (x :: y :: xs).IsChain G.Adj) (hys : (x :: y :: ys).IsChain G.Adj)
    (hnx : (x :: y :: xs).Nodup) (hny : (x :: y :: ys).Nodup)
    (hrx : ∀ v ∈ x :: y :: xs, v ∈ R) (hry : ∀ v ∈ x :: y :: ys, v ∈ R)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing x y ys with
  | nil => simpa using (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons u us ih =>
    cases ys with
    | nil => simp at hlen
    | cons v vs =>
      have hxy : G.Adj y x := hxs.rel.symm
      have hyu : G.Adj y u := hxs.of_cons.rel
      have hyv : G.Adj y v := hys.of_cons.rel
      have hxu : x ≠ u := fun h => (List.nodup_cons.mp hnx).1 (by rw [h]; simp)
      have hxv : x ≠ v := fun h => (List.nodup_cons.mp hny).1 (by rw [h]; simp)
      obtain rfl : u = v := deg y (hrx _ (by simp)) x u v (hrx _ (by simp)) (hrx _ (by simp))
        (hry _ (by simp)) hxy hyu hyv hxu hxv
      congr 1
      exact ih y u vs hxs.of_cons hys.of_cons hnx.tail hny.tail
        (fun w hw => hrx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hry w (List.mem_cons_of_mem _ hw))
        (Nat.succ.inj hlen)

private theorem state_unique_on_support
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (p q : State G a b R)
    (hp : ∀ v ∈ p.val, v ∈ R) (hq : ∀ v ∈ q.val, v ∈ R) : q = p := by
  have hsize (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) :
      t.val.length = R.card := by
    have he : t.val.toFinset = R := by
      ext x
      exact ⟨fun hm => ht x (List.mem_toFinset.mp hm),
        fun hm => List.mem_toFinset.mpr (t.property.2.2.2.2 x hm)⟩
    exact (List.toFinset_card_of_nodup t.property.1).symm.trans (congrArg Finset.card he)
  obtain ⟨sp,hsp⟩ := p.property.2.2.1
  obtain ⟨sq,hsq⟩ := q.property.2.2.1
  have hlen : sp.reverse.length = sq.reverse.length := by
    have he := (hsize p hp).trans (hsize q hq).symm
    rw [hsp,hsq] at he
    simp at he ⊢
    exact he
  have hrev (t : State G a b R) (s : List V) (ht : t.val = s ++ [b,a]) :
      t.val.reverse = a :: b :: s.reverse := by simp [ht]
  have hn (t : State G a b R) : t.val.reverse.Nodup := List.nodup_reverse.mpr t.property.1
  have hc (t : State G a b R) : t.val.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (t.property.2.1.imp (fun _ _ h => h.symm))
  have hr (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) : ∀ v ∈ t.val.reverse, v ∈ R :=
    fun v hv => ht v (List.mem_reverse.mp hv)
  have he := anchored_chains_unique deg a b sp.reverse sq.reverse
    (hrev p sp hsp ▸ hc p) (hrev q sq hsq ▸ hc q)
    (hrev p sp hsp ▸ hn p) (hrev q sq hsq ▸ hn q)
    (hrev p sp hsp ▸ hr p hp) (hrev q sq hsq ▸ hr q hq) hlen
  apply Subtype.ext
  apply List.reverse_injective
  rw [hrev p sp hsp, hrev q sq hsq, he]

/-- A closed anchored state gives a graph cycle whose length is its path-list size. -/
private theorem cycle_of_closure (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.val.length := by
  obtain ⟨u,v,w,l,hp⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  let L := a :: p.val
  have hL : L.IsChain G.Adj := by
    change (a :: p.val).IsChain G.Adj
    rw [hp, List.isChain_cons_cons]
    exact ⟨by simpa [head,hp] using hclose.symm, hp ▸ p.property.2.1⟩
  let hne : L ≠ [] := by exact List.cons_ne_nil _ _
  let c := SimpleGraph.Walk.ofSupport L hne hL
  have hend : L.getLast hne = a := by simp [L,hq]
  let c' : G.Walk a a := c.copy rfl hend
  have hcL : c'.support = L := (c.support_copy rfl hend).trans
    (SimpleGraph.Walk.support_ofSupport hne hL)
  have hlen : c'.length = p.val.length := by
    rw [show c'.length = c.length from c.length_copy rfl hend]
    simpa [L] using (SimpleGraph.Walk.length_ofSupport hne hL)
  refine ⟨c',?_,hlen⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simpa only [hlen] using p.property.2.2.2.1⟩
  have hnotnil : ¬c'.Nil := by
    intro h
    have h0 := h.length_eq_zero
    have h3 := p.property.2.2.2.1
    omega
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil c' hnotnil, hcL]
  exact p.property.1

/-- An induced cycle with the indicated parity away from the selected edge
cannot be a longest cycle. -/
private theorem longer_cycle_of_degree_parity [Fintype V] [DecidableRel G.Adj]
    (hR : 3 ≤ R.card)
    (parity : ∀ v, v ≠ a → v ≠ b → (Odd (G.degree v) ↔ v ∈ R))
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (p : State G a b R) (hclose : G.Adj (head p) a) (hr : ∀ v ∈ p.val, v ∈ R) :
    ∃ c : G.Walk a a, c.IsCycle ∧ R.card < c.length := by
  obtain ⟨q,hne,hq⟩ := exists_second_closure hR parity p hclose
  have hrt : R ⊆ q.val.toFinset := fun v hv => List.mem_toFinset.mpr (q.property.2.2.2.2 v hv)
  have hproper : R ⊂ q.val.toFinset := by
    apply ssubset_of_subset_of_ne hrt
    intro h
    exact hne (state_unique_on_support deg p q hr (fun v hv => h.symm ▸ List.mem_toFinset.mpr hv))
  obtain ⟨c,hc,hlen⟩ := cycle_of_closure q hq
  refine ⟨c,hc,?_⟩
  rw [hlen, ← List.toFinset_card_of_nodup q.property.1]
  exact card_lt_card hproper


open Finset Submodule

/-- The boundary of a single edge over the field of two elements. -/
private def endpointVector {V : Type} [DecidableEq V] (a b : V) : V → ZMod 2 :=
  fun v => (if a = v then 1 else 0) + (if b = v then 1 else 0)

private theorem endpointVector_compose {V : Type} [DecidableEq V] (a b c : V) :
    endpointVector a b + endpointVector b c = endpointVector a c := by
  ext x
  change endpointVector a b x + endpointVector b c x = _
  simp only [endpointVector]
  split <;> split <;> split <;> decide

/-- Every zero-sum assignment of parity charges can be obtained as the boundary
of edge coefficients on a finite connected graph. -/
private theorem incidence_prescribe_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (f : V → ZMod 2) (hf : ∑ v, f v = 0) :
    ∃ c : G.Dart → ZMod 2, ∑ e, c e • endpointVector e.fst e.snd = f := by
  classical
  let L : Submodule (ZMod 2) (V → ZMod 2) :=
    Submodule.span _ (Set.range fun e : G.Dart => endpointVector e.fst e.snd)
  let r : V := Classical.choice hG.nonempty
  have hpath {u v : V} (w : G.Walk u v) : endpointVector u v ∈ L := by
    induction w with
    | @nil a =>
      have hzero : endpointVector a a = 0 := by
        ext x
        change endpointVector a a x = 0
        unfold endpointVector
        split <;> decide
      rw [hzero]
      exact L.zero_mem
    | @cons a b c hab _ ih =>
      have he : endpointVector a b ∈ L :=
        subset_span ⟨⟨(a,b),hab⟩,rfl⟩
      rw [← endpointVector_compose a b c]
      exact L.add_mem he ih
  have hrv (v : V) : endpointVector r v ∈ L := hpath ((hG r v).some)
  have hsum : ∑ v, f v • endpointVector r v = f := by
    ext x
    change (∑ v, f v • endpointVector r v) x = f x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, endpointVector, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i, f i * (if r = x then (1 : ZMod 2) else 0)) = 0 := by
      rw [← Finset.sum_mul, hf, zero_mul]
    have hsecond : (∑ i, f i * (if i = x then (1 : ZMod 2) else 0)) = f x := by
      simp
    rw [hfirst, hsecond, zero_add]
  have hmem : f ∈ L := hsum ▸ L.sum_mem (fun v _ => L.smul_mem (f v) (hrv v))
  exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem

/-- Each group of vertices can send its signed charge to a reachable root
when the total charge for that root is zero. -/
private theorem incidence_component_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → V) (reach : ∀ v, G.Reachable (r v) v)
    (f : V → ZMod 2) (hf : ∀ x, (∑ v ∈ univ.filter (fun v => r v = x), f v) = 0) :
    ∃ c : G.Dart → ZMod 2, ∑ e, c e • endpointVector e.fst e.snd = f := by
  classical
  let L : Submodule (ZMod 2) (V → ZMod 2) :=
    Submodule.span _ (Set.range fun e : G.Dart => endpointVector e.fst e.snd)
  have hpath {u v : V} (w : G.Walk u v) : endpointVector u v ∈ L := by
    induction w with
    | @nil a =>
      have hzero : endpointVector a a = 0 := by
        ext x
        change endpointVector a a x = 0
        unfold endpointVector
        split <;> decide
      rw [hzero]
      exact L.zero_mem
    | @cons a b c hab _ ih =>
      have he : endpointVector a b ∈ L :=
        subset_span ⟨⟨(a,b),hab⟩,rfl⟩
      rw [← endpointVector_compose a b c]
      exact L.add_mem he ih
  have hrv (v : V) : endpointVector (r v) v ∈ L := hpath ((reach v).some)
  have hsum : ∑ v, f v • endpointVector (r v) v = f := by
    ext x
    change (∑ v, f v • endpointVector (r v) v) x = f x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, endpointVector, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i, f i * (if r i = x then (1 : ZMod 2) else 0)) = 0 := by
      simpa only [Finset.sum_filter, mul_ite, mul_one, mul_zero] using hf x
    have hsecond : (∑ i, f i * (if i = x then (1 : ZMod 2) else 0)) = f x := by
      simp
    rw [hfirst, hsecond, zero_add]
  have hmem : f ∈ L := hsum ▸ L.sum_mem (fun v _ => L.smul_mem (f v) (hrv v))
  exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem


private theorem sum_darts_at {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Dart → ZMod 2) (v : V) :
    (∑ d : G.Dart, if d.fst = v then c d else 0) =
      ∑ w : G.neighborSet v, c (G.dartOfNeighborSet v w) := by
  classical
  let S := (univ : Finset G.Dart).filter (fun d => d.fst = v)
  have hOut : ∑ d : G.Dart, (if d.fst = v then c d else 0) = ∑ d ∈ S, c d := by
    rw [Finset.sum_filter]
  rw [hOut, ← Finset.sum_attach]
  let e : ↥S ≃ G.neighborSet v := {
    toFun := fun d => ⟨d.val.snd,
      (show d.val.fst = v from (mem_filter.mp d.property).2) ▸ d.val.adj⟩
    invFun := fun w => ⟨G.dartOfNeighborSet v w, by simp [S]⟩
    left_inv := by
      intro d
      apply Subtype.ext
      have he : d.val.fst = v := (mem_filter.mp d.property).2
      ext <;> simp [he]
    right_inv := by intro w; rfl
  }
  exact Fintype.sum_equiv e (fun d => c d.val) (fun w => c (G.dartOfNeighborSet v w)) (by
    intro d
    exact congrArg c (congrArg (fun x : ↥S => x.val) (e.symm_apply_apply d).symm))

private theorem two_values (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem subgraph_realizes_coefficients {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Dart → ZMod 2) :
    ∃ K : SimpleGraph V, K ≤ G ∧ ∃ _ : DecidableRel K.Adj, ∀ v : V,
      (K.degree v : ZMod 2) = ∑ d : G.Dart, c d * endpointVector d.fst d.snd v := by
  classical
  let k (v : V) (w : G.neighborSet v) :=
    c (G.dartOfNeighborSet v w) + c (G.dartOfNeighborSet v w).symm
  let K : SimpleGraph V := {
    Adj := fun v w => ∃ h : G.Adj v w, k v ⟨w,h⟩ = 1
    symm := ⟨fun {x y} h => by
      obtain ⟨hxy,hk⟩ := h
      refine ⟨hxy.symm,?_⟩
      rw [← hk]
      exact add_comm _ _⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.choose⟩
  }
  letI : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨K,fun _ _ h => h.choose,inferInstance,?_⟩
  intro v
  let T := (univ : Finset (G.neighborSet v)).filter (fun w => k v w = 1)
  let e : K.neighborSet v ≃ ↥T := {
    toFun := fun w => ⟨⟨w.val,w.property.choose⟩,mem_filter.mpr ⟨mem_univ _,w.property.choose_spec⟩⟩
    invFun := fun w => ⟨w.val.val,⟨w.val.property,(mem_filter.mp w.property).2⟩⟩
    left_inv := by intro w; rfl
    right_inv := by intro w; rfl
  }
  have hcard : K.degree v = T.card :=
    (K.card_neighborSet_eq_degree v).symm.trans ((Fintype.card_congr e).trans (Fintype.card_coe T))
  rw [hcard]
  have hk (w : G.neighborSet v) : k v w = (if k v w = 1 then 1 else 0) := by
    rcases two_values (k v w) with he | he
    · simp [he]
    · simp [he]
  have hsum : (T.card : ZMod 2) = ∑ w : G.neighborSet v, k v w := by
    calc
      _ = ∑ _ ∈ T, (1 : ZMod 2) := by simp
      _ = ∑ w : G.neighborSet v, if k v w = 1 then (1 : ZMod 2) else 0 := Finset.sum_filter _ _
      _ = _ := Finset.sum_congr rfl fun w _ => (hk w).symm
  rw [hsum]
  simp only [k, Finset.sum_add_distrib, endpointVector, mul_add,
    mul_ite, mul_one, mul_zero]
  congr 1
  · exact (sum_darts_at G c v).symm
  · rw [← sum_darts_at G (fun d => c d.symm) v]
    let e' : G.Dart ≃ G.Dart := ⟨fun d => d.symm, fun d => d.symm,
      SimpleGraph.Dart.symm_involutive, SimpleGraph.Dart.symm_involutive⟩
    exact Fintype.sum_equiv e' _ _ (fun d => rfl)


open Finset

private theorem attachment_subgraph_parity {V : Type} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (r : V → V) (reach : ∀ v, A.Reachable (r v) v)
    (f : V → ZMod 2) (hf : ∀ x, (∑ v ∈ univ.filter (fun v => r v = x), f v) = 0) :
    ∃ K : SimpleGraph V, K ≤ A ∧ ∃ _ : DecidableRel K.Adj, ∀ v, (K.degree v : ZMod 2) = f v := by
  obtain ⟨c,hc⟩ := incidence_component_parity A r reach f hf
  obtain ⟨K,hKA,inst,hK⟩ := subgraph_realizes_coefficients A c
  refine ⟨K,hKA,inst,fun v => (hK v).trans ?_⟩
  have he := congrArg (fun w : V → ZMod 2 => w v) hc
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he

/-- A closed rim can be extended whenever its off-rim attachment edges can
route parity charges that are odd at all rim vertices except possibly
the two ends of the chosen edge. -/
private theorem longer_cycle_of_attachment_charges {V : Type} [Fintype V] [DecidableEq V]
    (G D A : SimpleGraph V) [DecidableRel D.Adj] [DecidableRel A.Adj]
    (dG : D ≤ G) (aG : A ≤ G)
    (R : Finset V) (a b : V) (hR : 3 ≤ R.card)
    (dR : ∀ u v, D.Adj u v → u ∈ R ∧ v ∈ R)
    (rDeg : ∀ v ∈ R, D.degree v = 2)
    (aR : ∀ u ∈ R, ∀ v ∈ R, ¬A.Adj u v)
    (r : V → V) (reach : ∀ v, A.Reachable (r v) v)
    (f : V → ZMod 2) (hf : ∀ x, (∑ v ∈ univ.filter (fun v => r v = x), f v) = 0)
    (hfParity : ∀ v, v ≠ a → v ≠ b → f v = if v ∈ R then 1 else 0)
    (p : State D a b R) (hClose : D.Adj (head p) a) (hSupport : ∀ v ∈ p.val, v ∈ R) :
    ∃ C : G.Walk a a, C.IsCycle ∧ R.card < C.length := by
  classical
  obtain ⟨K,hKA,inst,hK⟩ := attachment_subgraph_parity A r reach f hf
  let H := D ⊔ K
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hH : H ≤ G := sup_le dG (hKA.trans aG)
  have hD : D ≤ H := le_sup_left
  have hsDegree (v : V) : H.degree v = D.degree v + K.degree v := by
    have hd : Disjoint (D.neighborFinset v) (K.neighborFinset v) := by
      apply disjoint_left.mpr
      intro w hd hk
      obtain ⟨hv,hw⟩ := dR v w ((D.mem_neighborFinset v w).mp hd)
      exact aR v hv w hw (hKA ((K.mem_neighborFinset v w).mp hk))
    have hu : H.neighborFinset v = D.neighborFinset v ∪ K.neighborFinset v := by
      ext w
      simp [H]
    rw [← H.card_neighborFinset_eq_degree, hu, card_union_of_disjoint hd,
      D.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree]
  have hZero (v : V) : (D.degree v : ZMod 2) = 0 := by
    by_cases hv : v ∈ R
    · rw [rDeg v hv]
      decide
    · have hz : D.degree v = 0 := (D.degree_eq_zero v).mpr fun w h => hv (dR v w h).1
      simp [hz]
  have hParity (v : V) (hva : v ≠ a) (hvb : v ≠ b) : Odd (H.degree v) ↔ v ∈ R := by
    have hv : (H.degree v : ZMod 2) = if v ∈ R then 1 else 0 := by
      rw [hsDegree v, Nat.cast_add, hZero, zero_add, hK v, hfParity v hva hvb]
    have he := congrArg ZMod.val hv
    rw [ZMod.val_natCast] at he
    by_cases hR' : v ∈ R
    · have ht : H.degree v % 2 = 1 := by simpa [hR', ZMod.val_one_eq_one_mod] using he
      simp [Nat.odd_iff, ht,hR']
    · have ht : H.degree v % 2 = 0 := by simpa [hR', ZMod.val_one_eq_one_mod] using he
      simp [Nat.odd_iff, ht,hR']
  have hFew (v : V) (hv : v ∈ R) (x y z : V) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
      (hax : H.Adj v x) (hay : H.Adj v y) (haz : H.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
    have pull (w : V) (hw : w ∈ R) (ha : H.Adj v w) : D.Adj v w :=
      ha.resolve_right fun h => aR v hv w hw (hKA h)
    by_contra hyz
    have hs : ({x,y,z} : Finset V) ⊆ D.neighborFinset v := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (D.mem_neighborFinset _ _).mpr (pull _ hx hax)
      · exact (D.mem_neighborFinset _ _).mpr (pull _ hy hay)
      · exact (D.mem_neighborFinset _ _).mpr (pull _ hz haz)
    have hh := card_le_card hs
    have h3 : ({x,y,z} : Finset V).card = 3 := by simp [hxy,hxz,hyz]
    rw [h3,D.card_neighborFinset_eq_degree,rDeg _ hv] at hh
    omega
  let q : State H a b R :=
    ⟨p.val,p.property.1,p.property.2.1.imp (fun _ _ he => hD he),p.property.2.2⟩
  obtain ⟨C,hC,hlen⟩ := longer_cycle_of_degree_parity hR hParity hFew q (hD hClose) hSupport
  let e := SimpleGraph.Hom.ofLE hH
  refine ⟨C.map e, hC.map (show Function.Injective e from Function.injective_id), ?_⟩
  simpa using hlen


open Finset SimpleGraph

/-- A simple cycle gives a rooted path state by storing its vertex order
backwards and removing the leading copy of the root. -/
private theorem state_from_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} (a : V)
    (w : G.Walk a a) (hw : w.IsCycle) :
    ∃ p : State G a w.snd w.support.toFinset,
      G.Adj (head p) a ∧ (∀ v ∈ p.val, v ∈ w.support.toFinset) ∧
      w.support.toFinset.card = w.length := by
  have hn : ¬w.Nil := by
    intro h
    have hz := h.length_eq_zero
    have h3 := hw.three_le_length
    omega
  let t := w.reverse.support.tail
  have hwR : w.reverse.IsCycle := Walk.isCycle_reverse.mpr hw
  have htN : t.Nodup := hwR.support_nodup
  have htC : t.IsChain G.Adj := w.reverse.isChain_adj_support.tail
  have hlen : t.length = w.length := by
    simp [t,Walk.length_support]
  have hset : t.toFinset = w.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    have hmem : x ∈ w.reverse.support ↔ x ∈ w.support := by simp
    rw [← hmem, ← w.reverse.cons_tail_support]
    constructor
    · exact List.mem_cons_of_mem _
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact w.reverse.end_mem_tail_support (by simpa using hn)
      · exact hm
  have hs : ∃ s : List V, w.support = a :: w.snd :: s := by
    cases w with
    | nil => exact False.elim (hn (by simp))
    | cons h p =>
      refine ⟨p.support.tail,?_⟩
      rw [Walk.support_cons, Walk.snd_cons]
      exact congrArg (List.cons a) p.cons_tail_support.symm
  obtain ⟨s,hs⟩ := hs
  have hsuf : ∃ q : List V, t = q ++ [w.snd,a] := by
    have hrev : w.reverse.support = s.reverse ++ [w.snd,a] := by simp [Walk.support_reverse,hs]
    have he : a :: t = s.reverse ++ [w.snd,a] := w.reverse.cons_tail_support.trans hrev
    have hsn : s.reverse ≠ [] := by
      intro hn'
      have h1 := congrArg List.length he
      simp [hn'] at h1
      have h3 := hw.three_le_length
      omega
    cases hspec : s.reverse with
    | nil => exact False.elim (hsn hspec)
    | cons x xs =>
      refine ⟨xs,?_⟩
      rw [hspec] at he
      exact (List.cons.inj he).2
  let p : State G a w.snd w.support.toFinset :=
    ⟨t,htN,htC,hsuf,hlen.symm ▸ hw.three_le_length,fun v hv =>
      List.mem_toFinset.mp (hset.symm ▸ hv)⟩
  have hc : G.Adj (head p) a := by
    have he : w.reverse.support = a :: t := w.reverse.cons_tail_support.symm
    have hh := w.reverse.isChain_adj_support
    obtain ⟨u,v,z,l,h⟩ := two_head_vertices p
    have ht : t = u :: v :: z :: l := h
    rw [he,ht,List.isChain_cons_cons] at hh
    rw [head_eq_of_cons p h]
    exact hh.1.symm
  have hcard : w.support.toFinset.card = w.length := by
    exact (congrArg Finset.card hset).symm.trans ((List.toFinset_card_of_nodup htN).trans hlen)
  exact ⟨p,hc,fun v hv => hset ▸ List.mem_toFinset.mpr hv,hcard⟩


open Finset SimpleGraph

private def attachmentGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ R ∧ v ∈ R)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun hh => h.2 hh.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Realize the exact vertex order of a walk in the graph of its own edges. -/
private theorem walk_in_own_edges {V : Type} {G : SimpleGraph V} {a b : V} (c : G.Walk a b) :
    ∃ w : c.toSubgraph.spanningCoe.Walk a b,
      w.map (SimpleGraph.Hom.ofLE c.toSubgraph.spanningCoe_le) = c := by
  let f : c.toSubgraph.coe →g c.toSubgraph.spanningCoe :=
    ⟨Subtype.val, fun h => h⟩
  refine ⟨c.mapToSubgraph.map f,?_⟩
  rw [Walk.map_map]
  exact c.map_mapToSubgraph_hom

/-- If parity charges can be balanced in the attachment graph after freeing the two
ends of one designated cycle edge, the original cycle is not longest. -/
private theorem extend_cycle_of_attachment_charge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {root : V} (c : G.Walk root root) (hc : c.IsCycle)
    (a b : V) (hab : c.toSubgraph.Adj a b)
    (r : V → V) (f : V → ZMod 2)
    (reach : ∀ v, (attachmentGraph G c.support.toFinset).Reachable (r v) v)
    (hf : ∀ x, (∑ v ∈ univ.filter (fun v => r v = x), f v) = 0)
    (hPar : ∀ v, v ≠ a → v ≠ b → f v = if v ∈ c.support.toFinset then 1 else 0) :
    ∃ C : G.Walk a a, C.IsCycle ∧ c.length < C.length := by
  classical
  let R := c.support.toFinset
  let A := attachmentGraph G R
  have ha : a ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hab)
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.rotate ha
  have hdt : d.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  obtain ⟨e,he,heb,het⟩ := hd.exists_isCycle_snd_verts_eq
    (show d.toSubgraph.Adj a b by rw [hdt]; exact hab)
  let D := e.toSubgraph.spanningCoe
  obtain ⟨w,hw⟩ := walk_in_own_edges e
  have hW : w.IsCycle := (Walk.isCycle_map_iff_of_injective
    (show Function.Injective (SimpleGraph.Hom.ofLE e.toSubgraph.spanningCoe_le) from Function.injective_id)).mp
      (by rwa [hw])
  have hWsupport : w.support = e.support := by
    have h := congrArg (fun q : G.Walk a a => q.support) hw
    simpa [Walk.support_map] using h
  have hWb : w.snd = b := by
    have h := congrArg (fun q : G.Walk a a => q.getVert 1) hw
    simpa [Walk.snd,heb] using h
  have hWR : w.support.toFinset = R := by
    ext v
    simp only [hWsupport,List.mem_toFinset,R, ← Walk.mem_verts_toSubgraph]
    rw [het,hdt]
  obtain ⟨p,hP,hSupp,hCard⟩ := state_from_cycle a w hW
  have hCL : R.card = c.length := (state_from_cycle root c hc).choose_spec.2.2
  have hR : 3 ≤ R.card := hCL.symm ▸ hc.three_le_length
  have hdSup (u v : V) (hadj : D.Adj u v) : u ∈ R ∧ v ∈ R := by
    rw [← hWR]
    exact ⟨List.mem_toFinset.mpr (hWsupport.symm ▸ Walk.mem_support_of_adj_toSubgraph hadj),
      List.mem_toFinset.mpr (hWsupport.symm ▸ Walk.mem_support_of_adj_toSubgraph hadj.symm)⟩
  have hDdeg (v : V) (hv : v ∈ R) : D.degree v = 2 := by
    have hm : v ∈ e.support := by
      rw [← hWR,hWsupport] at hv
      exact List.mem_toFinset.mp hv
    have heq : D.neighborSet v = e.toSubgraph.neighborSet v := rfl
    rw [← D.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    change (D.neighborSet v).ncard = 2
    rw [heq]
    exact he.ncard_neighborSet_toSubgraph_eq_two hm
  have hApp : ∃ C : G.Walk a a, C.IsCycle ∧ w.support.toFinset.card < C.length := by
    refine longer_cycle_of_attachment_charges G D A e.toSubgraph.spanningCoe_le (fun _ _ h => h.1)
      w.support.toFinset a w.snd (hWR.symm ▸ hR) ?_ ?_ ?_ r reach f hf ?_ p hP hSupp
    · intro u v h
      exact hWR.symm ▸ hdSup u v h
    · intro v hv
      exact hDdeg v (hWR ▸ hv)
    · intro u hu v hv h
      exact h.2 ⟨hWR ▸ hu,hWR ▸ hv⟩
    · intro v hv ha'
      have hb' : v ≠ b := fun hh => ha' (hh.trans hWb.symm)
      simpa only [hWR,R] using hPar v hv hb'
  simpa [hWR,hCL] using hApp


open Finset SimpleGraph

/-- Remove one allowed anchor from each odd fiber to obtain an even charge total
in every fiber. Every removed vertex is one of the two specified anchors. -/
private theorem charges_of_anchor_cover {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (r : V → V) (a b : V)
    (cover : ∀ x, Odd (R.filter (fun v => r v = x)).card →
      ∃ v ∈ R, r v = x ∧ (v = a ∨ v = b)) :
    ∃ f : V → ZMod 2,
      (∀ x, (∑ v ∈ univ.filter (fun v => r v = x), f v) = 0) ∧
      ∀ v, v ≠ a → v ≠ b → f v = if v ∈ R then 1 else 0 := by
  classical
  let S := fun x => R.filter (fun v => r v = x)
  let O := (univ : Finset V).filter (fun x => Odd (S x).card)
  let w := fun x => if hx : Odd (S x).card then (cover x hx).choose else a
  have hw (x : V) (hx : x ∈ O) : w x ∈ R ∧ r (w x) = x ∧ (w x = a ∨ w x = b) := by
    have hp : Odd (S x).card := (mem_filter.mp hx).2
    simpa [w,hp] using (cover x hp).choose_spec
  let E := O.image w
  let F := R \ E
  let f : V → ZMod 2 := fun v => if v ∈ F then 1 else 0
  have hOne (x v : V) (hv : r v = x) : v ∈ E ↔ x ∈ O ∧ v = w x := by
    constructor
    · intro he
      obtain ⟨i,hi,hiv⟩ := mem_image.mp he
      have hi' := (hw i hi).2.1
      rw [hiv,hv] at hi'
      exact ⟨hi' ▸ hi, by simpa [← hi'] using hiv.symm⟩
    · rintro ⟨hx,rfl⟩
      exact mem_image_of_mem w hx
  have hEven (x : V) : Even (F.filter fun v => r v = x).card := by
    by_cases hx : x ∈ O
    · have hp : Odd (S x).card := (mem_filter.mp hx).2
      have hi : w x ∈ S x := mem_filter.mpr ⟨(hw x hx).1,(hw x hx).2.1⟩
      have he : (F.filter fun v => r v = x) = (S x).erase (w x) := by
        ext v
        simp only [mem_filter,mem_erase,mem_sdiff,F,S]
        by_cases hv : r v = x <;> simp [hv, hOne x v, hx, and_comm, and_left_comm]
      rw [he,card_erase_of_mem hi]
      obtain ⟨k,hk⟩ := hp
      exact ⟨k,by omega⟩
    · have hp : ¬Odd (S x).card := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      have he : (F.filter fun v => r v = x) = S x := by
        ext v
        simp only [mem_filter,mem_sdiff,F,S]
        by_cases hv : r v = x <;> simp [hv, hOne x v, hx]
      exact he.symm ▸ Nat.not_odd_iff_even.mp hp
  refine ⟨f,?_ ,?_⟩
  · intro x
    have hsum : (∑ v ∈ univ.filter (fun v => r v = x), f v) =
        ((F.filter (fun v => r v = x)).card : ZMod 2) := by
      dsimp [f]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_one]
      congr 2
      ext v
      simp [and_comm]
    rw [hsum, ZMod.natCast_eq_zero_iff_even]
    exact hEven x
  · intro v hva hvb
    have hn : v ∉ E := by
      intro hm
      obtain ⟨x,hx,hxv⟩ := mem_image.mp hm
      have ho := (hw x hx).2.2
      rw [hxv] at ho
      exact ho.elim hva hvb
    simp [f,F,hn]

private theorem extend_cycle_of_odd_attachment_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {root : V} (c : G.Walk root root) (hc : c.IsCycle)
    (a b : V) (hab : c.toSubgraph.Adj a b)
    (r : V → V) (reach : ∀ v, (attachmentGraph G c.support.toFinset).Reachable (r v) v)
    (cover : ∀ x, Odd (c.support.toFinset.filter (fun v => r v = x)).card →
      ∃ v ∈ c.support.toFinset, r v = x ∧ (v = a ∨ v = b)) :
    ∃ C : G.Walk a a, C.IsCycle ∧ c.length < C.length := by
  obtain ⟨f,hf,hParity⟩ := charges_of_anchor_cover c.support.toFinset r a b cover
  exact extend_cycle_of_attachment_charge G c hc a b hab r f reach hf hParity


open Finset SimpleGraph

private noncomputable def componentRoot {V : Type} (A : SimpleGraph V) (v : V) : V :=
  Quot.out (A.connectedComponentMk v)

private theorem componentRoot_reachable {V : Type} (A : SimpleGraph V) (v : V) :
    A.Reachable (componentRoot A v) v := by
  apply SimpleGraph.ConnectedComponent.exact
  exact Quot.out_eq _

/-- The odd attachment components are those meeting the rim in odd cardinality,
represented by one vertex per component. -/
private noncomputable def oddAttachmentRoots {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) : Finset V := by
  classical
  let r := componentRoot (attachmentGraph G R)
  exact univ.filter fun x => Odd (R.filter (fun v => r v = x)).card

/-- A longest induced cycle either has three odd attachment components, or exactly two
that do not meet consecutively along the cycle. -/
private theorem odd_attachment_obstruction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (longest : ∀ v (d : G.Walk v v), d.IsCycle → d.length ≤ c.length) :
    let R := c.support.toFinset
    let O := oddAttachmentRoots G R
    let r := componentRoot (attachmentGraph G R)
    3 ≤ O.card ∨
      O.card = 2 ∧ ∀ a b, c.toSubgraph.Adj a b →
        ¬ (r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b) := by
  classical
  dsimp
  let R := c.support.toFinset
  let A := attachmentGraph G R
  let r := componentRoot A
  let O := oddAttachmentRoots G R
  change 3 ≤ O.card ∨ O.card = 2 ∧
    ∀ a b, c.toSubgraph.Adj a b → ¬(r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b)
  have hOdd (x : V) : x ∈ O ↔ Odd (R.filter (fun v => r v = x)).card := by
    simp [O,oddAttachmentRoots,r,A]
  have hNo (a b : V) (hab : c.toSubgraph.Adj a b)
      (ha : ∀ x ∈ O, ∃ v ∈ R, r v = x ∧ (v = a ∨ v = b)) : False := by
    obtain ⟨d,hd,hl⟩ := extend_cycle_of_odd_attachment_cover G c hc a b hab r
      (componentRoot_reachable A) (fun x hx => ha x ((hOdd x).mpr hx))
    exact (Nat.not_lt_of_ge (longest a d hd)) hl
  by_cases h : 3 ≤ O.card
  · exact Or.inl h
  right
  have h2 : 2 ≤ O.card := by
    by_contra! hl
    have hsmall : O.card = 0 ∨ O.card = 1 := by omega
    rcases hsmall with hh | hh
    · have he : O = ∅ := card_eq_zero.mp hh
      exact hNo u c.snd (c.toSubgraph_adj_snd hc.not_nil) (by simp [he])
    · obtain ⟨x,hx⟩ := card_eq_one.mp hh
      have hxo : x ∈ O := by simp [hx]
      have hs : 0 < (R.filter (fun v => r v = x)).card := by
        obtain ⟨k,hk⟩ := (hOdd x).mp hxo
        omega
      obtain ⟨a,ha⟩ := card_pos.mp hs
      obtain ⟨haR,haRoot⟩ := mem_filter.mp ha
      have ham : a ∈ c.support := List.mem_toFinset.mp haR
      let d := c.rotate a ham
      have hAdj : c.toSubgraph.Adj a d.snd := by
        rw [← c.toSubgraph_rotate ham]
        exact d.toSubgraph_adj_snd (hc.rotate ham).not_nil
      exact hNo a d.snd hAdj (by
        intro y hy
        have hyx : y = x := by simpa [hx] using hy
        subst y
        exact ⟨a,haR,haRoot,Or.inl rfl⟩)
  have he : O.card = 2 := by omega
  refine ⟨he,?_⟩
  intro a b hab ⟨ha,hb,hn⟩
  have hsub : ({r a,r b} : Finset V) ⊆ O := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  have hEq : ({r a,r b} : Finset V) = O := by
    apply eq_of_subset_of_card_le hsub
    rw [he]
    simp [hn]
  have haR : a ∈ R := List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph hab)
  have hbR : b ∈ R := List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph hab.symm)
  apply hNo a b hab
  intro x hx
  rw [← hEq] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨a,haR,rfl,Or.inl rfl⟩
  · exact ⟨b,hbR,rfl,Or.inr rfl⟩



/-- Cases with at least three components meeting the cycle an odd number of times
after deleting every edge whose endpoints both lie on the cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      3 ≤ (oddAttachmentRoots G c.support.toFinset).card → HasChord c

/-- Cases with precisely two odd attachment components, separated from one another
along every edge of the cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      let R := c.support.toFinset
      let r := componentRoot (attachmentGraph G R)
      let O := oddAttachmentRoots G R
      O.card = 2 →
      (∀ a b, c.toSubgraph.Adj a b → ¬ (r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b)) → HasChord c

theorem main : H1 → H2 → type_of% @OMA.S_opg_chords_of_longest_cycles.main := by
  intro h1 h2 V _ G hk u c hc
  classical
  rcases odd_attachment_obstruction G c hc.1 hc.2 with h | ⟨h, hsep⟩
  · exact h1 V G hk u c hc h
  · exact h2 V G hk u c hc h hsep

end OMA.R_opg_chords_of_longest_cycles_R5
