import OMAStatements.S_mo_49356
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_mo_49356
variable {V : List Nat} {G : Graph} {k h a u v b : Nat}

private theorem rowBound {α β : Type} (xs : List α) (g : α → List β) (m : Nat)
    (h : ∀ x, (g x).length ≤ m) :
    (xs.flatMap g).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

private theorem degBound (V : List Nat) (G : Graph) (k : Nat) :
    (V.filter fun h => decide (k ≤ (G h).length)).length * k ≤ (edges V G).length := by
  induction V with
  | nil => simp [edges]
  | cons x xs ih =>
    unfold edges at *
    rw [List.flatMap_cons, List.length_append,List.length_map,List.filter_cons]
    split
    · rename_i h
      have := of_decide_eq_true h
      rw [List.length_cons,Nat.succ_mul]
      omega
    · omega

private theorem edge : (u,v) ∈ edges V G ↔ u ∈ V ∧ v ∈ G u := by
  simp [edges]

private theorem tall :
    (h,u,v) ∈ high V G k ↔ h ∈ V ∧ k ≤ (G h).length ∧ u ∈ V ∧ v ∈ G u := by
  simp [high,edge,and_assoc]

private theorem path :
    (a,u,v,b) ∈ low V G k ↔
    u ∈ V ∧ v ∈ G u ∧ (G u).length < k ∧ (G v).length < k ∧ a ∈ G u ∧ b ∈ G v := by
  simp only [low,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩,he,hg⟩
    split at hg
    · rename_i hh
      obtain ⟨a',ha,hb⟩ := List.mem_flatMap.mp hg
      obtain ⟨b',hb',heq⟩ := List.mem_map.mp hb
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨(edge.mp he).1,(edge.mp he).2,hh.1,hh.2,ha,hb'⟩
    · contradiction
  · rintro ⟨hu,hv,h1,h2,ha,hb⟩
    refine ⟨(u,v),edge.mpr ⟨hu,hv⟩,?_⟩
    rw [if_pos (show (G u).length < k ∧ (G v).length < k from ⟨h1,h2⟩)]
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

private theorem middle : h ∈ short G k a b ↔ h ∈ G a ∧ h ∈ G b ∧ (G h).length < k := by
  simp [short,via,and_comm,and_left_comm]

private theorem wedge (s : simple V G) :
    (a,h,b) ∈ wedges V G k ↔ h ∈ short G k a b := by
  have adj := s.2.2.2
  rw [middle,wedges,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩,he,hg⟩
    split at hg
    · rename_i hh
      obtain ⟨b',hb',heq⟩ := List.mem_map.mp hg
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl,rfl,rfl⟩
      exact ⟨(adj _ _ (edge.mp he).2).2,(adj _ _ hb').2,hh⟩
    · contradiction
  · rintro ⟨ha,hb,hl⟩
    have ha' := (adj _ _ ha).2
    refine ⟨(h,a),edge.mpr ⟨(adj _ _ ha').1,ha'⟩,?_⟩
    rw [if_pos hl]
    exact List.mem_map.mpr ⟨b,(adj _ _ hb).2,rfl⟩

private theorem three {xs : List Nat} {x i j : Nat} (nd : xs.Nodup)
    (hx : x ∈ xs) (hi : x ≠ i) (hj : x ≠ j) :
    ∃ z ∈ xs.take 3, z ≠ i ∧ z ≠ j := by
  match xs with
  | [] => contradiction
  | [_] | [_,_] => exact ⟨x,by simpa using hx,hi,hj⟩
  | a::b::c::xs =>
    simp at nd
    simp
    grind

private theorem spin (p : pent G h a u v b) : pent G a u v b h := by
  refine ⟨?_,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,p.2.1⟩
  have := p.1
  simp at this ⊢
  grind

private theorem through (s : simple V G) (p : pent G h a u v b)
    (hh : k ≤ (G h).length) : detects V G k := by
  have adj := s.2.2.2
  obtain ⟨nd,ha,hu,hv,hb,hhb⟩ := p
  left
  refine ⟨h,u,v,tall.mpr ⟨(adj _ _ ha).1,hh,(adj _ _ hv).1,hv⟩,?_⟩
  have am : a ∈ via G u h := by simp [via,(adj _ _ hu).2,ha]
  have bm : b ∈ via G v h := by simp [via,hb,(adj _ _ hhb).2]
  have an : (via G u h).Nodup := (s.2.1 u).filter _
  have bn : (via G v h).Nodup := (s.2.1 v).filter _
  simp at nd
  obtain ⟨c,hc,hcv,hcb⟩ := three (i := v) (j := b) an am (by grind) (by grind)
  obtain ⟨d,hd,hdu,hdc⟩ := three (i := u) (j := c) bn bm (by grind) (by grind)
  refine ⟨c,hc,d,hd,?_⟩
  have cm := List.mem_of_mem_take hc
  have dm := List.mem_of_mem_take hd
  simp [via] at cm dm
  have nc := s.2.2.1 c
  have nd' := s.2.2.1 d
  simp
  grind

private theorem found (s : simple V G) (p : pent G h a u v b) : detects V G k := by
  by_cases h0 : k ≤ (G h).length
  · exact through s p h0
  by_cases h1 : k ≤ (G u).length
  · exact through s (spin (spin p)) h1
  by_cases h2 : k ≤ (G v).length
  · exact through s (spin (spin (spin p))) h2
  have adj := s.2.2.2
  obtain ⟨nd,ha,hu,hv,hb,hhb⟩ := p
  right
  refine ⟨a,u,v,b,path.mpr ⟨(adj _ _ hv).1,hv,by omega,by omega,(adj _ _ hu).2,hb⟩,?_⟩
  have hm : h ∈ short G k a b := middle.mpr ⟨(adj _ _ ha).2,hhb,by omega⟩
  have hn : (short G k a b).Nodup := ((s.2.1 a).filter _).filter _
  simp at nd
  obtain ⟨c,hc,hcu,hcv⟩ := three (i := u) (j := v) hn hm (by grind) (by grind)
  refine ⟨c,hc,?_⟩
  have cm := middle.mp (List.mem_of_mem_take hc)
  have nc := s.2.2.1 c
  simp
  grind

private theorem sound (s : simple V G) (p : detects V G k) :
    ∃ h a u v b, pent G h a u v b := by
  have adj := s.2.2.2
  rcases p with ⟨h,u,v,ht,a,ha,b,hb,nd⟩ | ⟨a,u,v,b,ht,h,hh,nd⟩
  · have am := List.mem_of_mem_take ha
    have bm := List.mem_of_mem_take hb
    simp [via] at am bm
    exact ⟨h,a,u,v,b,nd,am.2,(adj _ _ am.1).2,(tall.mp ht).2.2.2,bm.1,(adj _ _ bm.2).2⟩
  · obtain ⟨_,hv,_,_,ha,hb⟩ := path.mp ht
    obtain ⟨hm,hn,_⟩ := middle.mp (List.mem_of_mem_take hh)
    exact ⟨h,a,u,v,b,nd,(adj _ _ hm).2,(adj _ _ ha).2,hv,hb,hn⟩

private theorem upper : upperBound := by
  intro V G k s _
  dsimp only
  refine ⟨?_,?_,?_,fun _ _ _ => wedge s, sound s,?_⟩
  · unfold high
    have bound := degBound V G k
    apply Nat.le_trans (Nat.mul_le_mul_right k (rowBound _ _ (edges V G).length ?_))
    · rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ bound
    · intro h
      simp
  · unfold wedges
    apply rowBound
    intro e
    split
    · rw [List.length_map]
      omega
    · simp
  · unfold low
    apply rowBound
    intro e
    split
    · rename_i h
      apply Nat.le_trans (rowBound _ _ (G e.2).length ?_)
      · exact Nat.mul_le_mul (Nat.le_of_lt h.1) (Nat.le_of_lt h.2)
      · intro a
        simp
    · simp
  · rintro ⟨h,a,u,v,b,hp⟩
    exact found s hp

private theorem listed (s : simple V G) (x y : Vertex) :
    (x,y) ∈ arcList V G ↔ arc G x y := by
  rcases x with ⟨i,a,b⟩
  rcases y with ⟨j,d,c⟩
  simp only [arcList,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,a',_,b',_,c',⟨_,h⟩,e⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨e,eq,hb,hc,ha⟩
    change b = d at eq
    subst d
    have mem : i ∈ ([0,1,2,3,4] : List (Fin 5)) := by
      rcases i with ⟨i,hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases this with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (.inl rfl)
      · exact Or.inr (.inr (.inl rfl))
      · exact Or.inr (.inr (.inr (.inl rfl)))
      · exact Or.inr (.inr (.inr (.inr rfl)))
    have hv := s.2.2.2
    exact ⟨i,mem,a,(hv _ _ hb).1,b,(hv _ _ hc).1,c,⟨(hv _ _ (hv _ _ hc).2).1,hb,hc,ha⟩,
      Prod.ext rfl (Prod.ext (Fin.ext e.symm) rfl)⟩

private theorem size (V : List Nat) (G : Graph) : (arcList V G).length ≤ 5*V.length^3 := by
  unfold arcList
  apply Nat.le_trans (rowBound _ _ (V.length*(V.length*V.length)) ?_)
  · simp [Nat.pow_succ,Nat.mul_assoc]
  intro i
  apply rowBound
  intro a
  apply rowBound
  intro b
  rw [List.length_map]
  exact List.length_filter_le _ _

private def forward (G : Graph) (x y z u v : Vertex) :=
  arc G x y ∧ arc G y z ∧ arc G z u ∧ arc G u v ∧ arc G v x

private theorem directions (a b c d e : Fin 5)
    (h : b.val = (a.val+1)%5)
    (g : c.val = (b.val+1)%5 ∨ b.val = (c.val+1)%5)
    (k : d.val = (c.val+1)%5 ∨ c.val = (d.val+1)%5)
    (j : e.val = (d.val+1)%5 ∨ d.val = (e.val+1)%5)
    (l : a.val = (e.val+1)%5 ∨ e.val = (a.val+1)%5) :
    b.val ≠ (c.val+1)%5 ∧ c.val ≠ (d.val+1)%5 ∧
    d.val ≠ (e.val+1)%5 ∧ e.val ≠ (a.val+1)%5 := by omega

private theorem clockwise {x y z u v : Vertex} (h : arc G x y)
    (g : link G y z) (k : link G z u) (j : link G u v) (l : link G v x) :
    forward G x y z u v := by
  obtain ⟨ng,nk,nj,nl⟩ := directions x.1 y.1 z.1 u.1 v.1 h.1
    (g.imp And.left And.left) (k.imp And.left And.left) (j.imp And.left And.left)
    (l.imp And.left And.left)
  exact ⟨h,g.resolve_right (fun p => ng p.1),k.resolve_right (fun p => nk p.1),
    j.resolve_right (fun p => nj p.1),l.resolve_right (fun p => nl p.1)⟩

private theorem clique (s : simple V G) {x y z u v : Vertex}
    (h : forward G x y z u v) : completeFive G := by
  rcases x with ⟨i,a,a'⟩
  rcases y with ⟨j,b,b'⟩
  rcases z with ⟨k,c,c'⟩
  rcases u with ⟨l,d,d'⟩
  rcases v with ⟨m,e,e'⟩
  simp only [forward,arc,triple] at h
  rcases h with ⟨⟨_,rfl,ab,_,ac⟩,⟨_,rfl,bc,_,bd⟩,⟨_,rfl,cd,_,ce⟩,
    ⟨_,rfl,de,_,da⟩,⟨_,rfl,ea,_,eb⟩⟩
  have rev := s.2.2.2
  have neq (p q : Nat) (hp : q ∈ G p) : p ≠ q := by
    rintro rfl
    exact s.2.2.1 _ hp
  refine ⟨_,_,_,_,_,?_,ab,ac,(rev _ _ da).2,(rev _ _ ea).2,bc,bd,(rev _ _ eb).2,cd,ce,de⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

private theorem reduction (s : simple V G) : completeFive G ↔ cycleFive G := by
  constructor
  · rintro ⟨a,b,c,d,e,_,ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
    have rev := s.2.2.2
    refine ⟨(0,a,b),(1,b,c),(2,c,d),(3,d,e),(4,e,a),?_,
      .inl ⟨rfl,rfl,ab,bc,ac⟩,.inl ⟨rfl,rfl,bc,cd,bd⟩,.inl ⟨rfl,rfl,cd,de,ce⟩,
      .inl ⟨rfl,rfl,de,(rev _ _ ae).2,(rev _ _ ad).2⟩,
      .inl ⟨(show (0:Nat) = (4+1)%5 by decide),rfl,(rev _ _ ae).2,ab,(rev _ _ be).2⟩⟩
    simp
  · rintro ⟨x,y,z,u,v,_,h,g,k,j,l⟩
    rcases h with h|h
    · exact clique s (clockwise h g k j l)
    · exact clique s (clockwise h (Or.symm l) (Or.symm j) (Or.symm k) (Or.symm g))

variable {n : Nat} {C : Nat → Gate n} {x y : Word5 n}
private theorem memTurn (x : Word5 n) (i : Fin 5) : tile x i ∈ turn x := by
  apply List.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  revert i
  decide

private theorem turnNodup (x : Word5 n) : (turn x).Nodup := by
  apply List.Nodup.map
  · intro a b h
    exact congrArg Prod.fst h
  · decide

private theorem equalAway (x y : Word5 n) (d : List (WireEdge n))
    (small : d.length ≤ 2) (cover : turn x ⊆ d ++ turn y) : x = y := by
  have matchAt (i : Fin 5) (m : tile x i ∈ turn y) :
      x i = y i ∧ x (i+1) = y (i+1) ∧ x (i+2) = y (i+2) := by
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    simp only [tile,Prod.mk.injEq] at e
    rcases e with ⟨rfl,a,b,c⟩
    exact ⟨a.symm,b.symm,c.symm⟩
  funext i
  by_contra bad
  have step (j : Fin 5) (h : j = i ∨ j+1 = i ∨ j+2 = i) : tile x j ∈ d := by
    rcases List.mem_append.mp (cover (memTurn x j)) with q|q
    · exact q
    obtain ⟨a,b,c⟩ := matchAt j q
    exfalso
    rcases h with rfl|rfl|rfl
    · exact bad a
    · exact bad b
    · exact bad c
  have cyc : ∀ j : Fin 5, j+4+1 = j ∧ j+3+2 = j ∧
      j ≠ j+4 ∧ j ≠ j+3 ∧ j+4 ≠ j+3 := by decide
  obtain ⟨p,q,u,v,w⟩ := cyc i
  have nd : [tile x i,tile x (i+4),tile x (i+3)].Nodup := by
    simp [tile,u,v,w]
  have sub : [tile x i,tile x (i+4),tile x (i+3)] ⊆ d := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact step _ (.inl rfl)
    · exact step _ (.inr (.inl p))
    · exact step _ (.inr (.inr q))
  have : 3 ≤ d.length := nd.length_le_of_subset sub
  omega

private def usable (C : Nat → Gate n) (g : Nat) (d : List (WireEdge n)) :=
  ∀ s, Trace5 C g s → ∃ z : Word5 n, turn z ⊆ s ++ d

private def charged (C : Nat → Gate n) (x : Word5 n) (g : Nat) :=
  ∃ a b l r d, C g = .both a b ∧ Trace5 C a l ∧ Trace5 C b r ∧
    l.length ≤ 2 ∧ r.length ≤ 2 ∧ d.length ≤ 2 ∧
    (l ++ r ++ d).Perm (turn x) ∧ usable C g d

private theorem findGate {g : Nat} {s : List (WireEdge n)} (t : Trace5 C g s)
    (wide : 3 ≤ s.length) (d : List (WireEdge n)) (all : (s ++ d).Perm (turn x))
    (ok : usable C g d) : ∃ i, charged C x i := by
  induction t generalizing d with
  | leaf => simp at wide
  | unit => simp at wide
  | left eq _ ih =>
    exact ih wide d all (fun _ q => ok _ (.left eq q))
  | right eq _ ih =>
    exact ih wide d all (fun _ q => ok _ (.right eq q))
  | @join g a b l r eq tl tr il ir =>
    by_cases wl : 3 ≤ l.length
    · apply il wl (r ++ d)
      · rwa [← List.append_assoc]
      intro t ht
      rw [← List.append_assoc]
      exact ok _ (.join eq ht tr)
    by_cases wr : 3 ≤ r.length
    · apply ir wr (l ++ d)
      · rw [← List.append_assoc]
        exact ((List.perm_append_comm).append_right d).trans all
      intro t ht
      obtain ⟨z,hz⟩ := ok _ (.join eq tl ht)
      rw [← List.append_assoc]
      exact ⟨z,fun _ m => ((List.perm_append_comm).append_right d).subset (hz m)⟩
    have ne := all.length_eq
    rw [List.length_append] at ne
    have five : (turn x).length = 5 := rfl
    exact ⟨g,a,b,l,r,d,eq,tl,tr,by omega,by omega,by omega,all,ok⟩

private theorem sameGate {g : Nat} (hx : charged C x g) (hy : charged C y g) :
    x = y := by
  obtain ⟨a,b,l,r,d,eq,tl,tr,_,_,sd,px,ok⟩ := hx
  obtain ⟨a',b',l',r',d',eq',tl',tr',sl',sr',_,py,_⟩ := hy
  rw [eq] at eq'
  obtain ⟨rfl,rfl⟩ := Gate.both.inj eq'
  obtain ⟨z,hz⟩ := ok _ (.join eq tl' tr)
  have ex : z = x := by
    apply equalAway z x l' sl'
    intro e he
    have m := hz he
    simp only [List.mem_append] at m ⊢
    rcases m with (m|m)|m
    · exact .inl m
    · exact .inr (px.subset (by simp [m]))
    · exact .inr (px.subset (by simp [m]))
  subst z
  obtain ⟨z,hz'⟩ := ok _ (.join eq tl tr')
  have ex : z = x := by
    apply equalAway z x r' sr'
    intro e he
    have m := hz' he
    simp only [List.mem_append] at m ⊢
    rcases m with (m|m)|m
    · exact .inr (px.subset (by simp [m]))
    · exact .inl m
    · exact .inr (px.subset (by simp [m]))
  subst z
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (px.symm.nodup (turnNodup x))).1).2.2
  apply equalAway x y d sd
  intro e he
  have h := hz he
  have j := hz' he
  simp only [List.mem_append] at h j ⊢
  rcases h with (h|h)|h
  · exact .inr (py.subset (by simp [h]))
  · rcases j with (j|j)|j
    · exact False.elim (nd e j e h rfl)
    · exact .inr (py.subset (by simp [j]))
    · exact .inl j
  · exact .inl h

private theorem lower : circuitBound := by
  intro n k out C gates sound full
  have claim (x : Word5 n) : ∃ g : Fin k, charged C x g.val := by
    obtain ⟨s,t,p⟩ := full x
    have w : 3 ≤ s.length := by rw [p.length_eq]; exact (by decide : 3 ≤ 5)
    obtain ⟨g,hg⟩ := findGate t w [] (by simpa using p)
      (by intro s t; simpa using sound s t)
    have bound : g < k := by
      obtain ⟨a,b,_,_,_,e,_⟩ := hg
      exact gates g a b e
    exact ⟨⟨g,bound⟩,hg⟩
  choose f hf using claim
  have inj : Function.Injective f := by
    intro x y he
    apply sameGate (hf x)
    rw [he]
    exact hf y
  simpa [Word5,Fintype.card_pi_const] using Fintype.card_le_of_injective f inj

private theorem nextVal {i j : Fin 5} (e : j = i + 1) :
    j.val = (i.val + 1) % 5 := by rw [e]; rfl

private theorem turnForward {E : WireEdge n → Prop} {a b c d e : Node5 n}
    (p : step5 E a b) (q : edge5 E b c) (r : edge5 E c d)
    (s : edge5 E d e) (t : edge5 E e a) :
    ∃ x : Word5 n, ∀ z ∈ turn x, E z := by
  obtain ⟨nq,nr,ns,nt⟩ := directions a.1 b.1 c.1 d.1 e.1 (nextVal p.1)
    (q.imp (fun h => nextVal h.1) (fun h => nextVal h.1))
    (r.imp (fun h => nextVal h.1) (fun h => nextVal h.1))
    (s.imp (fun h => nextVal h.1) (fun h => nextVal h.1))
    (t.imp (fun h => nextVal h.1) (fun h => nextVal h.1))
  have qq := q.resolve_right (fun h => nq (nextVal h.1))
  have rr := r.resolve_right (fun h => nr (nextVal h.1))
  have ss := s.resolve_right (fun h => ns (nextVal h.1))
  have tt := t.resolve_right (fun h => nt (nextVal h.1))
  rcases a with ⟨i,u,u'⟩
  rcases b with ⟨j,v,v'⟩
  rcases c with ⟨k,w,w'⟩
  rcases d with ⟨l,y,y'⟩
  rcases e with ⟨m,z,z'⟩
  clear q r s t nq nr ns nt
  simp only [step5] at p qq rr ss tt
  rcases p with ⟨rfl,rfl,P⟩
  rcases qq with ⟨rfl,rfl,Q⟩
  rcases rr with ⟨rfl,rfl,R⟩
  rcases ss with ⟨rfl,rfl,S⟩
  rcases tt with ⟨_,rfl,T⟩
  let x : Word5 n := fun h =>
    if h = i then z' else if h = i+1 then u' else if h = i+1+1 then v'
    else if h = i+1+1+1 then w' else y'
  have distinct : ∀ h : Fin 5, h+1 ≠ h ∧ h+1+1 ≠ h ∧ h+1+1+1 ≠ h ∧
      h+1+1+1+1 ≠ h ∧ h+1+1+1+1+1 = h ∧ h+2 = h+1+1 := by decide
  have H (h : Fin 5) : h = i ∨ h = i+1 ∨ h = i+1+1 ∨ h = i+1+1+1 ∨ h = i+1+1+1+1 :=
    (by decide : ∀ a b : Fin 5, a = b ∨ a = b+1 ∨ a = b+1+1 ∨
      a = b+1+1+1 ∨ a = b+1+1+1+1) h i
  have X : x i = z' ∧ x (i+1) = u' ∧ x (i+1+1) = v' ∧
      x (i+1+1+1) = w' ∧ x (i+1+1+1+1) = y' := by
    simp only [x]
    have := distinct i
    have := distinct (i+1)
    have := distinct (i+1+1)
    have := distinct (i+1+1+1)
    grind
  obtain ⟨x₀,x₁,x₂,x₃,x₄⟩ := X
  refine ⟨x,?_⟩
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  unfold tile
  rw [(distinct j).2.2.2.2.2]
  rcases H j with rfl|rfl|rfl|rfl|rfl
  · rwa [x₀,x₁,x₂]
  · rwa [x₁,x₂,x₃]
  · rwa [x₂,x₃,x₄]
  · rwa [x₃,x₄,(distinct i).2.2.2.2.1,x₀]
  · rwa [x₄,(distinct i).2.2.2.2.1,x₀,x₁]

private theorem host : hostExact := by
  intro n E
  constructor
  · rintro ⟨a,b,c,d,e,_,p,q,r,s,t⟩
    rcases p with p|p
    · exact turnForward p q r s t
    · exact turnForward p (Or.symm t) (Or.symm s) (Or.symm r) (Or.symm q)
  · rintro ⟨x,h⟩
    let node : Fin 5 → Node5 n := fun i => (i,x i,x (i+1))
    have step (i : Fin 5) : edge5 E (node i) (node (i+1)) := by
      have hh := h _ (memTurn x i)
      unfold tile at hh
      rw [(by decide : ∀ j : Fin 5, j+2 = j+1+1) i] at hh
      exact .inl ⟨rfl,rfl,hh⟩
    exact ⟨node 0,node 1,node 2,node 3,node 4,by simp [node],
      step 0,step 1,step 2,step 3,step 4⟩

end OMA.S_mo_49356
open OMA.S_mo_49356

theorem OMA.solution : type_of% @OMA.S_mo_49356.main := by
  exact ⟨⟨upper,fun V G s => ⟨size V G,listed s,reduction s⟩⟩,host,lower⟩
