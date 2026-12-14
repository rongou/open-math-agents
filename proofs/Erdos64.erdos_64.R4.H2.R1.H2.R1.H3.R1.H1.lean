import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1

/-!
A directed three-edge path determines its heptagon. Counting such paths at a
vertex forces a one-step rotation of each heptagon. Rotating any pair sharing
two edges produces an eight- or sixteen-cycle. After excluding that case,
rotating a pair sharing one edge gives a thirty-two-cycle.

The remaining heptagons partition the vertices. Their spokes define a simple
quotient. A quotient triangle and its rotated copies give a fan with a
forbidden cycle length. In the triangle-free quotient, a path with turn
distances one, one, two, three can always be extended. Long returns lift to
a power-of-two cycle and two distinct short returns give a quotient triangle.
-/

-- Uses cycle_of_ring and square_of_four from reductions/Erdos64.erdos_64.R4.lean (Apache-2.0).
open SimpleGraph

private lemma threePath_unique {V : Type} {G : SimpleGraph V} {a b c d x y : V}
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (sq : ¬ cycleGraph 4 ⊑ G) (hex : ¬ cycleGraph 6 ⊑ G)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ax : G.Adj a x) (xy : G.Adj x y) (yd : G.Adj y d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (ay : a ≠ y) (xd : x ≠ d) :
    b = x ∧ c = y := by
  by_cases h : b = x
  · subst x
    exact ⟨rfl,by
      by_contra hcy
      exact sq (OMA.R_Erdos64_erdos_64_R4.square_of_four bc cd yd.symm xy.symm bd hcy)⟩
  have hcy : c ≠ y := by
    rintro rfl
    exact sq (OMA.R_Erdos64_erdos_64_R4.square_of_four ab bc xy.symm ax.symm ac h)
  have hby : b ≠ y := by
    rintro rfl
    exact tri b c d bc cd yd.symm
  have hcx : c ≠ x := by
    rintro rfl
    exact tri a b c ab bc ax.symm
  exfalso
  apply hex
  apply OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [a,b,c,d,y,x] (by norm_num)
  · simp [ab.ne,ac,ad,ay,ax.ne,bc.ne,bd,hby,h,cd.ne,hcy,hcx,yd.ne.symm,xd.symm,xy.ne.symm]
  · simp [ab,bc,cd,yd.symm,xy.symm]
  · simpa using ax.symm

private lemma fourEdges_unique {V : Type} {G : SimpleGraph V}
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (sq : ¬ cycleGraph 4 ⊑ G) (hex : ¬ cycleGraph 6 ⊑ G)
    (c d : (cycleGraph 7).Copy G) (h₀ : c 0 = d 0) (h₁ : c 1 = d 1)
    (h₂ : c 2 = d 2) (h₃ : c 3 = d 3) (h₄ : c 4 = d 4) : c = d := by
  have map (e : (cycleGraph 7).Copy G) (i j : Fin 7) (h : (cycleGraph 7).Adj i j) :
      G.Adj (e i) (e j) := e.toHom.map_rel' h
  obtain ⟨h₅,h₆⟩ := threePath_unique tri sq hex (map c 4 5 (by decide))
    (map c 5 6 (by decide)) (map c 6 0 (by decide))
    (h₄.symm ▸ map d 4 5 (by decide)) (map d 5 6 (by decide)) (h₀.symm ▸ map d 6 0 (by decide))
    (c.injective.ne (by decide)) (c.injective.ne (by decide)) (c.injective.ne (by decide))
    (h₄.symm ▸ d.injective.ne (by decide)) (h₀.symm ▸ d.injective.ne (by decide))
  ext i
  fin_cases i <;> assumption


private lemma threeEdges_unique {V : Type} {G : SimpleGraph V}
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (sq : ¬ cycleGraph 4 ⊑ G) (hex : ¬ cycleGraph 6 ⊑ G)
    (shared : ∀ c d : (cycleGraph 7).Copy G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 →
      c 3 = d 3 → c 4 = d 4 ∨ c 6 = d 6)
    (c d : (cycleGraph 7).Copy G) (h₀ : c 0 = d 0) (h₁ : c 1 = d 1)
    (h₂ : c 2 = d 2) (h₃ : c 3 = d 3) : c = d := by
  rcases shared c d h₀ h₁ h₂ h₃ with h₄ | h₆
  · exact fourEdges_unique tri sq hex c d h₀ h₁ h₂ h₃ h₄
  · have map (e : (cycleGraph 7).Copy G) (i j : Fin 7) (h : (cycleGraph 7).Adj i j) :
        G.Adj (e i) (e j) := e.toHom.map_rel' h
    obtain ⟨h₄,h₅⟩ := threePath_unique tri sq hex (map c 3 4 (by decide))
      (map c 4 5 (by decide)) (map c 5 6 (by decide))
      (h₃.symm ▸ map d 3 4 (by decide)) (map d 4 5 (by decide)) (h₆.symm ▸ map d 5 6 (by decide))
      (c.injective.ne (by decide)) (c.injective.ne (by decide)) (c.injective.ne (by decide))
      (h₃.symm ▸ d.injective.ne (by decide)) (h₆.symm ▸ d.injective.ne (by decide))
    exact fourEdges_unique tri sq hex c d h₀ h₁ h₂ h₃ h₄

private abbrev Seven {V : Type} (G : SimpleGraph V) := (cycleGraph 7).Copy G

private lemma fourteen_copies {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (v : V) (C : (Fin 7 × Bool) → Seven G)
    (root : ∀ i, C i 0=v)
    (unique : ∀ c d : Seven G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → c 3 = d 3 → c=d) :
    ¬ Function.Injective C := by
  classical
  let next (a b : V) := (G.neighborFinset b).erase a
  have two (a b : V) (h : G.Adj b a) : (next a b).card = 2 := by
    simp only [next,Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),
      SimpleGraph.card_neighborFinset_eq_degree,deg]
  let ty := (a : ↥(G.neighborFinset v)) × (b : ↥(next v a.val)) × ↥(next a.val b.val)
  let f (i : Fin 7 × Bool) : ty :=
    ⟨⟨C i 1,(G.mem_neighborFinset _ _).mpr (root i ▸ (C i).toHom.map_rel' (by decide : (cycleGraph 7).Adj 0 1))⟩,
      ⟨C i 2,Finset.mem_erase.mpr ⟨root i ▸ (C i).injective.ne (by decide),
        (G.mem_neighborFinset _ _).mpr ((C i).toHom.map_rel' (by decide : (cycleGraph 7).Adj 1 2))⟩⟩,
      ⟨C i 3,Finset.mem_erase.mpr ⟨(C i).injective.ne (by decide),
        (G.mem_neighborFinset _ _).mpr ((C i).toHom.map_rel' (by decide : (cycleGraph 7).Adj 2 3))⟩⟩⟩
  intro hc
  have hf : Function.Injective f := by
    intro i j eq
    apply hc
    apply unique _ _ ((root i).trans (root j).symm)
    · exact congrArg (fun x : ty ↦ x.1.val) eq
    · exact congrArg (fun x : ty ↦ x.2.1.val) eq
    · exact congrArg (fun x : ty ↦ x.2.2.val) eq
  have ct : Fintype.card ty = 12 := by
    dsimp only [ty]
    rw [Fintype.card_sigma]
    have inner (a : ↥(G.neighborFinset v)) :
        Fintype.card ((b : ↥(next v a.val)) × ↥(next a.val b.val)) = 4 := by
      rw [Fintype.card_sigma]
      have q (b : ↥(next v a.val)) : Fintype.card ↥(next a.val b.val) = 2 := by
        rw [Fintype.card_coe]
        exact two _ _ ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp b.property).2).symm
      simp only [q,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
      rw [two _ _ ((G.mem_neighborFinset _ _).mp a.property).symm]
    simp [inner,SimpleGraph.card_neighborFinset_eq_degree,deg]
  have ineq := Fintype.card_le_of_injective f hf
  simp [ct] at ineq

private def labeledSeven {V : Type} {G : SimpleGraph V} (c : Seven G) (g : G ≃g G)
    (i : Fin 7) (b : Bool) : Seven G where
  toHom := ⟨fun j ↦ g (c (if b then i-j else i+j)),fun {j k} hj ↦ g.map_rel_iff.mpr
    (c.toHom.map_rel' ((show ∀ (i j k : Fin 7) (b : Bool), (cycleGraph 7).Adj j k →
      (cycleGraph 7).Adj (if b then i-j else i+j) (if b then i-k else i+k) by decide) i j k b hj))⟩
  injective' := by
    intro j k h
    have e := c.injective (g.injective h)
    cases b <;> simpa using e

private def RotatesSeven {V : Type} {G : SimpleGraph V} (c : Seven G) : Prop :=
  ∃ g : G ≃g G, ∀ i, g (c i) = c (i+1)

private lemma rot_of_shift {V : Type} {G : SimpleGraph V} (c : Seven G) (f : G ≃g G)
    (d : Fin 7) (hd : d ≠ 0) (h : ∀ i, f (c i) = c (i+d)) : RotatesSeven c := by
  obtain ⟨n,hn⟩ := (show ∀ d : Fin 7, d ≠ 0 → ∃ n : Fin 7, n*d = 1 by decide) d hd
  have walks (t : ℕ) (i : Fin 7) : (f^t) (c i) = c (i + Fin.ofNat 7 t*d) := by
    induction t generalizing i with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      change (f^t) (f (c i)) = _
      rw [h,ih]
      congr 1
      open Fin.NatCast in
        simp [Nat.cast_add,add_mul]
      abel
  refine ⟨f^n.val,fun i ↦ ?_⟩
  simpa [hn] using walks n.val i

private lemma same_forward {V : Type} {G : SimpleGraph V} (c : Seven G) (nr : ¬ RotatesSeven c)
    {i j : Fin 7} {g h : G ≃g G} (eq : labeledSeven c g i false = labeledSeven c h j false) :
    i = j := by
  by_contra ne
  apply nr
  apply rot_of_shift c (h.symm.comp g) (j-i) (sub_ne_zero.mpr (Ne.symm ne))
  intro t
  have he := congrArg (fun z : Seven G ↦ z (t-i)) eq
  change g (c (i+(t-i))) = h (c (j+(t-i))) at he
  change h.symm (g (c t)) = c (t+(j-i))
  rw [show i+(t-i)=t by abel] at he
  rw [he,h.symm_apply_apply,show t+(j-i)=j+(t-i) by abel]

private lemma fixedNeighbor {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) {x a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b)
    (g : G ≃g G) (hx : g x = x) (ga : g a = a) (gb : g b = b) {y : V} (hy : G.Adj x y) : g y = y := by
  classical
  by_contra ne
  have ya : y ≠ a := by rintro rfl; exact ne ga
  have yb : y ≠ b := by rintro rfl; exact ne gb
  have ya' : g y ≠ a := ga ▸ g.injective.ne ya
  have yb' : g y ≠ b := gb ▸ g.injective.ne yb
  have gy : G.Adj x (g y) := hx ▸ g.map_rel_iff.mpr hy
  have sub : ({g y,y,a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [*]
  have bd := Finset.card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree,deg] at bd
  simp [ne,ya,yb,ya',yb',hab] at bd

private lemma eachRotates {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (vt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (unique : ∀ c d : Seven G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → c 3 = d 3 → c=d)
    (c : Seven G) : RotatesSeven c := by
  classical
  by_contra nr
  choose g hg using fun i : Fin 7 ↦ vt (c i) (c 0)
  have rigid : ∃ i : Fin 7, ∀ h : G ≃g G, h (c i) = c i → ∀ j, h (c j) = c j := by
    by_contra! movable
    choose h fixed j move using movable
    let C (ib : Fin 7 × Bool) := labeledSeven c
      (if ib.2 then (g ib.1).comp (h ib.1) else g ib.1) ib.1 false
    apply fourteen_copies deg (c 0) C _ unique
    · rintro ⟨i,b⟩ ⟨k,d⟩ eq
      obtain rfl : i = k := same_forward c nr eq
      cases b <;> cases d
      · rfl
      · exfalso
        have he := congrArg (fun z : Seven G ↦ z (j i-i)) eq
        change g i (c (i+(j i-i))) = g i (h i (c (i+(j i-i)))) at he
        rw [show i+(j i-i)=j i by abel] at he
        exact move i ((g i).injective he.symm)
      · exfalso
        have he := congrArg (fun z : Seven G ↦ z (j i-i)) eq
        change g i (h i (c (i+(j i-i)))) = g i (c (i+(j i-i))) at he
        rw [show i+(j i-i)=j i by abel] at he
        exact move i ((g i).injective he)
      · rfl
    · rintro ⟨i,b⟩
      cases b
      · change g i (c (i+0))=c 0
        simpa using hg i
      · change g i (h i (c (i+0)))=c 0
        simp [fixed,hg]
  obtain ⟨r,hr⟩ := rigid
  have localFix (v y : V) (hvy : G.Adj v y) (h : G ≃g G) (hv : h v = v) : h y = y := by
    obtain ⟨f,hf⟩ := vt v (c r)
    let φ := (f.comp h).comp f.symm
    have hφ : φ (c r) = c r := by change f (h (f.symm (c r)))=c r; rw [← hf,f.symm_apply_apply,hv]
    have e₁ : G.Adj (c r) (c (r+1)) := c.toHom.map_rel' ((show ∀ r : Fin 7, (cycleGraph 7).Adj r (r+1) by decide) r)
    have e₂ : G.Adj (c r) (c (r-1)) := c.toHom.map_rel' ((show ∀ r : Fin 7, (cycleGraph 7).Adj r (r-1) by decide) r)
    have neq : c (r+1) ≠ c (r-1) := c.injective.ne ((show ∀ r : Fin 7, r+1 ≠ r-1 by decide) r)
    have e₃ : G.Adj (c r) (f y) := hf ▸ f.map_rel_iff.mpr hvy
    have he := fixedNeighbor deg e₁ e₂ neq φ hφ (hr _ hφ _) (hr _ hφ _) e₃
    change f (h (f.symm (f y))) = f y at he
    simpa using he
  let C (ib : Fin 7 × Bool) := labeledSeven c (g ib.1) ib.1 ib.2
  apply fourteen_copies deg (c 0) C _ unique
  · have mixed (i k : Fin 7) (eq : C (i,false) = C (k,true)) : False := by
      let f := (g k).symm.comp (g i)
      have action (t : Fin 7) : f (c t) = c (i+k-t) := by
        have he := congrArg (fun z : Seven G ↦ z (t-i)) eq
        change g i (c (i+(t-i))) = g k (c (k-(t-i))) at he
        change (g k).symm (g i (c t)) = _
        rw [show i+(t-i)=t by abel] at he
        rw [he,(g k).symm_apply_apply,show k-(t-i)=i+k-t by abel]
      obtain ⟨t,ht,hn⟩ := (show ∀ i k : Fin 7, ∃ t : Fin 7, i+k-t=t ∧ i+k-(t+1)≠t+1 by decide) i k
      have adj : G.Adj (c t) (c (t+1)) := c.toHom.map_rel' ((show ∀ t : Fin 7, (cycleGraph 7).Adj t (t+1) by decide) t)
      have he := localFix _ _ adj f ((action t).trans (congrArg c ht))
      rw [action] at he
      exact hn (c.injective he)
    rintro ⟨i,b⟩ ⟨k,d⟩ eq
    cases b <;> cases d
    · exact Prod.ext (same_forward c nr eq) rfl
    · exact (mixed i k eq).elim
    · exact (mixed k i eq.symm).elim
    · refine Prod.ext ?_ rfl
      apply same_forward c nr (g := g i) (h := g k)
      ext t
      have he := congrArg (fun z : Seven G ↦ z (-t)) eq
      change g i (c (i- -t)) = g k (c (k- -t)) at he
      change g i (c (i+t)) = g k (c (k+t))
      simpa using he
  · rintro ⟨i,b⟩
    cases b
    · change g i (c (i+0)) = c 0; simpa using hg i
    · change g i (c (i-0)) = c 0; simpa using hg i

private lemma threeNeighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v=3) {x a b d : V} (aa : G.Adj x a) (ab : G.Adj x b) (ad : G.Adj x d)
    (h₁ : a ≠ b) (h₂ : a ≠ d) (h₃ : b ≠ d) (y : V) (ay : G.Adj x y) : y=a ∨ y=b ∨ y=d := by
  classical
  have sub : ({a,b,d} : Finset V) ⊆ G.neighborFinset x := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [*]
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [deg,h₁,h₂,h₃])
  have m := (G.mem_neighborFinset x y).mpr ay
  rw [← eq] at m
  simpa only [Finset.mem_insert,Finset.mem_singleton] using m

private lemma collar_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v=3) (c : Seven G) (w : Fin 7 ↪ V) (apart : ∀ i j, c i ≠ w j)
    (edge : ∀ i, G.Adj (c i) (w i)) (i : Fin 7) (y : V) (hy : G.Adj (c i) y) :
    y=c (i-1) ∨ y=c (i+1) ∨ y=w i :=
  threeNeighbors deg
    (c.toHom.map_rel' ((show ∀ t : Fin 7, (cycleGraph 7).Adj t (t-1) by decide) i))
    (c.toHom.map_rel' ((show ∀ t : Fin 7, (cycleGraph 7).Adj t (t+1) by decide) i))
    (edge i) (c.injective.ne ((show ∀ t : Fin 7, t-1 ≠ t+1 by decide) i))
    (apart _ _) (apart _ _) y hy

private lemma iterate_around {V : Type} {G : SimpleGraph V} (c : Seven G) (g : G ≃g G)
    (step : ∀ i, g (c i) = c (i+1)) (n : ℕ) (i : Fin 7) : (g^n) (c i) = c (i+Fin.ofNat 7 n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (g^n) (g (c i)) = _
    rw [step,ih]
    congr 1
    open Fin.NatCast in
      simp [Nat.cast_add]
    abel

private def portOrbit {V : Type} {G : SimpleGraph V} (g : G ≃g G) (x : V) (i : Fin 7) : V :=
  (g^i.val) x

private lemma orbit_step {V : Type} {G : SimpleGraph V} (g : G ≃g G) (x : V)
    (h : (g^7) x = x) (i : Fin 7) : g (portOrbit g x i) = portOrbit g x (i+1) := by
  have step (n : ℕ) : g ((g^n) x) = (g^(n+1)) x := by rw [pow_succ']; rfl
  rw [portOrbit,step,portOrbit]
  by_cases hi : i=6
  · subst i
    exact h
  · have he : (i+1).val = i.val+1 :=
      (show ∀ i : Fin 7, i ≠ 6 → (i+1).val=i.val+1 by decide) i hi
    rw [he]

private lemma rows_shift {V : Type} {G : SimpleGraph V} (g : G ≃g G)
    (A B : Fin 7 → V) (hA : ∀ i, g (A i) = A (i+1)) (hB : ∀ i, g (B i) = B (i+1))
    {a b : Fin 7} (eq : A a = B b) : ∀ i : Fin 7, A i = B (b+(i-a)) := by
  have shift (n : ℕ) : A (a+Fin.ofNat 7 n) = B (b+Fin.ofNat 7 n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      have he := congrArg g ih
      rw [hA,hB] at he
      open Fin.NatCast in
        simpa [Nat.cast_add,add_assoc] using he
  intro i
  have h := shift (i-a).val
  simpa using h

private lemma copy_from_labels {V I : Type} {G : SimpleGraph V} (f : I → V) (inj : Function.Injective f)
    (R : I → I → Prop) (map : ∀ a b, R a b → G.Adj (f a) (f b))
    (l : List I) (large : 3 ≤ l.length) (uniq : l.Nodup) (path : l.IsChain R)
    (ne : l ≠ []) (close : R (l.getLast ne) (l.head ne)) : cycleGraph l.length ⊑ G := by
  have cut := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (l.map f) (by simpa using large)
    (uniq.map inj) (List.isChain_map_of_isChain f map path)
    (by intro h; simpa using map _ _ close)
  rwa [List.length_map] at cut

private lemma separated_petals {V : Type} {G : SimpleGraph V} (f : (Fin 4 × Fin 7) → V)
    (inj : Function.Injective f)
    (e0 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (0,i+1)))
    (e1 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (1,i)))
    (e2 : ∀ i : Fin 7, G.Adj (f (1,i)) (f (2,i)))
    (e3 : ∀ i : Fin 7, G.Adj (f (2,i)) (f (3,i)))
    (e4 : ∀ i : Fin 7, G.Adj (f (3,i)) (f (1,i+2))) : cycleGraph 16 ⊑ G := by
  let E (x y : (Fin 4 × Fin 7)) := ∃ i : Fin 7, x = (0,i) ∧ y = (0,i+1) ∨
      x = (0,i) ∧ y = (1,i) ∨
      x = (1,i) ∧ y = (2,i) ∨
      x = (2,i) ∧ y = (3,i) ∨
      x = (3,i) ∧ y = (1,i+2)
  let R (x y : (Fin 4 × Fin 7)) := E x y ∨ E y x
  let l : List (Fin 4 × Fin 7) := [(0,0), (0,1), (1,1), (3,6), (2,6), (1,6), (3,4), (2,4), (1,4), (0,4), (0,3), (0,2), (1,2), (3,0), (2,0), (1,0)]
  have ed (x y : (Fin 4 × Fin 7)) (h : E x y) : G.Adj (f x) (f y) := by
    obtain ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    all_goals first | exact e0 i | exact e1 i | exact e2 i | exact e3 i | exact e4 i
  have rel (x y : (Fin 4 × Fin 7)) (h : R x y) : G.Adj (f x) (f y) := h.elim (ed x y) (fun hh ↦ (ed y x hh).symm)
  exact copy_from_labels f inj R rel l (by decide) (by decide) (by dsimp [l,R,E]; decide)
    (by decide) (by dsimp [l,R,E]; decide)

private lemma identified_petals {V : Type} {G : SimpleGraph V} (f : (Fin 3 × Fin 7) → V)
    (inj : Function.Injective f)
    (e0 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (0,i+1)))
    (e1 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (1,i)))
    (e2 : ∀ i : Fin 7, G.Adj (f (1,i)) (f (2,i)))
    (e3 : ∀ i : Fin 7, G.Adj (f (2,i)) (f (2,i+2))) : cycleGraph 8 ⊑ G := by
  let E (x y : (Fin 3 × Fin 7)) := ∃ i : Fin 7, x = (0,i) ∧ y = (0,i+1) ∨
      x = (0,i) ∧ y = (1,i) ∨
      x = (1,i) ∧ y = (2,i) ∨
      x = (2,i) ∧ y = (2,i+2)
  let R (x y : (Fin 3 × Fin 7)) := E x y ∨ E y x
  let l : List (Fin 3 × Fin 7) := [(0,0), (0,1), (1,1), (2,1), (2,3), (2,5), (2,0), (1,0)]
  have ed (x y : (Fin 3 × Fin 7)) (h : E x y) : G.Adj (f x) (f y) := by
    obtain ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    all_goals first | exact e0 i | exact e1 i | exact e2 i | exact e3 i
  have rel (x y : (Fin 3 × Fin 7)) (h : R x y) : G.Adj (f x) (f y) := h.elim (ed x y) (fun hh ↦ (ed y x hh).symm)
  exact copy_from_labels f inj R rel l (by decide) (by decide) (by dsimp [l,R,E]; decide)
    (by decide) (by dsimp [l,R,E]; decide)

private def CollarSeven {V : Type} {G : SimpleGraph V} (c : Seven G) (w : Fin 7 ↪ V) : Prop :=
  (∀ i j, c i ≠ w j) ∧ (∀ i, G.Adj (c i) (w i)) ∧ (∀ i j, ¬ G.Adj (w i) (w j)) ∧
    (∀ x : V, (∀ i, x ≠ c i) → (∀ i, x ≠ w i) →
      ∀ i j : Fin 7, G.Adj x (w i) → G.Adj x (w j) → i = j)

private lemma shiftSpoke {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 3) (c : Seven G) (w : Fin 7 ↪ V) (collar : CollarSeven c w)
    (g : G ≃g G) (step : ∀ i, g (c i) = c (i+1)) (n : ℕ) (j : Fin 7) :
    (g^n) (w j) = w (j+Fin.ofNat 7 n) := by
  obtain ⟨dis,spoke,_,_⟩ := collar
  have rot := iterate_around c g step n
  have adj : G.Adj (c (j+Fin.ofNat 7 n)) ((g^n) (w j)) := rot j ▸ (g^n).map_rel_iff.mpr (spoke j)
  rcases collar_neighbors deg c w dis spoke _ _ adj with h | h | h
  · have he : j+Fin.ofNat 7 n-1 = (j-1)+Fin.ofNat 7 n := by abel
    rw [he,← rot] at h
    exact False.elim (dis _ _ ((g^n).injective h).symm)
  · have he : j+Fin.ofNat 7 n+1 = (j+1)+Fin.ofNat 7 n := by abel
    rw [he,← rot] at h
    exact False.elim (dis _ _ ((g^n).injective h).symm)
  · exact h

private lemma exteriorSpokeRow {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 3) (c : Seven G) (w : Fin 7 ↪ V) (collar : CollarSeven c w)
    (r : Fin 7 → V) (offset : Fin 7) (edge : ∀ i, G.Adj (r i) (w (i+offset)))
    (sep : ∀ i, r i ≠ c (i+offset)) :
    (∀ i j, r i ≠ c j) ∧ (∀ i j, r i ≠ w j) ∧
    (∀ i j, G.Adj (r i) (w j) → i+offset=j) ∧ Function.Injective r := by
  obtain ⟨dis,spoke,indep,attach⟩ := collar
  have rc (i j : Fin 7) : r i ≠ c j := by
    intro eq
    have e := edge i
    rw [eq] at e
    rcases collar_neighbors deg c w dis spoke j _ e with h|h|h
    · exact dis _ _ h.symm
    · exact dis _ _ h.symm
    · exact sep i ((w.injective h).symm ▸ eq)
  have rW (i j : Fin 7) : r i ≠ w j := by
    intro eq
    exact indep j _ (eq ▸ edge i)
  have tag (i j : Fin 7) (e : G.Adj (r i) (w j)) : i+offset=j :=
    attach _ (rc i) (rW i) _ _ (edge i) e
  refine ⟨rc,rW,tag,fun {i j} h ↦ ?_⟩
  exact add_right_cancel (tag i (j+offset) (h.symm ▸ edge j))

private lemma twoEdgePetals {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x=3) (unique : ∀ c d : Seven G, c 0=d 0 → c 1=d 1 → c 2=d 2 →
      c 3=d 3 → c=d)
    (c d : Seven G) (w : Fin 7 ↪ V) (collar : CollarSeven c w)
    (rotation : RotatesSeven c) (d₀ : d 0=w 0) (d₁ : d 1=c 0) (d₂ : d 2=c 1)
    (d₃ : d 3=c 2) (d₄ : d 4=w 2) : cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  obtain ⟨g,step⟩ := rotation
  have rc := iterate_around c g step
  have rw' := shiftSpoke deg c w collar g step
  have fixD : (g^7).toCopy.comp d = d := by
    apply unique
    · change (g^7) (d 0) = d 0; rw [d₀,rw']; rfl
    · change (g^7) (d 1) = d 1; rw [d₁,rc]; rfl
    · change (g^7) (d 2) = d 2; rw [d₂,rc]; rfl
    · change (g^7) (d 3) = d 3; rw [d₃,rc]; rfl
  let X := portOrbit g (d 6)
  let Y := portOrbit g (d 5)
  have Xstep := orbit_step g (d 6) (congrArg (fun a : Seven G ↦ a 6) fixD)
  have Ystep := orbit_step g (d 5) (congrArg (fun a : Seven G ↦ a 5) fixD)
  have map (i j : Fin 7) (e : (cycleGraph 7).Adj i j) : G.Adj (d i) (d j) := d.toHom.map_rel' e
  have Xw (i : Fin 7) : G.Adj (X i) (w (i+0)) := by
    have h := (g^i.val).map_rel_iff.mpr (map 6 0 (by decide))
    rw [d₀,rw'] at h
    simpa [X,portOrbit] using h
  have Yw (i : Fin 7) : G.Adj (Y i) (w (i+2)) := by
    have h := (g^i.val).map_rel_iff.mpr (map 5 4 (by decide))
    rw [d₄,rw'] at h
    simpa [Y,portOrbit,add_comm] using h
  have Xc (i : Fin 7) : X i ≠ c (i+0) := by
    have h : (g^i.val) (d 6) ≠ (g^i.val) (d 1) := (g^i.val).injective.ne (d.injective.ne (by decide))
    rw [d₁,rc] at h
    simpa [X,portOrbit] using h
  have Yc (i : Fin 7) : Y i ≠ c (i+2) := by
    have h : (g^i.val) (d 5) ≠ (g^i.val) (d 3) := (g^i.val).injective.ne (d.injective.ne (by decide))
    rw [d₃,rc] at h
    simpa [Y,portOrbit,add_comm] using h
  have XY (i : Fin 7) : G.Adj (X i) (Y i) := (g^i.val).map_rel_iff.mpr (map 6 5 (by decide))
  obtain ⟨xc,xw,xt,xi⟩ := exteriorSpokeRow deg c w collar X 0 Xw Xc
  obtain ⟨yc,yw,_,yi⟩ := exteriorSpokeRow deg c w collar Y 2 Yw Yc
  have cc (i : Fin 7) : G.Adj (c i) (c (i+1)) := c.toHom.map_rel'
    ((show ∀ i : Fin 7, (cycleGraph 7).Adj i (i+1) by decide) i)
  by_cases dis : ∀ i j, X i ≠ Y j
  · right
    let F (t : Fin 4 × Fin 7) : V := ![c t.2,w t.2,X t.2,Y t.2] t.1
    have inj : Function.Injective F := by
      rintro ⟨u,i⟩ ⟨v,j⟩ he
      fin_cases u <;> fin_cases v
      · exact Prod.ext rfl (c.injective he)
      · exact (collar.1 _ _ he).elim
      · exact (xc _ _ he.symm).elim
      · exact (yc _ _ he.symm).elim
      · exact (collar.1 _ _ he.symm).elim
      · exact Prod.ext rfl (w.injective he)
      · exact (xw _ _ he.symm).elim
      · exact (yw _ _ he.symm).elim
      · exact (xc _ _ he).elim
      · exact (xw _ _ he).elim
      · exact Prod.ext rfl (xi he)
      · exact (dis _ _ he).elim
      · exact (yc _ _ he).elim
      · exact (yw _ _ he).elim
      · exact (dis _ _ he.symm).elim
      · exact Prod.ext rfl (yi he)
    apply separated_petals F inj cc collar.2.1 (fun i ↦ by change G.Adj (w i) (X i); simpa using (Xw i).symm) XY Yw
  · push Not at dis
    obtain ⟨i,j,eq⟩ := dis
    have ij : i=j+2 := by simpa using xt i (j+2) (eq.symm ▸ Yw j)
    have coincide (t : Fin 7) : Y t = X (t+2) := by
      have h := rows_shift g Y X Ystep Xstep eq.symm t
      rwa [ij,show j+2+(t-j)=t+2 by abel] at h
    left
    let F (t : Fin 3 × Fin 7) : V := ![c t.2,w t.2,X t.2] t.1
    have inj : Function.Injective F := by
      rintro ⟨u,i⟩ ⟨v,j⟩ he
      fin_cases u <;> fin_cases v
      · exact Prod.ext rfl (c.injective he)
      · exact (collar.1 _ _ he).elim
      · exact (xc _ _ he.symm).elim
      · exact (collar.1 _ _ he.symm).elim
      · exact Prod.ext rfl (w.injective he)
      · exact (xw _ _ he.symm).elim
      · exact (xc _ _ he).elim
      · exact (xw _ _ he).elim
      · exact Prod.ext rfl (xi he)
    apply identified_petals F inj cc collar.2.1 (fun i ↦ by change G.Adj (w i) (X i); simpa using (Xw i).symm)
    intro i
    change G.Adj (X i) (X (i+2))
    rw [← coincide]
    exact XY i

private def FixedSeven {V : Type} (G : SimpleGraph V) := ∀ (c d : Seven G) (i j : Fin 7),
  c i = d j → Set.range c = Set.range d

private lemma rangeSeven {V : Type} {G : SimpleGraph V} (fixed : FixedSeven G) (c d : Seven G)
    {i j : Fin 7} (h : c i = d j) : Set.range c = Set.range d := fixed c d i j h

private def feasibleSeven : List ℕ → ℕ → Bool
  | [], k => k == 0
  | d::ds, k => (decide (d+1 ≤ k) && feasibleSeven ds (k-(d+1))) ||
      (decide (8-d ≤ k) && feasibleSeven ds (k-(8-d)))

private lemma feasible_left (d : ℕ) (ds : List ℕ) (k : ℕ) (h : feasibleSeven ds k) :
    feasibleSeven (d::ds) (k+(d+1)) := by
  simp [feasibleSeven,h]

private lemma feasible_right (d : ℕ) (ds : List ℕ) (k : ℕ) (h : feasibleSeven ds k) :
    feasibleSeven (d::ds) (k+(8-d)) := by
  simp [feasibleSeven,h]

private def turnSeven (p : Fin 4) : ℕ := ![1,1,2,3] p

private def turnSeq (p : Fin 4) : ℕ → List ℕ
  | 0 => []
  | n+1 => turnSeven p :: turnSeq (p-1) n

private lemma four_more (p : Fin 4) (n : ℕ) (x k : ℕ) (h : feasibleSeven (turnSeq p n ++ [x]) k) :
    feasibleSeven (turnSeq p (n+4) ++ [x]) (k+11) ∧
    feasibleSeven (turnSeq p (n+4) ++ [x]) (k+25) := by
  have ph : p-1-1-1-1 = p := (show ∀ p : Fin 4, p-1-1-1-1=p by decide) p
  have hlo : 1 + turnSeven (p-1-1-1) + (turnSeven (p-1-1)+1) + (turnSeven (p-1)+1) +
      (turnSeven p+1) = 11 :=
    (show ∀ p : Fin 4, 1 + turnSeven (p-1-1-1) + (turnSeven (p-1-1)+1) + (turnSeven (p-1)+1) +
      (turnSeven p+1) = 11 by decide) p
  have hhi : (8-turnSeven (p-1-1-1)) + (8-turnSeven (p-1-1)) + (8-turnSeven (p-1)) +
      (8-turnSeven p) = 25 :=
    (show ∀ p : Fin 4, (8-turnSeven (p-1-1-1)) + (8-turnSeven (p-1-1)) + (8-turnSeven (p-1)) +
      (8-turnSeven p) = 25 by decide) p
  simp only [turnSeq, List.cons_append, ph]
  constructor
  · rw [show k+11 = k+(turnSeven (p-1-1-1)+1)+(turnSeven (p-1-1)+1)+(turnSeven (p-1)+1)+(turnSeven p+1) by omega]
    exact feasible_left _ _ _ (feasible_left _ _ _ (feasible_left _ _ _ (feasible_left _ _ _ h)))
  · rw [show k+25 = k+(8-turnSeven (p-1-1-1))+(8-turnSeven (p-1-1))+(8-turnSeven (p-1))+(8-turnSeven p) by omega]
    exact feasible_right _ _ _ (feasible_right _ _ _ (feasible_right _ _ _ (feasible_right _ _ _ h)))

private def sevenMask : List ℕ → ℕ
  | [] => 1
  | d::ds => let s := sevenMask ds; (s <<< (d+1)) ||| (s <<< (8-d))

private lemma mask_feasible (ds : List ℕ) (k : ℕ) : (sevenMask ds).testBit k = feasibleSeven ds k := by
  induction ds generalizing k with
  | nil => cases k <;> simp [sevenMask,feasibleSeven,Nat.testBit_succ]
  | cons d ds ih => simp only [sevenMask,Nat.testBit_or,Nat.testBit_shiftLeft,ih,feasibleSeven,ge_iff_le]

private def baseLow (r : Fin 4) : ℕ := ![26,30,33,35] r

set_option maxHeartbeats 2000000 in
private lemma base_interval_dec : ∀ p r : Fin 4, ∀ x : Fin 3, ∀ t : Fin 43, t.val ≤ baseLow r →
    (sevenMask (turnSeq p (8+r.val) ++ [x.val+1])).testBit (baseLow r+t.val) := by decide

private lemma long_interval (p : Fin 4) (n x : ℕ) (hn : 8 ≤ n) (hx : 1 ≤ x) (hx' : x ≤ 3) :
    ∃ a : ℕ, 15 ≤ a ∧ ∀ k, a ≤ k → k ≤ 2*a → feasibleSeven (turnSeq p n ++ [x]) k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 12
    · let r : Fin 4 := ⟨n-8,by omega⟩
      let y : Fin 3 := ⟨x-1,by omega⟩
      have hr : 8+r.val = n := by dsimp [r]; omega
      have hy : y.val+1=x := by dsimp [y]; omega
      have ha := (show ∀ r : Fin 4, 15 ≤ baseLow r ∧ baseLow r ≤ 42 by decide) r
      refine ⟨baseLow r,ha.1,fun k lo hi ↦ ?_⟩
      let t : Fin 43 := ⟨k-baseLow r,by omega⟩
      have ht : t.val ≤ baseLow r := by dsimp [t]; omega
      have h := base_interval_dec p r y t ht
      rwa [mask_feasible,hr,hy,show baseLow r+t.val=k by dsimp [t]; omega] at h
    · obtain ⟨a,ha,h⟩ := ih (n-4) (by omega) (by omega)
      refine ⟨a+11,by omega,fun k hk hk' ↦ ?_⟩
      have hn4 : n-4+4=n := by omega
      by_cases low : k ≤ 2*a+11
      · have e := (four_more p (n-4) x (k-11) (h _ (by omega) (by omega))).1
        rwa [hn4,show k-11+11=k by omega] at e
      · have e := (four_more p (n-4) x (k-25) (h _ (by omega) (by omega))).2
        rwa [hn4,show k-25+25=k by omega] at e

private lemma dyadic_in_interval {a : ℕ} (ha : 4 ≤ a) : ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2^k ∧ 2^k ≤ 2*a := by
  let k := Nat.clog 2 a
  have lo : a ≤ 2^k := Nat.le_pow_clog (by decide) a
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at lo <;> omega
  have hsmall : k-1 < k := by omega
  have hb := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).mp hsmall
  refine ⟨k,hk,lo,?_⟩
  calc
    2^k = 2^(k-1+1) := by congr 1; omega
    _ ≤ 2*a := by rw [pow_succ]; omega

private lemma periodic_power (p : Fin 4) (n x : ℕ) (hn : 5 ≤ n) (hx : 1 ≤ x) (hx' : x ≤ 3) :
    ∃ k : ℕ, 2 ≤ k ∧ feasibleSeven (turnSeq p n ++ [x]) (2^k) := by
  by_cases big : 8 ≤ n
  · obtain ⟨a,ha,h⟩ := long_interval p n x big hx hx'
    obtain ⟨k,hk,lo,hi⟩ := dyadic_in_interval (by omega : 4 ≤ a)
    exact ⟨k,hk,h _ lo hi⟩
  · let r : Fin 3 := ⟨n-5,by omega⟩
    let y : Fin 3 := ⟨x-1,by omega⟩
    have small : ∀ p : Fin 4, ∀ r y : Fin 3, ∃ j : Fin 5,
        (sevenMask (turnSeq p (5+r.val) ++ [y.val+1])).testBit (2^(j.val+2)) := by decide
    obtain ⟨j,h⟩ := small p r y
    rw [mask_feasible,show 5+r.val=n by dsimp [r]; omega,show y.val+1=x by dsimp [y]; omega] at h
    exact ⟨j.val+2,by omega,h⟩

private def distSeven (i j : Fin 7) : ℕ := min (j-i).val (i-j).val

private def arcListSeven (i j : Fin 7) (long : Bool) : List (Fin 7) :=
  if decide ((j-i).val ≤ (i-j).val) != long then
    (List.range ((j-i).val+1)).map (fun k ↦ i + Fin.ofNat 7 k)
  else
    (List.range ((i-j).val+1)).map (fun k ↦ i - Fin.ofNat 7 k)

private lemma seven_arcs : ∀ (i j : Fin 7) (long : Bool), i ≠ j →
    let l := arcListSeven i j long
    l.Nodup ∧ l.IsChain (cycleGraph 7).Adj ∧ l.head? = some i ∧ l.getLast? = some j ∧
      l.length = (if long then 8-distSeven i j else distSeven i j+1) := by decide

private structure SevenLeg {V : Type} (G : SimpleGraph V) where
  c : Seven G
  start : Fin 7
  stop : Fin 7

private def SevenLeg.dist {V : Type} {G : SimpleGraph V} (u : SevenLeg G) : ℕ :=
  distSeven u.start u.stop

private def SevenLeg.link {V : Type} {G : SimpleGraph V} (u v : SevenLeg G) : Prop :=
  G.Adj (u.c u.stop) (v.c v.start)

private def SevenLeg.apart {V : Type} {G : SimpleGraph V} (u v : SevenLeg G) : Prop :=
  Disjoint (Set.range u.c) (Set.range v.c)

private def SegmentSeven {V : Type} (G : SimpleGraph V) (P : List V) (x y : V) (k : ℕ) : Prop :=
  P.length = k ∧ P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some x ∧ P.getLast? = some y

private lemma seven_piece {V : Type} {G : SimpleGraph V} (u : SevenLeg G) (h : u.start ≠ u.stop)
    (long : Bool) : ∃ P : List V, SegmentSeven G P (u.c u.start) (u.c u.stop)
      (if long then 8-u.dist else u.dist+1) ∧ ∀ x ∈ P, x ∈ Set.range u.c := by
  let l := arcListSeven u.start u.stop long
  obtain ⟨hd,hc,hh,hl,hlen⟩ := seven_arcs _ _ long h
  refine ⟨l.map u.c, ⟨by simpa [l,SevenLeg.dist] using hlen,hd.map u.c.injective,?_,?_,?_⟩,?_⟩
  · exact List.isChain_map_of_isChain u.c (fun i j h ↦ u.c.toHom.map_rel' h) hc
  · simp only [List.head?_map,l,hh,Option.map_some]
  · simp only [List.getLast?_map,l,hl,Option.map_some]
  · intro x hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hx
    exact ⟨j,hj⟩

private lemma joinSeven {V : Type} {G : SimpleGraph V} {P Q : List V} {a b c d : V}
    {n k : ℕ} (hP : SegmentSeven G P a b n) (hQ : SegmentSeven G Q c d k)
    (apart : List.Disjoint P Q) (adj : G.Adj b c) : SegmentSeven G (P++Q) a d (n+k) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := hP
  obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := hQ
  have pne : P ≠ [] := by rintro rfl; simp at p₄
  have qne : Q ≠ [] := by rintro rfl; simp at q₄
  refine ⟨by simp [p₁,q₁],List.nodup_append'.mpr ⟨p₂,q₂,apart⟩,p₃.append q₃ ?_,?_,?_⟩
  · simpa [p₅,q₄] using adj
  · simpa [pne] using p₄
  · simpa [List.getLast?_append_of_ne_nil _ qne] using q₅

private lemma realizeSeven {V : Type} {G : SimpleGraph V} (u : SevenLeg G) (us : List (SevenLeg G))
    (simple : (u::us).Pairwise SevenLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain SevenLeg.link)
    (k : ℕ) (ok : feasibleSeven ((u::us).map SevenLeg.dist) k) :
    ∃ P : List V, SegmentSeven G P (u.c u.start)
      (((u::us).getLast (by simp)).c ((u::us).getLast (by simp)).stop) k ∧
      ∀ x ∈ P, ∃ v ∈ u::us, x ∈ Set.range v.c := by
  induction us generalizing u k with
  | nil =>
    simp only [List.map_cons,List.map_nil,feasibleSeven,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq] at ok
    have h : k = u.dist+1 ∨ k = 8-u.dist := by rcases ok with h|h <;> omega
    rcases h with rfl|rfl
    · obtain ⟨P,hP,hv⟩ := seven_piece u (nontriv u (by simp)) false
      exact ⟨P,hP,fun x hx ↦ ⟨u,by simp,hv x hx⟩⟩
    · obtain ⟨P,hP,hv⟩ := seven_piece u (nontriv u (by simp)) true
      exact ⟨P,hP,fun x hx ↦ ⟨u,by simp,hv x hx⟩⟩
  | cons v vs ih =>
    have aux (long : Bool) (sz : ℕ) (hs : sz = if long then 8-u.dist else u.dist+1)
        (le : sz ≤ k) (ok' : feasibleSeven ((v::vs).map SevenLeg.dist) (k-sz)) :
        ∃ P : List V, SegmentSeven G P (u.c u.start)
          (((v::vs).getLast (by simp)).c ((v::vs).getLast (by simp)).stop) k ∧
          ∀ x ∈ P, ∃ w ∈ u::v::vs, x ∈ Set.range w.c := by
      obtain ⟨P,hP,hpu⟩ := seven_piece u (nontriv _ (by simp)) long
      obtain ⟨Q,hQ,hqv⟩ := ih v simple.tail (fun z hz ↦ nontriv z (List.mem_cons_of_mem _ hz))
        chain.tail _ ok'
      have apart : List.Disjoint P Q := by
        apply List.disjoint_left.mpr
        intro x hx hy
        obtain ⟨w,hw,hwx⟩ := hqv x hy
        exact Set.disjoint_left.mp (List.pairwise_cons.mp simple |>.1 w hw) (hpu x hx) hwx
      rw [← hs] at hP
      have hpq := joinSeven hP hQ apart (List.isChain_cons_cons.mp chain).1
      rw [Nat.add_sub_of_le le] at hpq
      refine ⟨P++Q,hpq,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨u,by simp,hpu x hx⟩
      · obtain ⟨w,hw,hx⟩ := hqv x hx
        exact ⟨w,List.mem_cons_of_mem _ hw,hx⟩
    change feasibleSeven (u.dist :: (v::vs).map SevenLeg.dist) k = true at ok
    simp only [feasibleSeven,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.elim (fun h ↦ aux false _ rfl h.1 h.2) (fun h ↦ aux true _ rfl h.1 h.2)

private lemma ringSeven {V : Type} {G : SimpleGraph V} (u : SevenLeg G) (us : List (SevenLeg G))
    (simple : (u::us).Pairwise SevenLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain SevenLeg.link)
    (close : ((u::us).getLast (by simp)).link u)
    (k : ℕ) (hk : 3 ≤ k) (ok : feasibleSeven ((u::us).map SevenLeg.dist) k) : cycleGraph k ⊑ G := by
  obtain ⟨P,⟨len,dup,ch,head,last⟩,_⟩ := realizeSeven u us simple nontriv chain k ok
  rw [← len] at hk ⊢
  apply OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G P hk dup ch
  intro h
  rwa [List.head_of_head?_eq_some head,List.getLast_of_getLast?_eq_some last]

private lemma sepSeven {V : Type} {G : SimpleGraph V} (fixed : FixedSeven G) (c d : Seven G)
    (ne : Set.range c ≠ Set.range d) : Disjoint (Set.range c) (Set.range d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  exact ne (rangeSeven fixed c d h.symm)

private lemma distSeven_limits : ∀ i j : Fin 7, i ≠ j → 1 ≤ distSeven i j ∧ distSeven i j ≤ 3 := by
  decide

private noncomputable def homeSeven {V : Type} {G : SimpleGraph V}
    (cov : ∀ x, ∃ c : Seven G, c 0 = x) (v : V) : Set V := Set.range (cov v).choose

private lemma homeSeven_of {V : Type} {G : SimpleGraph V} (fixed : FixedSeven G)
    (cov : ∀ x, ∃ c : Seven G, c 0 = x) (c : Seven G) (i : Fin 7) :
    homeSeven cov (c i) = Set.range c := rangeSeven fixed _ _ (cov (c i)).choose_spec

private lemma extNeighborUnique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (c : Seven G) (i : Fin 7) {x y : V}
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (ax : G.Adj (c i) x) (ay : G.Adj (c i) y) :
    x = y := by
  classical
  by_contra ne
  have a : G.Adj (c i) (c (i+1)) := c.toHom.map_rel' ((show ∀ i : Fin 7, (cycleGraph 7).Adj i (i+1) by decide) i)
  have b : G.Adj (c i) (c (i+6)) := c.toHom.map_rel' ((show ∀ i : Fin 7, (cycleGraph 7).Adj i (i+6) by decide) i)
  have sub : ({x,y,c (i+1),c (i+6)} : Finset V) ⊆ G.neighborFinset (c i) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [*]
  have h := Finset.card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree,deg] at h
  have hxy (j : Fin 7) : x ≠ c j ∧ y ≠ c j := ⟨fun he ↦ hx ⟨j,he.symm⟩,fun he ↦ hy ⟨j,he.symm⟩⟩
  have hij : c (i+1) ≠ c (i+6) := c.injective.ne ((show ∀ i : Fin 7, i+1 ≠ i+6 by decide) i)
  simp [ne,(hxy _).1,(hxy _).2,hij] at h

private abbrev Coverage {V : Type} (G : SimpleGraph V) := ∀ v : V, ∃ c : Seven G, c 0 = v

private lemma home_self {V : Type} {G : SimpleGraph V} (cov : Coverage G) (v : V) :
    v ∈ homeSeven cov v := ⟨0,(cov v).choose_spec⟩

private lemma exterior_matching {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (fixed : FixedSeven G) (cov : Coverage G)
    (ext : ∀ (c : Seven G) i, ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c) :
    ∃ f : V → V, (∀ x, G.Adj x (f x)) ∧ (∀ x, homeSeven cov x ≠ homeSeven cov (f x)) ∧
      (∀ x y, G.Adj x y → homeSeven cov x ≠ homeSeven cov y → f x = y) ∧
      (∀ x, f (f x) = x) := by
  have uniq (x : V) : ∃! y : V, G.Adj x y ∧ homeSeven cov x ≠ homeSeven cov y := by
    obtain ⟨c,hc⟩ := cov x
    obtain ⟨y,hy,ho⟩ := ext c 0
    have hh : homeSeven cov x = Set.range c := hc ▸ homeSeven_of fixed cov c 0
    have sep : homeSeven cov x ≠ homeSeven cov y := by
      intro he
      have := home_self cov y
      rw [← he,hh] at this
      exact ho this
    refine ⟨y,⟨hc ▸ hy,sep⟩,fun z hz ↦ ?_⟩
    apply extNeighborUnique deg c 0 _ ho (hc.symm ▸ hz.1) hy
    rintro ⟨k,rfl⟩
    exact hz.2 (hh.trans (homeSeven_of fixed cov c k).symm)
  let f := fun x ↦ (uniq x).choose
  have hf (x : V) := (uniq x).choose_spec
  refine ⟨f,fun x ↦ (hf x).1.1,fun x ↦ (hf x).1.2,?_,?_⟩
  · exact fun x y hxy hsep ↦ ((hf x).2 y ⟨hxy,hsep⟩).symm
  · exact fun x ↦ ((hf (f x)).2 x ⟨(hf x).1.1.symm, (hf x).1.2.symm⟩).symm

private lemma home_map {V : Type} {G : SimpleGraph V} (fixed : FixedSeven G) (cov : Coverage G)
    (g : G ≃g G) (x : V) : homeSeven cov (g x) = g '' homeSeven cov x := by
  obtain ⟨c,rfl⟩ := cov x
  rw [homeSeven_of fixed cov c]
  have h := homeSeven_of fixed cov (g.toCopy.comp c) 0
  change homeSeven cov (g (c 0)) = Set.range (g ∘ c) at h
  rwa [Set.range_comp] at h

private structure SevenWorld {V : Type} (G : SimpleGraph V) where
  fixed : FixedSeven G
  cover : Coverage G
  mate : V → V
  adj : ∀ x, G.Adj x (mate x)
  outside : ∀ x, homeSeven cover x ≠ homeSeven cover (mate x)
  twice : ∀ x, mate (mate x) = x
  commute : ∀ (g : G ≃g G) x, mate (g x) = g (mate x)
  rotate : ∀ c : Seven G, RotatesSeven c
  separate : ∀ c : Seven G, Function.Injective (fun i ↦ homeSeven cover (mate (c i)))
  girth : ∀ n : ℕ, 3 ≤ n → n ≤ 6 → ¬cycleGraph n ⊑ G
  avoid : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G

private def smallHit (ds : List ℕ) : Bool :=
  [3,4,5,6,8,16,32].any (sevenMask ds).testBit

private lemma noSmallRing {V : Type} {G : SimpleGraph V} (W : SevenWorld G)
    (u : SevenLeg G) (us : List (SevenLeg G)) (simple : (u::us).Pairwise SevenLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain SevenLeg.link)
    (close : ((u::us).getLast (by simp)).link u) : ¬ smallHit ((u::us).map SevenLeg.dist) := by
  intro hg
  obtain ⟨k,hk,hbit⟩ := List.any_eq_true.mp hg
  rw [mask_feasible] at hbit
  have bad := ringSeven u us simple nontriv chain close k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact W.girth _ (by decide) (by decide) (bad (by decide) hbit)
    | exact W.avoid 3 (by decide) (bad (by decide) hbit)
    | exact W.avoid 4 (by decide) (bad (by decide) hbit)
    | exact W.avoid 5 (by decide) (bad (by decide) hbit)

private def phaseSeven (p : Fin 4) (i : ℕ) : Fin 4 := p-Fin.ofNat 4 i

open Fin.NatCast in
private lemma phase_succ (p : Fin 4) (i : ℕ) : phaseSeven (p+1) (i+1) = phaseSeven p i := by
  simp [phaseSeven, Nat.cast_add]

private def portSeven (p : Fin 4) : Fin 7 := Fin.ofNat 7 (turnSeven p)

private structure SevenTrail {V : Type} {G : SimpleGraph V} (W : SevenWorld G) (p : Fin 4) (n : ℕ) where
  c : ℕ → Seven G
  t : ℕ → Fin 7
  sep : ∀ i j, i < j → j ≤ n → Disjoint (Set.range (c i)) (Set.range (c j))
  bond : ∀ j, j < n → W.mate (c j 0) = c (j+1) (t (j+1))
  turn : ∀ j, j < n → distSeven (t (j+1)) 0 = turnSeven (phaseSeven p (j+1))

private def extendSeven {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) (s : Fin 7) (hs : distSeven s 0 = turnSeven p)
    (d : Seven G) (hd : d 0 = W.mate (T.c 0 s))
    (fresh : ∀ i, i ≤ n → Disjoint (Set.range d) (Set.range (T.c i))) : SevenTrail W (p+1) (n+1) where
  c := fun | 0 => d | i+1 => T.c i
  t := fun | 0 => 0 | 1 => s | i+2 => T.t (i+1)
  sep := by
    intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact fresh j (by omega)
      | succ i => exact T.sep i j (by omega) (by omega)
  bond := by
    intro j hj
    cases j with
    | zero => change W.mate (d 0) = T.c 0 s; rw [hd,W.twice]
    | succ j => exact T.bond j (by omega)
  turn := by
    intro j hj
    cases j with
    | zero => change distSeven s 0 = turnSeven (phaseSeven (p+1) (0+1)); rw [phase_succ]; simpa [phaseSeven] using hs
    | succ j => simpa only [phase_succ] using T.turn j (by omega)

private lemma turn_pos : ∀ p : Fin 4, 1 ≤ turnSeven p ∧ turnSeven p ≤ 3 := by decide

private lemma trail_port_ne {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) {i : ℕ} (hi : 0 < i) (hb : i ≤ n) : T.t i ≠ 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  intro h
  have ht := T.turn j (by omega)
  rw [h,show distSeven 0 0=0 by decide] at ht
  have := turn_pos (phaseSeven p (j+1))
  omega

private lemma turnSeq_len (p : Fin 4) (n : ℕ) : (turnSeq p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [turnSeq,ih]

private lemma turnSeq_index (p : Fin 4) (n i : ℕ) (h : i < (turnSeq p n).length) :
    (turnSeq p n)[i] = turnSeven (phaseSeven p i) := by
  induction n generalizing p i with
  | zero => simp [turnSeq] at h
  | succ n ih =>
    cases i with
    | zero => simp [turnSeq,phaseSeven]
    | succ i =>
      have hi : i < (turnSeq (p-1) n).length := by simpa [turnSeq] using h
      have ph := phase_succ (p-1) i
      simpa [turnSeq,sub_add_cancel] using (ih (p-1) i hi).trans (congrArg turnSeven ph.symm)

private lemma ringSeven_list {V : Type} {G : SimpleGraph V} (L : List (SevenLeg G)) (ne : L ≠ [])
    (sep : L.Pairwise SevenLeg.apart) (parts : ∀ l ∈ L, l.start ≠ l.stop) (chain : L.IsChain SevenLeg.link)
    (close : (L.getLast ne).link (L.head ne)) (k : ℕ) (hk : 3 ≤ k)
    (ok : feasibleSeven (L.map SevenLeg.dist) k) : cycleGraph k ⊑ G := by
  cases L with
  | nil => contradiction
  | cons u us => exact ringSeven u us sep parts chain close k hk ok

private lemma longChord {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) (k : ℕ) (hk : 5 ≤ k) (kn : k ≤ n) (s b : Fin 7)
    (hs : distSeven s 0 = turnSeven p) (hb : T.t k ≠ b) (edge : W.mate (T.c 0 s) = T.c k b) :
    False := by
  let seg (j : Fin (k+1)) : SevenLeg G :=
    ⟨T.c j.val,if j.val=0 then s else T.t j.val,if j.val=k then b else 0⟩
  let L := List.ofFn seg
  have sep : L.Pairwise SevenLeg.apart :=
    List.pairwise_ofFn.mpr fun {i j} hij ↦ T.sep i.val j.val hij (by have := j.isLt; omega)
  have sn : s ≠ 0 := by
    rintro rfl
    have := turn_pos p
    rw [show distSeven 0 0=0 by decide] at hs
    omega
  have parts : ∀ l ∈ L, l.start ≠ l.stop := by
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    by_cases h₀ : i.val = 0
    · simpa [seg,h₀,show 0 ≠ k by omega] using sn
    by_cases he : i.val = k
    · simpa [seg,he,show k ≠ 0 by omega] using hb
    · simpa [seg,h₀,he] using trail_port_ne T (i := i.val) (by omega) (by have := i.isLt; omega)
  have chain : L.IsChain SevenLeg.link := by
    apply List.isChain_ofFn.mpr
    intro i hi
    have adj := W.adj (T.c i 0)
    rw [T.bond i (by omega)] at adj
    simpa [SevenLeg.link,seg,show i ≠ k by omega] using adj
  have ne : L ≠ [] := by simp [L]
  have close : (L.getLast ne).link (L.head ne) := by
    have adj := (W.adj (T.c 0 s)).symm
    rw [edge] at adj
    dsimp only [L]
    rw [List.getLast_ofFn,List.head_ofFn]
    simpa [seg,SevenLeg.link] using adj
  have ds : L.map SevenLeg.dist = turnSeq p k ++ [distSeven (T.t k) b] := by
    apply List.ext_getElem
    · simp [L,turnSeq_len]
    · intro i hi hj
      have ik : i ≤ k := by simpa [L] using hi
      by_cases he : i = k
      · subst i
        rw [List.getElem_append_right (by simp [turnSeq_len])]
        simp only [L,List.getElem_map,List.getElem_ofFn,seg,SevenLeg.dist]
        simp [turnSeq_len,show k ≠ 0 by omega]
      · rw [List.getElem_append_left (by rw [turnSeq_len]; omega),turnSeq_index]
        simp only [L,List.getElem_map,List.getElem_ofFn,seg,SevenLeg.dist,if_neg he]
        by_cases z : i = 0
        · simpa [z,phaseSeven] using hs
        · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
          simpa using T.turn j (by omega)
  have lim := distSeven_limits (T.t k) b hb
  obtain ⟨e,he,hpower⟩ := periodic_power p k _ hk lim.1 lim.2
  rw [← ds] at hpower
  have big : 3 ≤ 2^e := by calc
    3 ≤ 2^2 := by decide
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
  exact W.avoid e he (ringSeven_list L ne sep parts chain close _ big hpower)

private lemma distinct_blocks {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) {i j : ℕ} (h : i < j) (hj : j ≤ n) (a b : Fin 7) : T.c i a ≠ T.c j b :=
  fun eq ↦ Set.disjoint_left.mp (T.sep i j h hj) ⟨a,rfl⟩ ⟨b,eq.symm⟩

private lemma classify_hit {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) (k : ℕ) (kn : k ≤ n) {s b : Fin 7}
    (hs : distSeven s 0 = turnSeven p) (edge : W.mate (T.c 0 s) = T.c k b) :
    (k=2 ∨ k=3 ∨ k=4) ∧ T.t k ≠ b ∧ (k<n → b ≠ 0) := by
  have sn : s ≠ 0 := by
    rintro rfl
    have := turn_pos p
    rw [show distSeven 0 0=0 by decide] at hs
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply W.outside (T.c 0 s)
    rw [edge,homeSeven_of W.fixed W.cover,homeSeven_of W.fixed W.cover]
  have hk1 : k ≠ 1 := by
    rintro rfl
    apply sn
    apply W.separate (T.c 0)
    change homeSeven W.cover (W.mate (T.c 0 s)) = homeSeven W.cover (W.mate (T.c 0 0))
    rw [edge,T.bond 0 (by omega),homeSeven_of W.fixed W.cover,homeSeven_of W.fixed W.cover]
  have hb : T.t k ≠ b := by
    intro he
    have hbond := T.bond (k-1) (by omega)
    rw [show k-1+1=k by omega,he,← edge] at hbond
    have hinj : Function.Injective W.mate := Function.LeftInverse.injective W.twice
    exact distinct_blocks T (i := 0) (j := k-1) (by omega) (by omega) s 0 (hinj hbond).symm
  have small : k < 5 := by
    by_contra! h
    exact longChord T k h kn s b hs hb edge
  refine ⟨by omega,hb,?_⟩
  intro lt hzero
  have hbond := T.bond k lt
  rw [← hzero,← edge,W.twice] at hbond
  exact distinct_blocks T (i := 0) (j := k+1) (by omega) (by omega) _ _ hbond

private def FanLengths (j a b : Fin 7) (r : ℕ) : List ℕ :=
  [distSeven (Fin.ofNat 7 r*j) 0,distSeven 0 b] ++ List.replicate (r-1) (distSeven a b) ++ [distSeven a 0]

private lemma fan_table : ∀ j a b : Fin 7, j ≠ 0 → a ≠ 0 → b ≠ 0 → a ≠ b →
    smallHit (FanLengths j a b 1) ∨ smallHit (FanLengths j a b 2) ∨
    smallHit (FanLengths j a b 3) ∨ smallHit (FanLengths j a b 4) := by decide

private lemma noFan {V : Type} {G : SimpleGraph V} (W : SevenWorld G) (c d : Seven G)
    (hd : W.mate (c 0)=d 0) (g : G ≃g G) (j a b : Fin 7) (jn : j ≠ 0)
    (rot : ∀ i, g (c i)=c (i+j)) (rim : W.mate (d b)=g (d a)) : False := by
  let D (i : ℕ) : Seven G := (g^i).toCopy.comp d
  have power (n : ℕ) (i : Fin 7) : (g^n) (c i)=c (i+Fin.ofNat 7 n*j) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (g^n) (g (c i)) = _
      rw [rot,ih]
      congr 1
      open Fin.NatCast in
        simp [Nat.cast_add,add_mul]
      abel
  have spoke (i : ℕ) : W.mate (c (Fin.ofNat 7 i*j))=D i 0 := by
    change _ = (g^i) (d 0)
    rw [← hd,← W.commute]
    simp [power]
  have dif (i : ℕ) : Disjoint (Set.range c) (Set.range (D i)) := by
    apply sepSeven W.fixed
    have h := W.outside (c (Fin.ofNat 7 i*j))
    rwa [spoke,homeSeven_of W.fixed W.cover,homeSeven_of W.fixed W.cover] at h
  have diff (i k : ℕ) (hik : i<k) (hk : k≤4) : Disjoint (Set.range (D i)) (Set.range (D k)) := by
    apply sepSeven W.fixed
    intro h
    have eq : Fin.ofNat 7 i*j = Fin.ofNat 7 k*j := by
      apply W.separate c
      change homeSeven W.cover (W.mate (c (Fin.ofNat 7 i*j))) =
        homeSeven W.cover (W.mate (c (Fin.ofNat 7 k*j)))
      rw [spoke,spoke,homeSeven_of W.fixed W.cover,homeSeven_of W.fixed W.cover,h]
    have finite : ∀ (i k : Fin 5) (j : Fin 7), i<k → j ≠ 0 → Fin.ofNat 7 i.val*j ≠ Fin.ofNat 7 k.val*j := by decide
    exact finite ⟨i,by omega⟩ ⟨k,by omega⟩ j hik jn eq
  have step (i : ℕ) : W.mate (D i b) = D (i+1) a := by
    change W.mate ((g^i) (d b)) = (g^(i+1)) (d a)
    rw [W.commute,rim,pow_succ]
    rfl
  have link (i : ℕ) : G.Adj (D i b) (D (i+1) a) := step i ▸ W.adj (D i b)
  have contact (i : ℕ) : G.Adj (c (Fin.ofNat 7 i*j)) (D i 0) := spoke i ▸ W.adj _
  have an : a ≠ 0 := by
    rintro rfl
    have eq := (step 0).trans (spoke 1).symm
    have fi : Function.Injective W.mate := Function.LeftInverse.injective W.twice
    exact Set.disjoint_left.mp (dif 0) ⟨_,rfl⟩ ⟨b,fi eq⟩
  have bn : b ≠ 0 := by
    rintro rfl
    have eq := step 0
    rw [← spoke 0,W.twice] at eq
    exact Set.disjoint_left.mp (dif 1) ⟨_,eq⟩ ⟨a,rfl⟩
  have ab : a ≠ b := by
    rintro rfl
    have eq := step 1
    rw [← step 0,W.twice] at eq
    exact Set.disjoint_left.mp (diff 0 2 (by decide) (by decide)) ⟨a,eq⟩ ⟨a,rfl⟩
  let center (r : ℕ) : SevenLeg G := ⟨c,Fin.ofNat 7 r*j,0⟩
  let item (r : ℕ) (x y : Fin 7) : SevenLeg G := ⟨D r,x,y⟩
  have nz1 : 1*j ≠ 0 := (show ∀ j : Fin 7, j ≠ 0 → Fin.ofNat 7 1*j ≠ 0 by decide) j jn
  have nz2 : 2*j ≠ 0 := (show ∀ j : Fin 7, j ≠ 0 → Fin.ofNat 7 2*j ≠ 0 by decide) j jn
  have nz3 : 3*j ≠ 0 := (show ∀ j : Fin 7, j ≠ 0 → Fin.ofNat 7 3*j ≠ 0 by decide) j jn
  have nz4 : 4*j ≠ 0 := (show ∀ j : Fin 7, j ≠ 0 → Fin.ofNat 7 4*j ≠ 0 by decide) j jn
  have diff01 := diff 0 1 (by decide) (by decide)
  have diff02 := diff 0 2 (by decide) (by decide)
  have diff03 := diff 0 3 (by decide) (by decide)
  have diff04 := diff 0 4 (by decide) (by decide)
  have diff12 := diff 1 2 (by decide) (by decide)
  have diff13 := diff 1 3 (by decide) (by decide)
  have diff14 := diff 1 4 (by decide) (by decide)
  have diff23 := diff 2 3 (by decide) (by decide)
  have diff24 := diff 2 4 (by decide) (by decide)
  have diff34 := diff 3 4 (by decide) (by decide)
  have contact0 : G.Adj (c 0) (D 0 0) := by simpa using contact 0
  have ban1 := noSmallRing W (center 1) [item 0 0 b,item 1 a 0]
    (by simp [center,item,SevenLeg.apart,dif,diff01])
    (by simp [center,item,an,Ne.symm bn]; exact nz1)
    (by simp [center,item,SevenLeg.link,contact0,link])
    (by simpa [center,item,SevenLeg.link] using (contact 1).symm)
  have fail1 : ¬smallHit (FanLengths j a b 1) := ban1
  have ban2 := noSmallRing W (center 2) [item 0 0 b,item 1 a b,item 2 a 0]
    (by simp [center,item,SevenLeg.apart,dif,diff01,diff02,diff12])
    (by simp [center,item,nz2,an,Ne.symm bn,ab])
    (by simp [center,item,SevenLeg.link,contact0,link])
    (by simpa [center,item,SevenLeg.link] using (contact 2).symm)
  have fail2 : ¬smallHit (FanLengths j a b 2) := ban2
  have ban3 := noSmallRing W (center 3) [item 0 0 b,item 1 a b,item 2 a b,item 3 a 0]
    (by simp [center,item,SevenLeg.apart,dif,diff01,diff02,diff03,diff12,diff13,diff23])
    (by simp [center,item,nz3,an,Ne.symm bn,ab])
    (by simp [center,item,SevenLeg.link,contact0,link])
    (by simpa [center,item,SevenLeg.link] using (contact 3).symm)
  have fail3 : ¬smallHit (FanLengths j a b 3) := ban3
  have ban4 := noSmallRing W (center 4) [item 0 0 b,item 1 a b,item 2 a b,item 3 a b,item 4 a 0]
    (by simp [center,item,SevenLeg.apart,dif,diff01,diff02,diff03,diff04,diff12,diff13,diff14,diff23,diff24,diff34])
    (by simp [center,item,nz4,an,Ne.symm bn,ab])
    (by simp [center,item,SevenLeg.link,contact0,link])
    (by simpa [center,item,SevenLeg.link] using (contact 4).symm)
  have fail4 : ¬smallHit (FanLengths j a b 4) := ban4
  exact (fan_table j a b jn an bn ab).elim fail1 (fun hh ↦ hh.elim fail2 (Or.elim · fail3 fail4))

private def regionEdge {V : Type} {G : SimpleGraph V} (W : SevenWorld G) (A B : Set V) : Prop :=
  ∃ x : V, homeSeven W.cover x = A ∧ homeSeven W.cover (W.mate x) = B

private lemma regionEdge_rev {V : Type} {G : SimpleGraph V} (W : SevenWorld G) {A B : Set V}
    (h : regionEdge W A B) : regionEdge W B A := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨W.mate x,hy,by rwa [W.twice]⟩

private lemma noRegionTriangle {V : Type} {G : SimpleGraph V} (W : SevenWorld G) {A B C : Set V}
    (xy : regionEdge W A B) (yz : regionEdge W B C) (zx : regionEdge W C A) : False := by
  obtain ⟨x,Aeq,Beq⟩ := xy
  obtain ⟨y,By,Cy⟩ := yz
  obtain ⟨z,Az,Cz⟩ := regionEdge_rev W zx
  obtain ⟨c,hc⟩ := W.cover x
  obtain ⟨d,hd⟩ := W.cover (W.mate x)
  have hA : A = Set.range c := Aeq.symm.trans (hc ▸ homeSeven_of W.fixed W.cover c 0)
  have hB : B = Set.range d := Beq.symm.trans (hd ▸ homeSeven_of W.fixed W.cover d 0)
  have zc := home_self W.cover z
  rw [Az,hA] at zc
  obtain ⟨j,hj⟩ := zc
  have jn : j ≠ 0 := by
    rintro rfl
    have eq := (W.outside y)
    rw [By,Cy,← Beq,← Cz,← hc,← hj] at eq
    exact eq rfl
  obtain ⟨f,hf⟩ := W.rotate c
  let g := f^j.val
  have rotate (i : Fin 7) : g (c i)=c (i+j) := by simpa [g] using iterate_around c f hf j.val i
  have Cgd : C = Set.range (g.toCopy.comp d) := by
    have eq : g (d 0) = W.mate z := by rw [hd,← W.commute,← hc,rotate,zero_add,hj]
    exact Cz.symm.trans (eq ▸ homeSeven_of W.fixed W.cover (g.toCopy.comp d) 0)
  have hy := home_self W.cover y
  rw [By,hB] at hy
  obtain ⟨b,hb⟩ := hy
  have hy' := home_self W.cover (W.mate y)
  rw [Cy,Cgd] at hy'
  obtain ⟨a,ha⟩ := hy'
  apply noFan W c d (by rw [hc,hd]) g j a b jn rotate
  rw [hb]
  exact ha.symm

private lemma regionBond {V : Type} {G : SimpleGraph V} (W : SevenWorld G)
    (c d : Seven G) {i j : Fin 7} (edge : W.mate (c i) = d j) :
    regionEdge W (Set.range c) (Set.range d) := by
  exact ⟨c i,homeSeven_of W.fixed W.cover c i,by rw [edge,homeSeven_of W.fixed W.cover]⟩

private lemma noParallelSeven {V : Type} {G : SimpleGraph V} (fixed : FixedSeven G) (cov : Coverage G)
    (f : V → V) (adj : ∀ x, G.Adj x (f x)) (outside : ∀ x, homeSeven cov x ≠ homeSeven cov (f x))
    (inv : ∀ x, f (f x)=x) (avoid : ∀ n : ℕ, n=4 ∨ n=5 ∨ n=6 ∨ n=8 → ¬cycleGraph n ⊑ G)
    (c : Seven G) : Function.Injective (fun i ↦ homeSeven cov (f (c i))) := by
  intro i j h
  change homeSeven cov (f (c i)) = homeSeven cov (f (c j)) at h
  by_contra hn
  obtain ⟨d,hd⟩ := cov (f (c i))
  have hr : homeSeven cov (f (c i)) = Set.range d := hd ▸ homeSeven_of fixed cov d 0
  have hy := home_self cov (f (c j))
  rw [← h,hr] at hy
  obtain ⟨b,hb⟩ := hy
  have fi : Function.Injective f := Function.LeftInverse.injective inv
  have bne : b ≠ 0 := by
    rintro rfl
    exact hn (c.injective (fi (hd.symm.trans hb)))
  have sep : Disjoint (Set.range c) (Set.range d) := by
    apply sepSeven fixed
    rw [← hr,← homeSeven_of fixed cov c i]
    exact outside _
  let u : SevenLeg G := ⟨c,i,j⟩
  let v : SevenLeg G := ⟨d,b,0⟩
  have tab : ∀ i j b : Fin 7, i ≠ j → b ≠ 0 → ∃ n : Fin 9, (n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=8) ∧
      (sevenMask [distSeven i j,distSeven b 0]).testBit n.val := by decide
  obtain ⟨n,hsize,hbit⟩ := tab i j b hn bne
  rw [mask_feasible] at hbit
  apply avoid _ hsize
  have edgej : G.Adj (c j) (d b) := hb.symm ▸ adj (c j)
  have edgei : G.Adj (d 0) (c i) := hd.symm ▸ (adj (c i)).symm
  exact ringSeven u [v] (by simpa [u,v,SevenLeg.apart] using sep)
    (by simp [u,v,hn,bne]) (by simpa [u,v,SevenLeg.link] using edgej)
    (by simpa [u,v,SevenLeg.link] using edgei) n.val (by omega) hbit

private lemma longerSeven {V : Type} {G : SimpleGraph V} {W : SevenWorld G} {p : Fin 4} {n : ℕ}
    (T : SevenTrail W p n) : Nonempty (SevenTrail W (p+1) (n+1)) := by
  let s := portSeven p
  have hs : distSeven s 0 = turnSeven p := (show ∀ p : Fin 4, distSeven (portSeven p) 0=turnSeven p by decide) p
  have hs' : distSeven (-s) 0 = turnSeven p :=
    (show ∀ p : Fin 4, distSeven (-(portSeven p)) 0=turnSeven p by decide) p
  have hne : s ≠ -s := (show ∀ p : Fin 4, portSeven p ≠ -(portSeven p) by decide) p
  let fresh (v : Fin 7) := ∀ i, i ≤ n → homeSeven W.cover (W.mate (T.c 0 v)) ≠ Set.range (T.c i)
  have extend (v : Fin 7) (hv : distSeven v 0 = turnSeven p) (hf : fresh v) :
      Nonempty (SevenTrail W (p+1) (n+1)) := by
    obtain ⟨d,hd⟩ := W.cover (W.mate (T.c 0 v))
    refine ⟨extendSeven T v hv d hd (fun i hi ↦ sepSeven W.fixed d _ ?_)⟩
    rw [← homeSeven_of W.fixed W.cover d 0,hd]
    exact hf i hi
  by_cases f₁ : fresh s
  · exact extend s hs f₁
  by_cases f₂ : fresh (-s)
  · exact extend (-s) hs' f₂
  have collision (v : Fin 7) (hf : ¬ fresh v) :
      ∃ k ≤ n, ∃ b : Fin 7, W.mate (T.c 0 v) = T.c k b := by
    dsimp [fresh] at hf
    push Not at hf
    obtain ⟨k,hk,e⟩ := hf
    have hm := home_self W.cover (W.mate (T.c 0 v))
    rw [e] at hm
    obtain ⟨b,hb⟩ := hm
    exact ⟨k,hk,b,hb.symm⟩
  obtain ⟨k,hk,a,ea⟩ := collision s f₁
  obtain ⟨l,hl,b,eb⟩ := collision (-s) f₂
  have diff : k ≠ l := by
    rintro rfl
    apply hne
    apply W.separate (T.c 0)
    change homeSeven W.cover (W.mate (T.c 0 s)) = homeSeven W.cover (W.mate (T.c 0 (-s)))
    rw [ea,eb,homeSeven_of W.fixed W.cover,homeSeven_of W.fixed W.cover]
  have tight (j : ℕ) (hj : j ≤ n) (v z : Fin 7) (ht : distSeven v 0 = turnSeven p)
      (e : W.mate (T.c 0 v)=T.c j z) : j=3 ∨ j=4 := by
    have hsize := (classify_hit T j hj ht e).1
    rcases hsize with rfl|hsz
    · exact (noRegionTriangle W (regionBond W _ _ (T.bond 0 (by omega)))
        (regionBond W _ _ (T.bond 1 (by omega))) (regionEdge_rev W (regionBond W _ _ e))).elim
    · exact hsz
  have h₁ := tight k hk s a hs ea
  have h₂ := tight l hl (-s) b hs' eb
  have tri (x y : Fin 7) (h₃ : W.mate (T.c 0 x)=T.c 3 a) (h₄ : W.mate (T.c 0 y)=T.c 4 b) (hn : 4 ≤ n) : False :=
    noRegionTriangle W (regionBond W _ _ h₃) (regionBond W _ _ (T.bond 3 (by omega)))
      (regionEdge_rev W (regionBond W _ _ h₄))
  exfalso
  rcases h₁ with rfl|rfl
  · obtain rfl : l=4 := by omega
    exact tri _ _ ea eb hl
  · obtain rfl : l=3 := by omega
    exact noRegionTriangle W (regionBond W _ _ eb) (regionBond W _ _ (T.bond 3 (by omega)))
      (regionEdge_rev W (regionBond W _ _ ea))

private lemma sevenWorld_impossible {V : Type} [Fintype V] {G : SimpleGraph V}
    (W : SevenWorld G) (base : Seven G) : False := by
  have allPaths (n : ℕ) : ∃ p : Fin 4, Nonempty (SevenTrail W p n) := by
    induction n with
    | zero =>
      exact ⟨0,⟨⟨fun _ ↦ base,fun _ ↦ 0,by intros; omega,by intros; omega,by intros; omega⟩⟩⟩
    | succ n ih =>
      obtain ⟨p,⟨T⟩⟩ := ih
      exact ⟨p+1,longerSeven T⟩
  obtain ⟨p,⟨T⟩⟩ := allPaths (Fintype.card V)
  let f (i : Fin (Fintype.card V + 1)) := T.c i.val 0
  have fi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact False.elim (distinct_blocks T hij (by have := j.isLt; omega) 0 0 h)
    · exact Fin.ext hij
    · exact False.elim (distinct_blocks T hij (by have := i.isLt; omega) 0 0 h.symm)
  have bound := Fintype.card_le_of_injective f fi
  simp at bound

private abbrev rebase {V : Type} {G : SimpleGraph V} (c : Seven G) (i : Fin 7) (rev : Bool) :=
  labeledSeven c (1 : G ≃g G) i rev

private lemma rebase_at {V : Type} {G : SimpleGraph V} (c : Seven G) (i j : Fin 7) (rev : Bool) :
    rebase c i rev j = c (if rev then i-j else i+j) := rfl

private lemma rebase_range {V : Type} {G : SimpleGraph V} (c : Seven G) (i : Fin 7) (rev : Bool) :
    Set.range (rebase c i rev) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    cases rev
    · exact ⟨j-i,by simp [rebase_at]⟩
    · exact ⟨i-j,by simp [rebase_at]⟩

private lemma unbase {V : Type} {G : SimpleGraph V} (c d : Seven G) (i : Fin 7)
    (h : rebase c i false = rebase d i false) : c=d := by
  ext j
  have eq := congrArg (fun z : Seven G ↦ z (j-i)) h
  simpa only [rebase_at, Bool.false_eq_true,if_false,add_sub_cancel] using eq

private lemma unique_two {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x=3) (rot : ∀ c : Seven G, RotatesSeven c)
    (unique : ∀ c d : Seven G, c 0=d 0 → c 1=d 1 → c 2=d 2 → c 3=d 3 → c=d)
    (col : ∀ c : Seven G, ∃ w, CollarSeven c w) (h8 : ¬cycleGraph 8 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (c d : Seven G) (h₀ : c 0=d 0) (h₁ : c 1=d 1) (h₂ : c 2=d 2) : c=d := by
  by_cases h₃ : c 3=d 3
  · exact unique c d h₀ h₁ h₂ h₃
  by_cases h₆ : c 6=d 6
  · exact unbase c d 6 (unique _ _ h₆ h₀ h₁ h₂)
  obtain ⟨w,collar⟩ := col c
  have h30 : G.Adj (c 2) (d 3) := h₂.symm ▸ d.toHom.map_rel' (by decide : (cycleGraph 7).Adj 2 3)
  have h60 : G.Adj (c 0) (d 6) := h₀.symm ▸ d.toHom.map_rel' (by decide : (cycleGraph 7).Adj 0 6)
  have hw₃ : d 3=w 2 := by
    rcases collar_neighbors deg c w collar.1 collar.2.1 2 _ h30 with h|h|h
    · change d 3 = c 1 at h
      exact (d.injective.ne (by decide : (3:Fin 7) ≠ 1) (h.trans h₁)).elim
    · exact (h₃ h.symm).elim
    · exact h
  have hw₆ : d 6=w 0 := by
    rcases collar_neighbors deg c w collar.1 collar.2.1 0 _ h60 with h|h|h
    · exact (h₆ h.symm).elim
    · change d 6 = c 1 at h
      exact (d.injective.ne (by decide : (6:Fin 7) ≠ 1) (h.trans h₁)).elim
    · exact h
  exact ((twoEdgePetals deg unique c (rebase d 6 false) w collar (rot c) hw₆ h₀.symm h₁.symm h₂.symm hw₃).elim h8 h16).elim

private lemma surrounding_petals {V : Type} {G : SimpleGraph V} (f : (Fin 5 × Fin 7) → V)
    (inj : Function.Injective f)
    (e0 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (0,i+1)))
    (e1 : ∀ i : Fin 7, G.Adj (f (0,i)) (f (1,i)))
    (e2 : ∀ i : Fin 7, G.Adj (f (1,i)) (f (2,i)))
    (e3 : ∀ i : Fin 7, G.Adj (f (2,i)) (f (4,i)))
    (e4 : ∀ i : Fin 7, G.Adj (f (4,i)) (f (3,i)))
    (e5 : ∀ i : Fin 7, G.Adj (f (3,i)) (f (1,i+1))) : cycleGraph 32 ⊑ G := by
  let E (x y : (Fin 5 × Fin 7)) := ∃ i : Fin 7, x = (0,i) ∧ y = (0,i+1) ∨
      x = (0,i) ∧ y = (1,i) ∨
      x = (1,i) ∧ y = (2,i) ∨
      x = (2,i) ∧ y = (4,i) ∨
      x = (4,i) ∧ y = (3,i) ∨ x = (3,i) ∧ y = (1,i+1)
  let R (x y : (Fin 5 × Fin 7)) := E x y ∨ E y x
  let l : List (Fin 5 × Fin 7) := [(0,0), (0,1), (1,1), (3,0), (4,0), (2,0), (1,0), (3,6), (4,6), (2,6), (1,6), (3,5), (4,5), (2,5), (1,5), (3,4), (4,4), (2,4), (1,4), (3,3), (4,3), (2,3), (1,3), (3,2), (4,2), (2,2), (1,2), (0,2), (0,3), (0,4), (0,5), (0,6)]
  have ed (x y : (Fin 5 × Fin 7)) (h : E x y) : G.Adj (f x) (f y) := by
    obtain ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    all_goals first | exact e0 i | exact e1 i | exact e2 i | exact e3 i | exact e4 i | exact e5 i
  have rel (x y : (Fin 5 × Fin 7)) (h : R x y) : G.Adj (f x) (f y) := h.elim (ed x y) (fun hh ↦ (ed y x hh).symm)
  apply copy_from_labels f inj R rel l (by decide) (by decide) _ (by decide) (by dsimp [l,R,E]; decide)
  simp only [l,List.isChain_cons_cons,List.isChain_singleton,and_true]
  repeat' apply And.intro
  all_goals dsimp [R,E]; decide

private lemma avoidMiddle {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v=3) (g : G ≃g G) (A B Y W : Fin 7 → V)
    (sa : ∀ i, g (A i)=A (i+1)) (sy : ∀ i, g (Y i)=Y (i+1))
    (inj : Function.Injective A) (sep : ∀ i j, A i ≠ B j)
    (aw : ∀ i j, A i ≠ W j) (bw : ∀ i j, B i ≠ W j)
    (wedge : ∀ i, G.Adj (A i) (W i)) (ya : ∀ i, G.Adj (Y i) (A i))
    (yb : ∀ i, G.Adj (Y i) (B i)) : ∀ i j, Y i ≠ A j := by
  intro i j eq
  let k := j-i
  have sh (t : Fin 7) : Y t=A (t+k) := by
    have h := rows_shift g Y A sy sa eq t
    rwa [show j+(t-i)=t+k by dsimp [k]; abel] at h
  have z : Y 0 = A k := by simpa using sh 0
  have n : k ≠ 0 := by
    intro hk
    exact (ya 0).ne (z.trans (congrArg A hk))
  have e₁ : G.Adj (A k) (A 0) := z ▸ ya 0
  have e₂ : G.Adj (A k) (B 0) := z ▸ yb 0
  have e₃ : G.Adj (A k) (A (k+k)) := sh k ▸ (ya k).symm
  have ne := (show ∀ k : Fin 7, k ≠ 0 → k+k ≠ 0 by decide) k n
  rcases threeNeighbors deg (wedge k) e₁ e₂ (aw _ _).symm (bw _ _).symm (sep _ _) _ e₃ with h|h|h
  · exact aw _ _ h
  · exact ne (inj h)
  · exact sep _ _ h

private lemma oneEdgePetals {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x=3) (unique : ∀ c d : Seven G, c 0=d 0 → c 1=d 1 → c 2=d 2 → c=d)
    (c d : Seven G) (w : Fin 7 ↪ V) (collar : CollarSeven c w)
    (rotation : RotatesSeven c) (d₀ : d 0=w 0) (d₁ : d 1=c 0) (d₂ : d 2=c 1)
    (d₃ : d 3=w 1) : cycleGraph 32 ⊑ G := by
  obtain ⟨g,step⟩ := rotation
  have rc := iterate_around c g step
  have rw' := shiftSpoke deg c w collar g step
  have fixD : (g^7).toCopy.comp d = d := by
    apply unique
    · change (g^7) (d 0) = d 0; rw [d₀,rw']; rfl
    · change (g^7) (d 1) = d 1; rw [d₁,rc]; rfl
    · change (g^7) (d 2) = d 2; rw [d₂,rc]; rfl
  let D (i : Fin 7) := (g^i.val).toCopy.comp d
  let X := portOrbit g (d 6)
  let Y := portOrbit g (d 5)
  let Z := portOrbit g (d 4)
  have Xstep := orbit_step g (d 6) (congrArg (fun a : Seven G ↦ a 6) fixD)
  have Ystep := orbit_step g (d 5) (congrArg (fun a : Seven G ↦ a 5) fixD)
  have Zstep := orbit_step g (d 4) (congrArg (fun a : Seven G ↦ a 4) fixD)
  have a0 (i : Fin 7) : D i 0 = w i := by
    change (g^i.val) (d 0) = w i
    rw [d₀,rw']; simp
  have a1 (i : Fin 7) : D i 1 = c i := by
    change (g^i.val) (d 1) = c i
    rw [d₁,rc]; simp
  have a2 (i : Fin 7) : D i 2 = c (i+1) := by
    change (g^i.val) (d 2) = c (i+1)
    rw [d₂,rc]; simp [add_comm]
  have a3 (i : Fin 7) : D i 3 = w (i+1) := by
    change (g^i.val) (d 3) = w (i+1)
    rw [d₃,rw']; simp [add_comm]
  have map (i j l : Fin 7) (e : (cycleGraph 7).Adj j l) : G.Adj (D i j) (D i l) := (D i).toHom.map_rel' e
  have Xw (i : Fin 7) : G.Adj (X i) (w (i+0)) := by
    rw [add_zero,← a0]
    exact map i 6 0 (by decide)
  have Zw (i : Fin 7) : G.Adj (Z i) (w (i+1)) := a3 i ▸ map i 4 3 (by decide)
  have Xc (i : Fin 7) : X i ≠ c (i+0) := by
    rw [add_zero,← a1]
    exact (D i).injective.ne (by decide : (6 : Fin 7) ≠ 1)
  have Zc (i : Fin 7) : Z i ≠ c (i+1) := by
    rw [← a2]
    exact (D i).injective.ne (by decide : (4 : Fin 7) ≠ 2)
  have XY (i : Fin 7) : G.Adj (X i) (Y i) := map i 6 5 (by decide)
  have ZY (i : Fin 7) : G.Adj (Z i) (Y i) := map i 4 5 (by decide)
  obtain ⟨xc,xw,xt,xi⟩ := exteriorSpokeRow deg c w collar X 0 Xw Xc
  obtain ⟨zc,zw,zt,zi⟩ := exteriorSpokeRow deg c w collar Z 1 Zw Zc
  have xz (i j : Fin 7) : X i ≠ Z j := by
    intro eq
    have ij : i=j+1 := by simpa using xt i _ (eq.symm ▸ Zw j)
    let A := rebase (D i) 6 false
    let B := rebase (D j) 4 true
    have hA : A 1 = B 1 := by change D i 0 = D j 3; rw [a0,a3,ij]
    have hB : A 2 = B 2 := by change D i 1 = D j 2; rw [a1,a2,ij]
    have h := congrArg (fun v : Seven G ↦ v 3) (unique A B eq hA hB)
    change D i 2 = D j 1 at h
    rw [a2,a1,ij] at h
    exact (show ∀ t : Fin 7, t+1+1≠t by decide) j (c.injective h)
  have yc (i j : Fin 7) : Y i ≠ c j := by
    intro he
    rcases collar_neighbors deg c w collar.1 collar.2.1 j _ (he ▸ (XY i).symm) with h|h|h
    · exact xc _ _ h
    · exact xc _ _ h
    · exact xw _ _ h
  have yw (i j : Fin 7) : Y i ≠ w j := by
    intro he
    have ij : i=j := by simpa using xt i _ (he ▸ XY i)
    rw [← ij,← a0] at he
    exact (D i).injective.ne (by decide : (5 : Fin 7) ≠ 0) he
  have yx := avoidMiddle deg g X Z Y (fun i ↦ w (i+0)) Xstep Ystep xi xz
    (fun i j ↦ xw i _) (fun i j ↦ zw i _) Xw (fun i ↦ (XY i).symm) (fun i ↦ (ZY i).symm)
  have yz := avoidMiddle deg g Z X Y (fun i ↦ w (i+1)) Zstep Ystep zi (fun i j ↦ (xz j i).symm)
    (fun i j ↦ zw i _) (fun i j ↦ xw i _) Zw (fun i ↦ (ZY i).symm) (fun i ↦ (XY i).symm)
  have yi : Function.Injective Y := by
    intro i j he
    by_contra hn
    have h := threeNeighbors deg (XY i).symm (ZY i).symm (he.symm ▸ (XY j).symm)
      (xz _ _) (xi.ne hn) (xz _ _).symm (Z j) (he.symm ▸ (ZY j).symm)
    rcases h with hh|hh|hh
    · exact xz _ _ hh.symm
    · exact hn (zi hh.symm)
    · exact xz _ _ hh.symm
  have cc (i : Fin 7) : G.Adj (c i) (c (i+1)) := c.toHom.map_rel'
    ((show ∀ i : Fin 7, (cycleGraph 7).Adj i (i+1) by decide) i)
  let F (t : Fin 5 × Fin 7) : V := ![c t.2,w t.2,X t.2,Z t.2,Y t.2] t.1
  have inj : Function.Injective F := by
    rintro ⟨u,i⟩ ⟨v,j⟩ he
    fin_cases u <;> fin_cases v
    · exact Prod.ext rfl (c.injective he)
    · exact (collar.1 _ _ he).elim
    · exact (xc _ _ he.symm).elim
    · exact (zc _ _ he.symm).elim
    · exact (yc _ _ he.symm).elim
    · exact (collar.1 _ _ he.symm).elim
    · exact Prod.ext rfl (w.injective he)
    · exact (xw _ _ he.symm).elim
    · exact (zw _ _ he.symm).elim
    · exact (yw _ _ he.symm).elim
    · exact (xc _ _ he).elim
    · exact (xw _ _ he).elim
    · exact Prod.ext rfl (xi he)
    · exact (xz _ _ he).elim
    · exact (yx _ _ he.symm).elim
    · exact (zc _ _ he).elim
    · exact (zw _ _ he).elim
    · exact (xz _ _ he.symm).elim
    · exact Prod.ext rfl (zi he)
    · exact (yz _ _ he.symm).elim
    · exact (yc _ _ he).elim
    · exact (yw _ _ he).elim
    · exact (yx _ _ he).elim
    · exact (yz _ _ he).elim
    · exact Prod.ext rfl (yi he)
  exact surrounding_petals F inj cc collar.2.1 (fun i ↦ by change G.Adj (w i) (X i); simpa using (Xw i).symm)
    XY (fun i ↦ (ZY i).symm) Zw

private lemma unique_heptagon_edge {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x=3) (rot : ∀ c : Seven G, RotatesSeven c)
    (unique : ∀ c d : Seven G, c 0=d 0 → c 1=d 1 → c 2=d 2 → c=d)
    (col : ∀ c : Seven G, ∃ w, CollarSeven c w) (h32 : ¬cycleGraph 32 ⊑ G)
    (c d : Seven G) (h₀ : c 0=d 0) (h₁ : c 1=d 1) : c=d := by
  by_cases h₂ : c 2=d 2
  · exact unique c d h₀ h₁ h₂
  by_cases h₆ : c 6=d 6
  · exact unbase c d 6 (unique _ _ h₆ h₀ h₁)
  obtain ⟨w,collar⟩ := col c
  have h21 : G.Adj (c 1) (d 2) := h₁.symm ▸ d.toHom.map_rel' (by decide : (cycleGraph 7).Adj 1 2)
  have h60 : G.Adj (c 0) (d 6) := h₀.symm ▸ d.toHom.map_rel' (by decide : (cycleGraph 7).Adj 0 6)
  have hw₂ : d 2=w 1 := by
    rcases collar_neighbors deg c w collar.1 collar.2.1 1 _ h21 with h|h|h
    · change d 2=c 0 at h
      exact (d.injective.ne (by decide : (2 : Fin 7) ≠ 0) (h.trans h₀)).elim
    · exact (h₂ h.symm).elim
    · exact h
  have hw₆ : d 6=w 0 := by
    rcases collar_neighbors deg c w collar.1 collar.2.1 0 _ h60 with h|h|h
    · exact (h₆ h.symm).elim
    · change d 6=c 1 at h
      exact (d.injective.ne (by decide : (6 : Fin 7) ≠ 1) (h.trans h₁)).elim
    · exact h
  exact (h32 (oneEdgePetals deg unique c (rebase d 6 false) w collar (rot c) hw₆ h₀.symm h₁.symm hw₂)).elim

private lemma unique_regions {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x=3) (col : ∀ c : Seven G, ∃ w, CollarSeven c w)
    (unique : ∀ c d : Seven G, c 0=d 0 → c 1=d 1 → c=d) : FixedSeven G := by
  intro c d i j meet
  let C := rebase c i false
  let D := rebase d j false
  have h0 : C 0=D 0 := by simpa [C,D,rebase_at] using meet
  have align (a b : Bool) (h1 : rebase C 0 a 1 = rebase D 0 b 1) : Set.range c = Set.range d := by
    have h0' : rebase C 0 a 0 = rebase D 0 b 0 := by cases a <;> cases b <;> exact h0
    have e := congrArg (fun x : Seven G ↦ Set.range x) (unique _ _ h0' h1)
    calc
      Set.range c = Set.range C := (rebase_range c i false).symm
      _ = Set.range (rebase C 0 a) := (rebase_range C 0 a).symm
      _ = Set.range (rebase D 0 b) := e
      _ = Set.range D := rebase_range D 0 b
      _ = Set.range d := rebase_range d j false
  obtain ⟨w,collar⟩ := col C
  have A : G.Adj (C 0) (D 1) := h0.symm ▸ D.toHom.map_rel' (by decide : (cycleGraph 7).Adj 0 1)
  have B : G.Adj (C 0) (D 6) := h0.symm ▸ D.toHom.map_rel' (by decide : (cycleGraph 7).Adj 0 6)
  rcases collar_neighbors deg C w collar.1 collar.2.1 0 _ A with h|h|hw
  · exact align true false h.symm
  · exact align false false h.symm
  rcases collar_neighbors deg C w collar.1 collar.2.1 0 _ B with h|h|h
  · exact align true true h.symm
  · exact align false true h.symm
  · exact (D.injective.ne (by decide : (1 : Fin 7) ≠ 6) (hw.trans h.symm)).elim

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1.H1 := by
  intro V G _ _ _conn _bridge deg vt _nb tf n4 n5 n6 c7 n8 n16 cover collar shared _even _lb _pow _prime _invol
  by_contra! avoid
  have noPower (k : ℕ) (hk : 2 ≤ k) : ¬cycleGraph (2^k) ⊑ G := fun ⟨c⟩ ↦ (avoid k hk).false c
  have col : ∀ c : Seven G, ∃ w, CollarSeven c w := collar
  have three := threeEdges_unique tf n4 n6 shared
  have rot := eachRotates deg vt three
  have two := unique_two deg rot three col n8 n16
  have one := unique_heptagon_edge deg rot two col (noPower 5 (by decide))
  have fix := unique_regions deg col one
  have ext : ∀ (c : Seven G) i, ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
    intro c i
    obtain ⟨w,hdis,hw,_⟩ := collar c
    exact ⟨w i,hw i,fun ⟨j,hj⟩ ↦ hdis j i hj⟩
  have girth : ∀ n : ℕ, 3 ≤ n → n ≤ 6 → ¬cycleGraph n ⊑ G := by
    intro n lo hi
    interval_cases n
    · rintro ⟨c⟩
      exact tf (c 0) (c 1) (c 2) (c.toHom.map_rel' (by decide)) (c.toHom.map_rel' (by decide))
        (c.toHom.map_rel' (by decide))
    all_goals assumption
  obtain ⟨f,adj,outside,uniq,inv⟩ := exterior_matching deg fix cover ext
  have comm (g : G ≃g G) (v : V) : f (g v) = g (f v) := by
    apply uniq _ _ (g.map_rel_iff.mpr (adj v))
    rw [home_map fix cover,home_map fix cover]
    exact (Set.image_injective.mpr g.injective).ne (outside v)
  have forbidden (n : ℕ) (h : n=4 ∨ n=5 ∨ n=6 ∨ n=8) : ¬cycleGraph n ⊑ G := by
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have sep := noParallelSeven fix cover f adj outside inv forbidden
  exact sevenWorld_impossible ⟨fix,cover,f,adj,outside,inv,comm,rot,sep,girth,noPower⟩ c7.some
