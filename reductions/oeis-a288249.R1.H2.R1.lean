import OMAReductions.R_oeis_a288249_R1

-- Credit: @Deldor14
-- Seed and wedge invariant: @minimumnz, PR #129111 and note #550226.
-- Coordinates for orders 23 and 24: Tom Sirgedas, https://pastebin.com/v6k6vSv8
namespace OMA.R_oeis_a288249_R1_H2_R1
open OMA.S_oeis_a288249 Relation

/-- Construct the final polygon with the indicated boundary arcs and a signed
area lower bound. This step requires no choice or ordering of cuts. -/
def H1 : Prop :=
  ∀ n : ℕ, 25 ≤ n →
    let k : ℤ := n
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let w (s t : ℤ × ℤ) := s.1*t.2-t.1*s.2
    let arc (s t : ℤ × ℤ) (m : List (ℤ × ℤ)) := (s::m).zip (m++[t])
    ∃ (x y : ℕ → ℕ) (u v : List (ℤ × ℤ)), Valid n x y ∧
      (∀ r ∈ u, 0 < w a b-w a r-w r b) ∧ (∀ r ∈ v, 0 < w b c-w b r-w r c) ∧
      let p (i : ℕ) : ℤ × ℤ := (x i,y i)
      let E := (List.range n).map fun i => (p i,p ((i+1)%n))
      E = arc a b u ++ arc b c v ++ [(c,d),(d,e),(e,f),(f,g),(g,a)] ∧
      2*k^2-9*(k-1) ≤ (E.map (fun h => w h.1 h.2)).sum

/-- The triangulation step is independent of optimality. A consecutive
boundary arc lying strictly to the left of its closing chord can be obtained
from the chord by removing triangles of positive area. No sharp bound on
an individual triangle is assumed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x y : ℕ → ℕ), Valid n x y →
    let p (i : ℕ) : ℤ × ℤ := (x i,y i)
    let E := (List.range n).map fun i => (p i,p ((i+1)%n))
    let w (s t : ℤ × ℤ) := s.1*t.2-t.1*s.2
    ∀ (a b : ℤ × ℤ) (m : List (ℤ × ℤ)), a ≠ b →
      (∀ r ∈ m, 0 < w a b-w a r-w r b) →
      let arc := (a::m).zip (m++[b])
      (∃ pre post, E=pre++arc++post) →
      ReflTransGen (fun l l' => ∃ pre post s t r, l=pre++[(s,t)]++post ∧
        l'=pre++[(s,r),(r,t)]++post ∧ 0 < w s t-w s r-w r t) [(a,b)] arc

/-- Positive integral losses are all exactly one when the total loss does
not exceed the number of inserted vertices. -/
lemma upgrade {V : Type} (w : V → V → ℤ) (L E : List (V × V)) :
    let cut (test : ℤ → Prop) (l l' : List (V × V)) :=
      ∃ pre post s t r, l=pre++[(s,t)]++post ∧
        l'=pre++[(s,r),(r,t)]++post ∧ test (w s t-w s r-w r t)
    let score (l : List (V × V)) := (l.map (fun h => w h.1 h.2)).sum+(l.length:ℤ)
    ReflTransGen (cut (0 < ·)) L E → score L ≤ score E →
      ReflTransGen (cut (· = 1)) L E := by
  intro cut score chain
  suffices score E ≤ score L ∧ (score L ≤ score E → ReflTransGen (cut (· = 1)) L E) from this.2
  induction chain with
  | refl => exact ⟨le_rfl,fun _ => .refl⟩
  | @tail M T h step ih =>
    obtain ⟨pre,post,a,b,r,hm,ht,positive⟩ := step
    have eqscore : score M-score T = w a b-w a r-w r b-1 := by
      simp [score,hm,ht]
      omega
    constructor
    · omega
    · intro lb
      refine .tail (ih.2 (by omega)) ⟨pre,post,a,b,r,hm,ht,?_⟩
      omega

lemma extend_cuts {V : Type} (w : V → V → ℤ) (pre post L E : List (V × V)) :
    let cut (l l' : List (V × V)) := ∃ left right s t r, l=left++[(s,t)]++right ∧
      l'=left++[(s,r),(r,t)]++right ∧ 0 < w s t-w s r-w r t
    ReflTransGen cut L E → ReflTransGen cut (pre++L++post) (pre++E++post) := by
  intro cut chain
  induction chain with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨left,right,s,t,r,rfl,rfl,det⟩ := step
    exact .tail ih ⟨pre++left,right++post,s,t,r,by simp,by simp,det⟩

/-- None of the five outer edges can accept a unit cut whose new coordinates
are still unused. The split diagonal has even determinant; the four other
edges cut off strictly more than one unit. -/
lemma outer_edges {k u v : ℤ} (hk : 23 ≤ k) (xu : 5 ≤ u) (yu : u ≤ k-3)
    (xv : 5 ≤ v) (yv : v ≤ k-3) :
    let a : ℤ × ℤ := (2,3)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let w (s t : ℤ × ℤ) := s.1*t.2-t.1*s.2
    ∀ h ∈ [(c,d),(d,e),(e,f),(f,g),(g,a)], w h.1 h.2-w h.1 (u,v)-w (u,v) h.2 ≠ 1 := by
  dsimp
  intro h hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> dsimp
  · nlinarith [mul_nonneg (show 0≤k-4 by omega) (show 0≤v-3 by omega)]
  · nlinarith [mul_nonneg (show 0≤k-3 by omega) (show 0≤k-2-u by omega)]
  · intro h; nlinarith
  · nlinarith [mul_nonneg (show 0≤k-3 by omega) (show 0≤k-2-v by omega)]
  · nlinarith [mul_nonneg (show 0≤k-4 by omega) (show 0≤u-3 by omega)]

lemma bij_checks (n : ℕ) (x : ℕ → ℕ)
    (h : (Finset.range n).image x = Finset.Icc 1 n) :
    Set.BijOn x (Set.Iio n) (Set.Icc 1 n) := by
  have hh := (Finset.image_eq_iff_bijOn_of_card (f:=x) (s:=Finset.range n)
    (t:=Finset.Icc 1 n) (by simp)).mp h
  simpa using hh

lemma fold_cuts {V : Type} (w : V → V → ℤ) (L E : List (V × V)) (ops : List (ℕ × V)) :
    let step (l : List (V × V)) (o : ℕ × V) : Option (List (V × V)) :=
      match l.drop o.1 with
      | [] => none
      | (a,b)::post => if w a b-w a o.2-w o.2 b=1 then
          some (l.take o.1 ++ [(a,o.2),(o.2,b)] ++ post) else none
    ops.foldlM step L = some E →
    ReflTransGen (fun l l' => ∃ pre post a b r, l=pre++[(a,b)]++post ∧
      l'=pre++[(a,r),(r,b)]++post ∧ w a b-w a r-w r b=1) L E := by
  intro step
  let cut (l l' : List (V × V)) := ∃ pre post a b r, l=pre++[(a,b)]++post ∧
      l'=pre++[(a,r),(r,b)]++post ∧ w a b-w a r-w r b=1
  have one {l l' : List (V × V)} {o : ℕ × V} (h : step l o = some l') : cut l l' := by
    cases hx : l.drop o.1 with
    | nil => simp [step,hx] at h
    | cons ab tail =>
      obtain ⟨a,b⟩ := ab
      by_cases good : w a b-w a o.2-w o.2 b=1
      · simp [step,hx,good] at h
        refine ⟨l.take o.1,tail,a,b,o.2,?_,by simpa using h.symm,good⟩
        simpa [hx] using (List.take_append_drop o.1 l).symm
      · simp [step,hx,good] at h
  induction ops generalizing L with
  | nil =>
    intro e
    have h : L=E := by simpa using e
    subst E
    exact .refl
  | cons o more ih =>
    intro h
    rw [List.foldlM_cons] at h
    cases hs : step L o with
    | none => simp [hs] at h
    | some L' => exact (ReflTransGen.single (one hs)).trans (ih L' (by simpa [hs] using h))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
lemma example_23 :
    let w (a b : ℤ × ℤ) := a.1*b.2-b.1*a.2
    let seed : List ((ℤ × ℤ) × (ℤ × ℤ)) := [((2,3),(4,4)),((4,4),(3,2)),((3,2),(22,1)),((22,1),(23,21)),((23,21),(21,23)),((21,23),(1,22)),((1,22),(2,3))]
    ∃ x y : ℕ → ℕ, Valid 23 x y ∧
      let v (i : ℕ) : ℤ × ℤ := (x i,y i)
      Relation.ReflTransGen (fun l l' => ∃ pre post a b r, l=pre++[(a,b)]++post ∧
        l'=pre++[(a,r),(r,b)]++post ∧ w a b-w a r-w r b=1) seed
          ((List.range 23).map fun i => (v i,v ((i+1)%23))) := by
  intro w seed
  let vertices : List (ℕ × ℕ) := [(2,3),(7,6),(12,13),(10,10),(11,11),(8,7),(17,17),(14,15),(18,18),(5,9),(15,16),(20,20),(13,12),(19,19),(9,8),(16,14),(6,5),(4,4),(3,2),(22,1),(23,21),(21,23),(1,22)]
  let x (i : ℕ) := (vertices[i]?.getD (0,0)).1
  let y (i : ℕ) := (vertices[i]?.getD (0,0)).2
  refine ⟨x,y,⟨bij_checks _ _ (by decide +kernel),bij_checks _ _ (by decide +kernel),?_,?_⟩,?_⟩
  · decide +kernel
  · simp only [Nat.forall_lt_iff_fin]
    decide +kernel
  · intro v
    apply fold_cuts w _ _ ([(0,(7,6)),(1,(6,5)),(1,(16,14)),(1,(8,7)),(1,(10,10)),(1,(12,13)),(3,(11,11)),(5,(9,8)),(5,(17,17)),(6,(18,18)),(6,(14,15)),(8,(19,19)),(8,(15,16)),(8,(5,9)),(10,(20,20)),(11,(13,12))] : List (ℕ × (ℤ × ℤ)))
    decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
lemma example_24 :
    let w (a b : ℤ × ℤ) := a.1*b.2-b.1*a.2
    let seed : List ((ℤ × ℤ) × (ℤ × ℤ)) := [((2,3),(4,4)),((4,4),(3,2)),((3,2),(23,1)),((23,1),(24,22)),((24,22),(22,24)),((22,24),(1,23)),((1,23),(2,3))]
    ∃ x y : ℕ → ℕ, Valid 24 x y ∧
      let v (i : ℕ) : ℤ × ℤ := (x i,y i)
      Relation.ReflTransGen (fun l l' => ∃ pre post a b r, l=pre++[(a,b)]++post ∧
        l'=pre++[(a,r),(r,b)]++post ∧ w a b-w a r-w r b=1) seed
          ((List.range 24).map fun i => (v i,v ((i+1)%24))) := by
  intro w seed
  let vertices : List (ℕ × ℕ) := [(2,3),(6,6),(10,11),(15,19),(12,14),(17,21),(8,8),(14,15),(9,9),(21,20),(7,7),(20,18),(19,17),(16,13),(18,16),(13,12),(5,5),(11,10),(4,4),(3,2),(23,1),(24,22),(22,24),(1,23)]
  let x (i : ℕ) := (vertices[i]?.getD (0,0)).1
  let y (i : ℕ) := (vertices[i]?.getD (0,0)).2
  refine ⟨x,y,⟨bij_checks _ _ (by decide +kernel),bij_checks _ _ (by decide +kernel),?_,?_⟩,?_⟩
  · decide +kernel
  · simp only [Nat.forall_lt_iff_fin]
    decide +kernel
  · intro v
    apply fold_cuts w _ _ ([(0,(5,5)),(0,(6,6)),(1,(13,12)),(1,(7,7)),(1,(10,11)),(2,(8,8)),(2,(17,21)),(2,(12,14)),(2,(15,19)),(6,(21,20)),(6,(9,9)),(6,(14,15)),(10,(20,18)),(11,(19,17)),(12,(18,16)),(12,(16,13)),(16,(11,10))] : List (ℕ × (ℤ × ℤ)))
    decide +kernel


theorem main : H1 → H2 → OMA.R_oeis_a288249_R1.H2 := by
  intro build triangulate n size
  by_cases small : n < 25
  · have cases : n=23 ∨ n=24 := by omega
    rcases cases with rfl|rfl
    · exact example_23
    · exact example_24
  intro k a b c d e f g seed
  let w (a b : ℤ × ℤ) := a.1*b.2-b.1*a.2
  obtain ⟨x,y,u,t,ok,left,right,order,bound⟩ := build n (by omega)
  refine ⟨x,y,ok,?_⟩
  intro p E
  let arc (s z : ℤ × ℤ) (m : List (ℤ × ℤ)) := (s::m).zip (m++[z])
  let rim := [(c,d),(d,e),(e,f),(f,g),(g,a)]
  change E = arc a b u ++ arc b c t ++ rim at order
  change 2*k^2-9*(k-1) ≤ (E.map (fun h => w h.1 h.2)).sum at bound
  let positive (l l' : List ((ℤ × ℤ) × (ℤ × ℤ))) := ∃ pre post s z r,
    l=pre++[(s,z)]++post ∧ l'=pre++[(s,r),(r,z)]++post ∧ 0 < w s z-w s r-w r z
  have lu : ReflTransGen positive [(a,b)] (arc a b u) := by
    apply triangulate n x y ok a b u (by decide) left
    exact ⟨[],arc b c t ++ rim,by simpa [List.append_assoc] using order⟩
  have rt : ReflTransGen positive [(b,c)] (arc b c t) := by
    apply triangulate n x y ok b c t (by decide) right
    exact ⟨arc a b u,rim,order⟩
  have first := extend_cuts w [] ([(b,c)]++rim) _ _ lu
  have second := extend_cuts w (arc a b u) rim _ _ rt
  have chain : ReflTransGen positive seed E := by
    rw [order]
    simpa [positive,seed,rim,List.append_assoc] using first.trans (by
      simpa [List.append_assoc] using second)
  apply upgrade w seed E chain
  have lengthE : E.length=n := by simp [E]
  have seedscore : (seed.map (fun h => w h.1 h.2)).sum+(seed.length:ℤ) =
      2*k^2-9*(k-1)+n := by
    simp [seed,a,b,c,d,e,f,g,k,w]
    ring
  dsimp only
  rw [seedscore,lengthE]
  omega

end OMA.R_oeis_a288249_R1_H2_R1
