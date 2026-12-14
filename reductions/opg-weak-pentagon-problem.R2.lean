import OMAStatements.S_opg_weak_pentagon_problem

/-!
# Weak pentagon problem via independent three-edge matching cuts

Credit: @Deldor14. Statement by @ishaanzee, conjecture of R. Šámal.
See DeVos and Šámal, arXiv:math/0602580, for the Clebsch and cut formulations.
This formalizes the cubic gluing consequence of @Deldor14's desk note #1088209
by a direct three-pair argument. It does not use a catalogue of interfaces.

Cap each side of an independent matching cut by one new vertex. The two
smaller witnesses may be prescribed independently. A coordinate permutation
and a translation by a fixed binary word suffice to join them. No girth
split or external coloring theorem is required for the gluing argument.
-/

open SimpleGraph
namespace OMA.R_opg_weak_pentagon_problem_R2

private theorem align (a b : Fin 3 → Fin 5) :
    ∃ π : Equiv.Perm (Fin 5), ∃ k : Fin 5, ∀ i : Fin 3,
      a i = k ∨ π (b i) = k ∨ a i = π (b i) := by
  by_cases ha : a 1 = a 2
  · refine ⟨Equiv.swap (b 0) (a 0),a 1,?_⟩
    intro i
    fin_cases i <;> simp [ha]
  by_cases hb : b 1 = b 2
  · refine ⟨Equiv.swap (b 2) (a 0),a 0,?_⟩
    intro i
    fin_cases i <;> simp [hb]
  let e := Equiv.swap (b 1) (a 1)
  have he : e (b 1) = a 1 := Equiv.swap_apply_left _ _
  have ne : a 1 ≠ e (b 2) := by
    intro h
    exact hb (e.injective (he.trans h))
  refine ⟨e.trans (Equiv.swap (e (b 2)) (a 2)),a 0,?_⟩
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by
      change a 1 = Equiv.swap (e (b 2)) (a 2) (e (b 1))
      rw [he,Equiv.swap_apply_of_ne_of_ne ne ha]))
  · exact Or.inr (Or.inr (Equiv.swap_apply_left _ _).symm)

private theorem compareBits (u v z : Bool) :
    decide (u = z) = decide (v = z) ↔ u = v := by
  cases u <;> cases v <;> cases z <;> decide

private theorem twist (a b k : Fin 5) (h : a = k ∨ b = k ∨ a = b) :
    ∃ r : Fin 5, ∀ j : Fin 5,
      decide (j = a) = (if j = k then decide (j = b) else !decide (j = b)) ↔ j = r := by
  rcases h with rfl|rfl|rfl
  · refine ⟨b,fun j => ?_⟩
    by_cases h : j = a <;> by_cases u : j = b <;> simp [h,u]
  · refine ⟨a,fun j => ?_⟩
    by_cases h : j = b <;> by_cases u : j = a <;> simp [h,u]
  · refine ⟨k,fun j => ?_⟩
    by_cases h : j = a <;> by_cases u : j = k <;> simp [h,u]

private theorem glue {V : Type} (G : SimpleGraph V) (S : Set V) (p q : Fin 3 → V)
    (hp : ∀ i, p i ∈ S) (hq : ∀ i, q i ∉ S)
    (cut : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)
    (f g : V → Fin 5 → Bool) (z w : Fin 5 → Bool)
    (hf : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ k, ∀ j, f x j = f y j ↔ j = k)
    (hg : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → ∃ k, ∀ j, g x j = g y j ↔ j = k)
    (fp : ∀ i, ∃ k, ∀ j, f (p i) j = z j ↔ j = k)
    (gq : ∀ i, ∃ k, ∀ j, g (q i) j = w j ↔ j = k) :
    ∃ h : V → Fin 5 → Bool, ∀ x y, G.Adj x y → ∃ k, ∀ j, h x j = h y j ↔ j = k := by
  classical
  choose a ha using fp
  choose b hb using gq
  obtain ⟨π,k,ok⟩ := align a b
  let L := fun x j => decide (f x j = z j)
  let R := fun y j => decide (g y (π.symm j) = w (π.symm j))
  let h := fun x j => if x ∈ S then L x j else if j = k then R x j else !(R x j)
  have joined (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (e : G.Adj x y) :
      ∃ r, ∀ j, h x j = h y j ↔ j = r := by
    obtain ⟨i,rfl,rfl⟩ := (cut x hx y hy).mp e
    obtain ⟨r,hr⟩ := twist _ _ _ (ok i)
    refine ⟨r,fun j => ?_⟩
    have eq : π.symm j = b i ↔ j = π (b i) := π.symm_apply_eq
    simpa only [h,if_pos (hp i),if_neg (hq i),L,R,ha i,hb i,eq] using hr j
  refine ⟨h,?_⟩
  intro x y he
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · obtain ⟨r,hr⟩ := hf x hx y hy he
      refine ⟨r,fun j => ?_⟩
      simp only [h,if_pos hx,if_pos hy,L,compareBits,hr]
    · exact joined _ hx _ hy he
  · by_cases hy : y ∈ S
    · obtain ⟨r,hr⟩ := joined _ hy _ hx he.symm
      exact ⟨r,fun j => (eq_comm.trans (hr j))⟩
    · obtain ⟨r,hr⟩ := hg x hx y hy he
      refine ⟨π r,fun j => ?_⟩
      have eq : π.symm j = r ↔ j = π r := π.symm_apply_eq
      by_cases hj : j = k
      · simp only [h,if_neg hx,if_neg hy,if_pos hj,R,compareBits,hr,eq]
      · have flip : ∀ u v : Bool, (!u) = (!v) ↔ u = v := by decide
        simp only [h,if_neg hx,if_neg hy,if_neg hj,flip,R,compareBits,hr,eq]

/-- Each side admits a smaller cubic triangle-free cap. Only the internal
edges and the three incidences at the new common neighbor are needed. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 →
    ∀ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p → Function.Injective q →
      (∀ i, p i ∈ S) → (∀ i, q i ∉ S) →
      (∀ i j, ¬ G.Adj (p i) (p j)) →
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i) →
      ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
        Fintype.card W < Fintype.card V ∧ J.IsRegularOfDegree 3 ∧ J.CliqueFree 3 ∧
        ∃ (f : V → W) (z : W), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → J.Adj (f x) (f y)) ∧
          ∀ i, J.Adj (f (p i)) z

/-- The irreducible case. Five bits with one agreement per edge describe
the binary model of the Clebsch graph on each parity class. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 →
    (¬ ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)) →
      ∃ f : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
        ∃ k : Fin 5, ∀ j, f x j = f y j ↔ j = k

theorem labelAll (cap : H1) (core : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsRegularOfDegree 3 → G.CliqueFree 3 →
      ∃ h : V → Fin 5 → Bool, ∀ x y, G.Adj x y → ∃ k, ∀ j, h x j = h y j ↔ j = k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ size reg tri
    by_cases split : ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)
    · obtain ⟨S,p,q,ip,iq,hp,hq,ap,aq,cut⟩ := split
      obtain ⟨W,fw,J,dj,sw,rj,tj,f,z,inside,left⟩ :=
        cap V G reg tri S p q ip iq hp hq ap cut
      obtain ⟨U,fu,K,dk,su,rk,tk,g,w,outside,right⟩ :=
        cap V G reg tri Sᶜ q p iq ip hq (fun i h => h (hp i)) aq (by
          intro y hy x hx
          have hx' : x ∈ S := by simpa using hx
          rw [adj_comm,cut _ hx' _ hy]
          simp only [and_comm])
      obtain ⟨a,ha⟩ := ih _ (sw.trans_eq size) W J rfl rj tj
      obtain ⟨b,hb⟩ := ih _ (su.trans_eq size) U K rfl rk tk
      exact glue G S p q hp hq cut (a ∘ f) (b ∘ g) (a z) (b w)
        (fun x hx y hy e => ha _ _ (inside _ hx _ hy e))
        (fun x hx y hy e => hb _ _ (outside _ hx _ hy e))
        (fun i => ha _ _ (left i)) (fun i => hb _ _ (right i))
    · exact core V G reg tri split

theorem main : H1 → H2 → type_of% @OMA.S_opg_weak_pentagon_problem.main := by
  classical
  intro cap core V _ G _ reg tri
  obtain ⟨f,hf⟩ := labelAll cap core _ V G rfl reg tri
  let agree (j : Fin 5) : Sym2 V → Prop :=
    Sym2.lift ⟨fun x y => f x j = f y j,fun _ _ => propext eq_comm⟩
  let c (e : Sym2 V) : Fin 5 := if h : ∃ k, ∀ j, agree j e ↔ j = k then h.choose else 0
  refine ⟨c,fun i => ⟨Coloring.mk (fun v => if f v i then 1 else 0) ?_⟩⟩
  intro x y he
  obtain ⟨adj,ne⟩ := deleteEdges_adj.mp he
  have good : ∃ k, ∀ j, agree j s(x,y) ↔ j = k := by
    simpa only [agree,Sym2.lift_mk] using hf _ _ adj
  have diff : f x i ≠ f y i := by
    intro same
    have e : agree i s(x,y) := by simpa only [agree,Sym2.lift_mk] using same
    apply ne
    change c s(x,y) = i
    rw [show c s(x,y) = good.choose by simp only [c,dif_pos good]]
    exact ((good.choose_spec i).mp e).symm
  revert diff
  cases f x i <;> cases f y i <;> decide

end OMA.R_opg_weak_pentagon_problem_R2
