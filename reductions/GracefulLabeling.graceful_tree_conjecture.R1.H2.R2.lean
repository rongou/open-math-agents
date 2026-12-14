import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1

/-!
Credit: @Ajaypal260. The parent compression reduction is by @ysanatomic.
The even-core viewpoint comes from the Gemini team’s twin-leaf corona equivalence.

Rotate an unused position h to the end of the label interval 0,...,q.
An edge crossing h changes width from d to q+1-d. Other widths stay fixed.
This separates arranging complementary crossing widths at a hole from
repairing a single missing width whose complement occurs twice.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2

open SimpleGraph

/-- Arrange a one-hole labeling so every crossing width except possibly b
has a complementary crossing width. The unused position may be an endpoint. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    let q := T.edgeFinset.card + 1
    let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
      ∀ d ∈ Finset.Icc 1 (q-1), ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d
    (∃ f, near f) →
    ∃ f h b, near f ∧ h ≤ q ∧ (∀ x, f x ≠ h) ∧
      let crosses (d : ℕ) := ∃ x y, T.Adj x y ∧ f x < h ∧ h < f y ∧ f y - f x = d
      ∀ d ∈ Finset.Icc 1 (q-1), d ≠ b → crosses d → crosses (q+1-d)

/-- Repair a missing width b when two distinct edges have width m+2-b.
All other required widths already occur on a labeling of span at most m. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    let m := T.edgeFinset.card
    ∀ b ∈ Finset.Icc 1 m, ∀ f : V → ℕ, Function.Injective f → (∀ x, f x ≤ m) →
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) →
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) →
      (∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = m+2-b ∧ Nat.dist (f u) (f v) = m+2-b) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1.H2 := by
  intro arrange repair V _ _ T _ ht u v _ _ q hw
  obtain ⟨F, hi, hb, hu, hv, hc⟩ := hw
  have orig : ∀ d ∈ Finset.Icc 1 (q-1), ∃ x y, T.Adj x y ∧ Nat.dist (F x) (F y) = d := by
    intro d hd
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hd
    obtain ⟨x,y,hxy,hw⟩ := hc d (Finset.mem_Icc.mpr ⟨hl,by omega⟩)
    rcases hxy with h | h
    · exact ⟨x,y,h,hw⟩
    · have hpos : 0 < q := Nat.succ_pos _
      obtain ⟨he,_⟩ := (edge_adj ..).mp h
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hu,hv,Nat.dist] at hw <;> omega
  obtain ⟨f,h,b,⟨hfi,hfb,cover⟩,hh,hole_unused,balanced⟩ := arrange T ht ⟨F,hi,hb,orig⟩
  let g (x : V) := if f x < h then f x + q - h else f x - h - 1
  have gi : Function.Injective g := by
    intro x y he
    apply hfi
    have := hfb x
    have := hfb y
    have := hole_unused x
    have := hole_unused y
    dsimp [g] at he
    split_ifs at he <;> omega
  have gb (x : V) : g x ≤ q-1 := by
    have := hfb x
    have := hole_unused x
    dsimp [g]; split <;> omega
  have ordered (d : ℕ) (hd : d ∈ Finset.Icc 1 (q-1)) :
      ∃ x y, T.Adj x y ∧ f x < f y ∧ f y - f x = d := by
    obtain ⟨x,y,e,w⟩ := cover d hd
    have := (Finset.mem_Icc.mp hd).1
    dsimp [Nat.dist] at w
    by_cases hxy : f x < f y
    · exact ⟨x,y,e,hxy,by omega⟩
    · exact ⟨y,x,e.symm,by omega,by omega⟩
  have rotate (x y : V) (hlt : f x < f y) :
      Nat.dist (g x) (g y) = if f x < h ∧ h < f y then q+1-(f y-f x) else f y-f x := by
    have := hfb y
    have := hole_unused y
    have := hole_unused x
    dsimp [g,Nat.dist]
    split_ifs <;> omega
  let hit (d : ℕ) := ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d
  have rest (d : ℕ) (hd : d ∈ Finset.Icc 1 (q-1)) (hne : d ≠ b) : hit d := by
    obtain ⟨x,y,e,lt,w⟩ := ordered d hd
    by_cases c : f x < h ∧ h < f y
    · obtain ⟨z,t,et,hz,ht',ww⟩ := balanced d hd hne ⟨x,y,e,c.1,c.2,w⟩
      refine ⟨z,t,et,?_⟩
      rw [rotate z t (by omega), if_pos ⟨hz,ht'⟩, ww]
      have := (Finset.mem_Icc.mp hd).2
      omega
    · exact ⟨x,y,e,by rw [rotate x y lt, if_neg c,w]⟩
  by_cases full : ∀ d ∈ Finset.Icc 1 (q-1), hit d
  · exact ⟨g,gi,gb,full⟩
  push Not at full
  obtain ⟨d,hd,miss⟩ := full
  have eq : d = b := by by_contra ne; exact miss (rest d hd ne)
  subst b
  obtain ⟨x,y,e,lt,w⟩ := ordered d hd
  have c : f x < h ∧ h < f y := by
    by_contra nc
    exact miss ⟨x,y,e,by rw [rotate x y lt,if_neg nc,w]⟩
  have wx : Nat.dist (g x) (g y) = q+1-d := by rw [rotate x y lt,if_pos c,w]
  have hd' := Finset.mem_Icc.mp hd
  have comp : q+1-d ∈ Finset.Icc 1 (q-1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨z,t,et,lt',w'⟩ := ordered _ comp
  have nc : ¬ (f z < h ∧ h < f t) := by
    intro cross
    apply miss
    exact ⟨z,t,et,by rw [rotate z t lt',if_pos cross,w']; omega⟩
  have wt : Nat.dist (g z) (g t) = q+1-d := by rw [rotate z t lt',if_neg nc,w']
  have diff : s(x,y) ≠ s(z,t) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nc c
    · omega
  exact repair T ht d hd g gi gb rest miss ⟨x,y,z,t,e,et,diff,wx,wt⟩

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2
