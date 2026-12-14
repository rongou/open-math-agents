import OMAStatements.S_arxiv_2503_10504

/-!
# Eight common transversals and a short odd walk test

Credit: @Deldor14. Statement by @petepp2, Bright–Keita–Stevens
(arXiv:2503.10504). See also the transversal partition approach in
aist-three-mols-order-10.R1 and desk note 826915 by @cappuch.
The short odd walk bound is a finite case of the minimum degree versus
odd girth argument of Andrásfai, Erdős and Sós.

Use coordinates for row, column and the symbols of two orthogonal squares.
Eight mutually disjoint common transversals leave twenty cells. Each cell has
a remaining neighbour in each of its four coordinate classes. No two such
neighbours coincide. Thus the absence of odd closed walks of length at most
nine already guarantees a partition into the two missing transversals.
-/

namespace OMA.R_arxiv_2503_10504_R1
open SimpleGraph OMA.S_arxiv_2503_10504

private theorem latin_of_sep (f : Fin 10 × Fin 10 → Fin 10)
    (sep : ∀ x y, x.1 = y.1 ∨ x.2 = y.2 → f x = f y → x = y) :
    IsLatin (fun i j => f (i,j)) := by
  constructor
  · intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    exact fun j k h => congrArg Prod.snd (sep (i,j) (i,k) (.inl rfl) h)
  · intro j
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    exact fun i k h => congrArg Prod.fst (sep (i,j) (k,j) (.inr rfl) h)

private theorem flip_orth {A B : Fin 10 → Fin 10 → Fin 10} (h : Orth A B) : Orth B A := by
  intro x y he
  exact h (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

private theorem residual_mate
    (C : Fin 4 → Fin 10 × Fin 10 → Fin 10)
    (pair : ∀ i j, i ≠ j → Function.Bijective (fun x => (C i x,C j x)))
    (R : Finset (Fin 10 × Fin 10)) (q : Fin 10 × Fin 10 → Fin 8)
    (sep : ∀ x ∉ R, ∀ y ∉ R, ∀ i, C i x = C i y → q x = q y → x = y)
    (x : R) (i : Fin 4) : ∃ y : R, x ≠ y ∧ C i x.val = C i y.val := by
  classical
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice
    (fun z : Fin 10 => (pair i j hj.symm).surjective (C i x.val,z))
  have fst (z) : C i (f z) = C i x.val := congrArg Prod.fst (hf z)
  have inj : Function.Injective f := by
    intro a b e
    have H := (hf a).symm.trans ((congrArg (fun y => (C i y,C j y)) e).trans (hf b))
    exact congrArg Prod.snd H
  let col := fun z => if f z ∈ R then none else some (q (f z))
  obtain ⟨a,b,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
  have n : f a ≠ f b := fun e => ne (inj e)
  by_cases ha : f a ∈ R <;> by_cases hb : f b ∈ R
  · by_cases ea : x.val = f a
    · exact ⟨⟨f b,hb⟩,fun e => n (ea.symm.trans (congrArg Subtype.val e)),(fst b).symm⟩
    · exact ⟨⟨f a,ha⟩,fun e => ea (congrArg Subtype.val e),(fst a).symm⟩
  · simp [col,ha,hb] at h
  · simp [col,ha,hb] at h
  · exact (n (sep _ ha _ hb i ((fst a).trans (fst b).symm) (by simpa [col,ha,hb] using h))).elim

/-- In a graph of this size and minimum degree, a local test suffices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 20 →
    (∀ x, ∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, G.Adj x (f i)) →
    (∀ x (w : G.Walk x x), w.length ≤ 9 → Even w.length) → G.Colorable 2

/-- Search for a pair and an eight-color partial common transversal partition.
Only walks of bounded length in the residual conflict graph need be tested. -/
def H2 : Prop :=
  ∃ (C : Fin 4 → Fin 10 × Fin 10 → Fin 10)
    (R : Finset (Fin 10 × Fin 10)) (q : Fin 10 × Fin 10 → Fin 8),
    C 0 = Prod.fst ∧ C 1 = Prod.snd ∧
    (∀ i j, i ≠ j → Function.Bijective (fun x => (C i x,C j x))) ∧
    R.card = 20 ∧
    (∀ x ∉ R, ∀ y ∉ R, ∀ i, C i x = C i y → q x = q y → x = y) ∧
    let G := fromRel (fun x y : R => ∃ i, C i x.val = C i y.val)
    ∀ x (w : G.Walk x x), w.length ≤ 9 → Even w.length

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_10504.main := by
  classical
  rintro test ⟨C,R,q,h0,h1,pair,size,sep,short⟩
  let G := fromRel (fun x y : R => ∃ i, C i x.val = C i y.val)
  have degree : ∀ x, ∃ f : Fin 4 → R, Function.Injective f ∧ ∀ i, G.Adj x (f i) := by
    intro x
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (residual_mate C pair R q sep x)
    refine ⟨f,?_,fun i => (fromRel_adj _ _ _).mpr ⟨(hf i).1,.inl ⟨i,(hf i).2⟩⟩⟩
    intro i j e
    by_contra ne
    apply (hf i).1
    apply Subtype.ext
    apply (pair i j ne).injective
    exact Prod.ext (hf i).2 (by rw [e]; exact (hf j).2)
  obtain ⟨c⟩ := test R G (by simp [size]) degree short
  let enc := Fintype.equivFinOfCardEq (α := Fin 8 ⊕ Fin 2) (n := 10) (by simp)
  let F := fun x => enc (if h : x ∈ R then Sum.inr (c ⟨x,h⟩) else Sum.inl (q x))
  have good (x y) (i : Fin 4) (e : C i x = C i y) (he : F x = F y) : x = y := by
    have h := enc.injective he
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · by_contra ne
      have adj : G.Adj ⟨x,hx⟩ ⟨y,hy⟩ := (fromRel_adj _ _ _).mpr
        ⟨fun hxy => ne (congrArg Subtype.val hxy),.inl ⟨i,e⟩⟩
      exact c.valid adj (by simpa [hx,hy] using h)
    · simp [hx,hy] at h
    · simp [hx,hy] at h
    · exact sep x hx y hy i e (by simpa [hx,hy] using h)
  have rowcol (x y : Fin 10 × Fin 10) (e : x.1 = y.1 ∨ x.2 = y.2) :
      ∃ i : Fin 4, i < 2 ∧ C i x = C i y := by
    rcases e with e | e
    · exact ⟨0,by decide,by simpa [h0] using e⟩
    · exact ⟨1,by decide,by simpa [h1] using e⟩
  let L := fun i : Fin 4 => fun x y => C i (x,y)
  let M := fun x y => F (x,y)
  have lat (i : Fin 4) (hi : 2 ≤ i) : IsLatin (L i) := by
    apply latin_of_sep (C i)
    intro x y e eq
    obtain ⟨j,hj,h⟩ := rowcol x y e
    exact (pair j i (by omega)).injective (Prod.ext h eq)
  have latM : IsLatin M := by
    apply latin_of_sep F
    intro x y e eq
    obtain ⟨i,_,h⟩ := rowcol x y e
    exact good x y i h eq
  have ab : Orth (L 2) (L 3) := (pair 2 3 (by decide)).injective
  have third (i : Fin 4) : Orth (L i) M := by
    intro x y eq
    exact good x y i (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨![L 2,L 3,M],?_,?_⟩
  · intro i
    fin_cases i
    · exact lat 2 le_rfl
    · exact lat 3 (by decide)
    · exact latM
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact third 2
    · exact flip_orth ab
    · exact (ne rfl).elim
    · exact third 3
    · exact flip_orth (third 2)
    · exact flip_orth (third 3)
    · exact (ne rfl).elim

end OMA.R_arxiv_2503_10504_R1
