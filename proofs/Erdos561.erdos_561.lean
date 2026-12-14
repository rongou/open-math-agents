import FormalConjectures.ErdosProblems.«561»

/-!
# Star forests and flexible Ramsey budgets
Positions and diagonals are numbered from zero. Deletion keeps isolated vertices.
-/

noncomputable section
namespace SF561
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {s t a b K : ℕ} {G R : SimpleGraph V}
  {n : Fin s → ℕ} {m : Fin t → ℕ}

abbrev forest (n : Fin s → ℕ) :=
  fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
    u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0))

structure Fan (V : Type) where
  c : V
  l : Finset V

def Fan.uses (f : Fan V) (v : V) := v = f.c ∨ v ∈ f.l

def Good (G : SimpleGraph V) (a : ℕ) (f : Fan V) :=
  a ≤ #f.l ∧ ∀ v ∈ f.l, G.Adj f.c v

def Apart (f g : Fan V) := ∀ v, f.uses v → g.uses v → False

def Pack (G : SimpleGraph V) (n : Fin s → ℕ) :=
  ∃ f : Fin s → Fan V, (∀ i, Good G (n i) (f i)) ∧
    ∀ i j, i ≠ j → Apart (f i) (f j)

lemma Good.realize {f : Fan V} (h : Good G a f) :
    ∃ e : Fin (a+1) ↪ V, (∀ i, f.uses (e i)) ∧
      ∀ i, i ≠ 0 → G.Adj (e 0) (e i) := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin a) ≤ Fintype.card f.l by simpa using h.1)
  let e : Fin (a+1) → V := Fin.cases f.c (fun i ↦ (u i).val)
  have hi : Function.Injective e := by
    intro i j
    refine Fin.cases ?_ (fun x ↦ ?_) i <;> refine Fin.cases ?_ (fun y ↦ ?_) j
    · exact fun _ ↦ rfl
    · exact fun he ↦ ((h.2 _ (u y).property).ne he).elim
    · exact fun he ↦ ((h.2 _ (u x).property).ne he.symm).elim
    · intro he
      exact congrArg Fin.succ (u.injective (Subtype.ext he))
  refine ⟨⟨e, hi⟩, ?_, ?_⟩
  · exact fun i ↦ Fin.cases (.inl rfl) (fun j ↦ .inr (u j).property) i
  · exact fun i ↦ Fin.cases (fun h0 ↦ (h0 rfl).elim) (fun j _ ↦ h.2 _ (u j).property) i

lemma pack_iff : Pack G n ↔ (forest n).IsContained G := by
  constructor
  · rintro ⟨f,hf,hd⟩
    choose e he ha using fun i ↦ (hf i).realize
    let g : (Σ i, Fin (n i + 1)) → V := fun p ↦ e p.1 p.2
    have hin : Function.Injective g := by
      rintro ⟨i,x⟩ ⟨j,y⟩ (h : e i x = e j y)
      by_cases hij : i = j
      · subst j
        rw [(e i).injective h]
      exact (hd i j hij _ (he i x) (h.symm ▸ he j y)).elim
    refine ⟨⟨⟨g, ?_⟩, hin⟩⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨hne,hr⟩
    change (i = j ∧ (x.val = 0 ∨ y.val = 0)) ∨
      (j = i ∧ (y.val = 0 ∨ x.val = 0)) at hr
    obtain rfl : i = j := by tauto
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    change G.Adj (e i x) (e i y)
    rcases show x.val = 0 ∨ y.val = 0 by tauto with h|h
    · have hx : x = 0 := Fin.ext h
      subst x
      exact ha i y (Ne.symm hxy)
    · have hy : y = 0 := Fin.ext h
      subst y
      exact (ha i x hxy).symm
  · rintro ⟨u⟩
    let f : Fin s → Fan V := fun i ↦
      ⟨u ⟨i,0⟩, univ.image (fun j : Fin (n i) ↦ u ⟨i,j.succ⟩)⟩
    have mem (i) (v) (h : (f i).uses v) : ∃ x, u ⟨i,x⟩ = v := by
      rcases h with h|h
      · exact ⟨0,h.symm⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact ⟨j.succ,rfl⟩
    refine ⟨f, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have hi : Function.Injective (fun j : Fin (n i) ↦ u ⟨i,j.succ⟩) := by
        intro x y h
        simpa using u.injective h
      simp [f, card_image_of_injective _ hi]
    · intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact u.toHom.map_rel' ⟨by simp [Ne.symm j.succ_ne_zero], Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · intro i j hij v h k
      obtain ⟨x,hx⟩ := mem i v h
      obtain ⟨y,hy⟩ := mem j v k
      exact hij (congrArg Sigma.fst (u.injective (hx.trans hy.symm)))

def Force (G : SimpleGraph V) (n : Fin s → ℕ) (m : Fin t → ℕ) :=
  ∀ R ≤ G, Pack R n ∨ Pack (G \ R) m

def ell (n : Fin s → ℕ) (m : Fin t → ℕ) (k : ℕ) :=
  ((univ : Finset (Fin s × Fin t)).filter
    (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
      (fun p ↦ n p.1 + m p.2 - 1)

def total (n : Fin s → ℕ) (m : Fin t → ℕ) :=
  ∑ k ∈ Icc 2 (s+t), ell n m k

lemma total_eq : total n m = ∑ r ∈ range (s+t-1), ell n m (2+r) := by
  unfold total
  rw [show Icc 2 (s+t) = Ico 2 (s+t+1) by ext; simp,
    sum_Ico_eq_sum_range, show s+t+1-2 = s+t-1 by omega]

def Prefix (P : Fin s → ℕ → Prop) (i k : ℕ) :=
  i ≤ s ∧ ∃ f : Fin s → ℕ, (∀ x, x.val < i → f x < k ∧ P x (f x)) ∧
    ∀ x y, x.val < i → y.val < i → f x = f y → x = y

lemma Prefix.step {P : Fin s → ℕ → Prop} {i k : ℕ}
    (h : Prefix P i k) (hi : i < s) (hp : P ⟨i,hi⟩ k) : Prefix P (i+1) (k+1) := by
  obtain ⟨_,f,hf,hin⟩ := h
  refine ⟨hi, fun x ↦ if x.val = i then k else f x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    next he => obtain rfl : x = ⟨i,hi⟩ := Fin.ext he; exact ⟨by omega,hp⟩
    next => exact ⟨by have := (hf x (by omega)).1; omega,(hf x (by omega)).2⟩
  · intro x y hx hy
    dsimp only
    split <;> split
    · exact fun _ ↦ Fin.ext (by omega)
    · have := (hf y (by omega)).1
      omega
    · have := (hf x (by omega)).1
      omega
    · exact hin x y (by omega) (by omega)

lemma Prefix.weaken {P : Fin s → ℕ → Prop} {i k : ℕ}
    (h : Prefix P i k) : Prefix P i (k+1) := by
  obtain ⟨hi,f,hf,hin⟩ := h
  exact ⟨hi,f,fun x hx ↦ ⟨Nat.lt_succ_of_lt (hf x hx).1,(hf x hx).2⟩,hin⟩

lemma walk (P : Fin s → ℕ → Prop) (Q : Fin t → ℕ → Prop)
    (step : ∀ i j, P i (i.val+j.val) ∨ Q j (i.val+j.val)) :
    Prefix P s (s+t-1) ∨ Prefix Q t (s+t-1) := by
  have go (k : ℕ) : ∃ i j, Prefix P i k ∧ Prefix Q j k ∧ (i=s ∨ j=t ∨ i+j=k) := by
    induction k with
    | zero =>
      exact ⟨0,0,⟨by omega,fun _ ↦ 0,by simp,by simp⟩,
        ⟨by omega,fun _ ↦ 0,by simp,by simp⟩,by omega⟩
    | succ k ih =>
      obtain ⟨i,j,h,g,e⟩ := ih
      by_cases hd : i=s ∨ j=t
      · exact ⟨i,j,h.weaken,g.weaken,by omega⟩
      have hi := h.1
      have hj := g.1
      obtain rfl : k = i+j := by omega
      rcases step ⟨i,by omega⟩ ⟨j,by omega⟩ with u|u
      · exact ⟨i+1,j,h.step (by omega) u,g.weaken,by omega⟩
      · exact ⟨i,j+1,h.weaken,g.step (by omega) u,by omega⟩
  obtain ⟨i,j,h,g,e⟩ := go (s+t-1)
  have := h.1
  have := g.1
  rcases show i=s ∨ j=t by omega with rfl|rfl
  · exact .inl h
  · exact .inr g


def Slot (z : V → ℕ) (G : SimpleGraph V) (n : Fin s → ℕ) (i : Fin s) (r : ℕ) :=
  ∃ f, Good G (n i) f ∧ ∀ v, f.uses v → z v = r

lemma slot_pack {z : V → ℕ} (h : Prefix (Slot z G n) s K) : Pack G n := by
  obtain ⟨_,g,hg,hi⟩ := h
  choose f hf hz using fun i ↦ (hg i i.isLt).2
  exact ⟨f,hf,fun i j hij v h k ↦
    hij (hi i j i.isLt j.isLt ((hz i v h).symm.trans (hz j v k)))⟩

lemma upper_host (n : Fin s → ℕ) (m : Fin t → ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤ total n m ∧ Force G n m := by
  let k := s+t-1
  let l : Fin k → ℕ := fun r ↦ ell n m (2+r.val)
  let X := Σ r, Fin (l r + 1)
  let N := Fintype.card X
  let e : X ≃ Fin N := Fintype.equivFin X
  let z : Fin N → ℕ := fun x ↦ (e.symm x).1.val
  let c := fun r ↦ e ⟨r,0⟩
  let w := fun r (i : Fin (l r)) ↦ e ⟨r,i.succ⟩
  let G := fromRel (fun x y ↦ ∃ r i, c r = x ∧ w r i = y)
  have hw (r) : Function.Injective (w r) := by
    intro i j h
    exact Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (e.injective h)).2)
  have ha (r i) : G.Adj (c r) (w r i) := by
    refine ⟨fun h ↦ ?_, .inl ⟨r,i,rfl,rfl⟩⟩
    have he := e.injective h
    exact i.succ_ne_zero (eq_of_heq (Sigma.mk.inj he).2).symm
  refine ⟨N,G,?_,?_⟩
  · let g : (Σ r, Fin (l r)) → Sym2 (Fin N) := fun p ↦ s(c p.1, w p.1 p.2)
    have sub : G.edgeSet ⊆ g '' Set.univ := by
      rintro ⟨x,y⟩ h
      rw [mem_edgeSet] at h
      rcases h.2 with ⟨r,i,rfl,rfl⟩|⟨r,i,rfl,rfl⟩
      · exact ⟨⟨r,i⟩,Set.mem_univ _,rfl⟩
      · exact ⟨⟨r,i⟩,Set.mem_univ _,Sym2.eq_swap⟩
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (f := g) (s := Set.univ)).trans ?_)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma, total_eq]
    simp only [Fintype.card_fin]
    exact le_of_eq (Fin.sum_univ_eq_sum_range (fun r ↦ ell n m (2+r)) k)
  intro R _
  suffices ∀ i j, Slot z R n i (i.val+j.val) ∨ Slot z (G \ R) m j (i.val+j.val) from
    (walk _ _ this).imp slot_pack slot_pack
  intro i j
  let r : Fin k := ⟨i.val+j.val,by unfold k; omega⟩
  have bound : n i + m j - 1 ≤ l r := by
    unfold l ell
    apply le_sup (f := fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1) (b := (i,j))
    simp [r]
    omega
  let p := fun x ↦ R.Adj (c r) (w r x)
  have build (H : SimpleGraph (Fin N)) (u : Finset (Fin (l r)))
      (h : ∀ x ∈ u, H.Adj (c r) (w r x)) :
      Good H #u ⟨c r,u.image (w r)⟩ ∧
        ∀ v, (Fan.mk (c r) (u.image (w r))).uses v → z v = i.val+j.val := by
    refine ⟨⟨le_of_eq (card_image_of_injective _ (hw r)).symm,?_⟩,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact h x hx
    · rintro v (rfl|hv)
      · simp [z,c,r]
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      simp [z,w,r]
  by_cases h : n i ≤ #(univ.filter p)
  · obtain ⟨hf,hz⟩ := build R (univ.filter p) (fun _ hx ↦ (mem_filter.mp hx).2)
    exact .inl ⟨_,⟨h.trans hf.1,hf.2⟩,hz⟩
  · obtain ⟨hf,hz⟩ := build (G \ R) (univ.filter fun x ↦ ¬p x)
      (fun x hx ↦ ⟨ha r x,(mem_filter.mp hx).2⟩)
    have he := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ,Fintype.card_fin] at he
    exact .inr ⟨_,⟨le_trans (by omega) hf.1,hf.2⟩,hz⟩

def Sizes (n : Fin s → ℕ) := Antitone n ∧ ∀ i, 1 ≤ n i

lemma Force.swap (h : Force G n m) : Force G m n := by
  intro R hr
  have he : G \ (G \ R) = R := by
    ext x y
    simp only [sdiff_adj]
    have hh : R.Adj x y → G.Adj x y := fun u ↦ hr u
    tauto
  have u := h (G \ R) sdiff_le
  rw [he] at u
  exact u.symm

lemma Pack.mono (h : Pack R n) (hr : R ≤ G) : Pack G n := by
  obtain ⟨f,hf,hd⟩ := h
  exact ⟨f,fun i ↦ ⟨(hf i).1,fun x hx ↦ hr ((hf i).2 x hx)⟩,hd⟩

lemma Pack.tail {n : Fin (s+1) → ℕ} (h : Pack R n) (hn : Sizes n)
    (v : V) (hr : ∀ x y, R.Adj x y → x ≠ v → y ≠ v → G.Adj x y) :
    Pack G (fun i : Fin s ↦ n i.succ) := by
  obtain ⟨f,hf,hd⟩ := h
  obtain ⟨p,hp⟩ : ∃ p, ∀ i, (f i).uses v → i = p := by
    by_cases he : ∃ i, (f i).uses v
    · obtain ⟨p,hp⟩ := he
      exact ⟨p,fun i hi ↦ by_contra fun hn ↦ hd i p hn v hi hp⟩
    exact ⟨0,fun i hi ↦ (he ⟨i,hi⟩).elim⟩
  refine ⟨fun i ↦ f (p.succAbove i),fun i ↦ ?_,fun i j hij ↦
    hd _ _ (fun he ↦ hij (p.succAbove_right_injective he))⟩
  have hh : p.succAbove i ≤ i.succ := by
    rcases lt_or_ge i.castSucc p with h|h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      exact Fin.castSucc_lt_succ.le
    rw [Fin.succAbove_of_le_castSucc _ _ h]
  have hv : ¬(f (p.succAbove i)).uses v := fun u ↦ Fin.succAbove_ne _ _ (hp _ u)
  refine ⟨(hn.1 hh).trans (hf _).1,fun x hx ↦ hr _ _ ((hf _).2 x hx)
    (fun he ↦ hv (.inl he.symm)) (fun he ↦ hv (.inr (he ▸ hx)))⟩

lemma Force.peel {n : Fin (s+1) → ℕ} (h : Force G n m) (hn : Sizes n) (v : V) :
    Force (G.deleteIncidenceSet v) (fun i : Fin s ↦ n i.succ) m := by
  intro R hr
  let B := G.deleteIncidenceSet v \ R
  have hb : B ≤ G := le_trans sdiff_le (G.deleteIncidenceSet_le v)
  rcases h.swap B hb with u|u
  · exact .inr u
  left
  apply u.tail hn v
  intro x y hxy hx hy
  exact by_contra fun hno ↦ hxy.2 ⟨deleteIncidenceSet_adj.mpr ⟨hxy.1,hx,hy⟩,hno⟩

variable [Fintype V]

def D (G : SimpleGraph V) := G.maxDegree

def E (G : SimpleGraph V) := G.edgeSet.ncard

lemma E_del (G : SimpleGraph V) (v : V) :
    E (G.deleteIncidenceSet v) + G.degree v = E G := by
  unfold E
  rw [edgeSet_deleteIncidenceSet, ← G.card_incidenceSet_eq_degree v,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_add_ncard_of_subset (G.incidenceSet_subset v)

lemma Good.le_D {f : Fan V} (h : Good G a f) : a ≤ D G := by
  apply le_trans _ (G.degree_le_maxDegree f.c)
  rw [← card_neighborFinset_eq_degree]
  exact h.1.trans (card_le_card fun x hx ↦ (mem_neighborFinset _ _ _).mpr (h.2 x hx))

lemma Force.bound (h : Force G n m) (hm : Sizes m) (i : Fin s) (j : Fin t) :
    n i ≤ Fintype.card V := by
  rcases h G le_rfl with ⟨f,hf,_⟩|⟨f,hf,_⟩
  · exact (hf i).1.trans (card_le_univ _)
  have hc := (hm.2 j).trans (hf j).1
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact ((hf j).2 x hx).2 ((hf j).2 x hx).1 |>.elim

def Witness (G : SimpleGraph V) (K r d : ℕ) :=
  ∃ (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (i : Fin s) (j : Fin t),
    Sizes n ∧ Sizes m ∧ Force G n m ∧ s+t=K+1 ∧ i.val+j.val=r ∧ n i+m j-1=d

def L (G : SimpleGraph V) (K r : ℕ) :=
  ((range (2 * Fintype.card V + 1)).filter (Witness G K r)).sup id

lemma Witness.le_L {r d : ℕ} (h : Witness G K r d) : d ≤ L G K r := by
  apply le_sup (f := id) (b := d)
  refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
  obtain ⟨s,t,n,m,i,j,hn,hm,h,_,_,rfl⟩ := h
  have := h.bound hm i j
  have := h.swap.bound hn j i
  omega

lemma L_le {r u : ℕ} (h : ∀ d, Witness G K r d → d ≤ u) : L G K r ≤ u :=
  Finset.sup_le fun d hd ↦ h d (mem_filter.mp hd).2

omit [Fintype V] in
lemma Witness.peelLeft {r d : ℕ} (v : V) (hn : Sizes n) (hm : Sizes m)
    (h : Force G n m) (i : Fin s) (j : Fin t) (hi : i.val ≠ 0)
    (hk : s+t=K+2) (he : i.val+j.val=r+1) (hd : n i+m j-1=d) :
    Witness (G.deleteIncidenceSet v) K r d := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 from fun h ↦ hi (congrArg Fin.val h))
    exact ⟨s,t,(fun i ↦ n i.succ),m,x,j,⟨fun _ _ h ↦ hn.1 (Fin.succ_le_succ_iff.mpr h),fun _ ↦ hn.2 _⟩,
      hm,h.peel hn v,by omega,by simp only [Fin.val_succ] at he; omega,hd⟩

lemma L_shift (v : V) (r : ℕ) :
    L G (K+1) (r+1) ≤ L (G.deleteIncidenceSet v) K r := by
  apply L_le
  rintro d ⟨s,t,n,m,i,j,hn,hm,h,hk,he,hd⟩
  by_cases hi : i.val ≠ 0
  · exact (Witness.peelLeft v hn hm h i j hi hk he hd).le_L
  obtain ⟨s',t',n',m',x,y,hx,hy,h',hk',he',hd'⟩ :=
    Witness.peelLeft (K := K) (r := r) (d := d) v hm hn h.swap j i
      (by omega) (by omega) (by omega) (by omega)
  exact Witness.le_L ⟨s',t',n',m',x,y,hx,hy,h',hk',he',hd'⟩


lemma L_antitone (G : SimpleGraph V) (K : ℕ) : Antitone (L G K) := by
  apply antitone_nat_of_succ_le
  intro r
  apply L_le
  rintro d ⟨s,t,n,m,i,j,hn,hm,h,hk,he,hd⟩
  by_cases hi : i.val = 0
  · let y : Fin t := ⟨j.val-1,by omega⟩
    have hy : y ≤ j := Nat.sub_le _ _
    have hle := hm.1 hy
    have e : i.val+y.val = r := by unfold y; simp only; omega
    exact le_trans (show d ≤ n i+m y-1 by omega)
      (Witness.le_L ⟨s,t,n,m,i,y,hn,hm,h,hk,e,rfl⟩)
  let x : Fin s := ⟨i.val-1,by omega⟩
  have hx : x ≤ i := Nat.sub_le _ _
  have hle := hn.1 hx
  have e : x.val+j.val = r := by unfold x; simp only; omega
  exact le_trans (show d ≤ n x+m j-1 by omega)
    (Witness.le_L ⟨s,t,n,m,x,j,hn,hm,h,hk,e,rfl⟩)

/- Flexible budgets. -/

variable {H S : SimpleGraph V} {p q x y d h k : ℕ}

def Cap (G : SimpleGraph V) (a p : ℕ) :=
  ∀ ⦃ι : Type⦄ (u : Finset ι) (f : ι → Fan V), (∀ i ∈ u, Good G a (f i)) →
    (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Apart (f i) (f j)) → #u ≤ p

omit [Fintype V] in
lemma Cap.mono (h : Cap G a p) (hr : R ≤ G) (hp : p ≤ q) : Cap R a q :=
  fun _ u f hf hd ↦ le_trans
    (h u f (fun i hi ↦ ⟨(hf i hi).1,fun v hv ↦ hr ((hf i hi).2 v hv)⟩) hd) hp

lemma cap_order (G : SimpleGraph V) (a : ℕ) : Cap G a (Fintype.card V) := by
  intro ι u f _ hd
  rw [← card_univ]
  exact card_le_card_of_injOn (fun i ↦ (f i).c) (fun _ _ ↦ mem_univ _)
    (fun i hi j hj e ↦ by_contra fun h ↦ hd i hi j hj h _ (.inl rfl) (.inl e))

lemma cap_half (G : SimpleGraph V) (ha : 1 ≤ a) (A : Set V)
    (hs : ∀ x y, G.Adj x y → x ∈ A) : Cap G a (A.ncard / 2) := by
  intro ι u f hf hd
  have ex (i : u) : ∃ w, w ∈ (f i.val).l :=
    card_pos.mp (ha.trans (hf _ i.property).1)
  choose w hw using ex
  have e (i : u) := (hf _ i.property).2 _ (hw i)
  let g : u × Bool → A := fun (i,b) ↦
    if b then ⟨w i,hs _ _ (e i).symm⟩ else ⟨(f i.val).c,hs _ _ (e i)⟩
  have use (i : u) (b : Bool) : (f i.val).uses (g (i,b)).val := by
    cases b
    · exact .inl rfl
    exact .inr (hw i)
  have inj : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have he : (g (i,b)).val = (g (j,c)).val := congrArg Subtype.val h
    have hij : i = j := Subtype.ext (by_contra fun hn ↦
      hd i.val i.property j.val j.property hn _ (use i b) (he.symm ▸ use j c))
    subst j
    cases b <;> cases c
    · rfl
    · exact ((e i).ne he).elim
    · exact ((e i).ne he.symm).elim
    · rfl
  have hh := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Set.fintypeCard_eq_ncard] at hh
  omega

lemma cap_zero (h : D G < a) : Cap G a 0 := by
  intro ι u f hf _
  have he : u = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
    (not_le.mpr h) (hf i hi).le_D
  simp [he]

omit [Fintype V] in
lemma Cap.initial (hc : Cap G a p) (hf : Pack G n) (hn : Sizes n)
    (i : Fin s) (hi : a ≤ n i) : i.val+1 ≤ p := by
  obtain ⟨f,hf,hd⟩ := hf
  let g : Fin (i.val+1) → Fin s := Fin.castLE i.isLt
  have hle (x) : g x ≤ i := Nat.le_of_lt_succ x.isLt
  have hu := hc univ (fun x ↦ f (g x)) (fun x _ ↦
    ⟨(hi.trans (hn.1 (hle x))).trans (hf _).1,(hf _).2⟩)
    (fun x _ y _ h ↦ hd _ _ fun he ↦ h (Fin.ext (congrArg (@Fin.val s) he)))
  simpa using hu

def Ach (G : SimpleGraph V) (a b p q : ℕ) :=
  ∃ R ≤ G, Cap R a p ∧ Cap (G \ R) b q

def Flex (G : SimpleGraph V) (a b h : ℕ) :=
  ∀ p q, h ≤ p+q → Ach G a b p q

def Split (d a b : ℕ) := 1 ≤ a ∧ 1 ≤ b ∧ a+b=d+1

def Budget (G : SimpleGraph V) (d h : ℕ) :=
  ∀ a b, Split d a b → Flex G a b h

def P (G : SimpleGraph V) (d : ℕ) := sInf {h | Budget G d h}

-- Two dummy matching edges consume two units of the allocated total.
def Spare (G : SimpleGraph V) (h : ℕ) :=
  ∀ p q, h+2 ≤ p+q → ∃ i j : ℕ, i+j=2 ∧ i ≤ p ∧ j ≤ q ∧ Ach G 1 1 (p-i) (q-j)

def starP (G : SimpleGraph V) := sInf {h | Spare G h}

omit [Fintype V] in
lemma cap_empty (a : ℕ) (ha : 1 ≤ a) : Cap (⊥ : SimpleGraph V) a 0 :=
  by
    intro ι u f hf _
    suffices u = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨x,hx⟩ := card_pos.mp (ha.trans (hf i hi).1)
    exact (hf i hi).2 x hx

omit [Fintype V] in
lemma Ach.mono (u : Ach G a b p q) (hx : p ≤ x) (hy : q ≤ y) : Ach G a b x y := by
  obtain ⟨R,hr,h,g⟩ := u
  exact ⟨R,hr,h.mono le_rfl hx,g.mono le_rfl hy⟩

omit [Fintype V] in
lemma red (h : Cap G a p) (hb : 1 ≤ b) : Ach G a b p 0 :=
  ⟨G,le_rfl,h,by rw [sdiff_self]; exact cap_empty b hb⟩

omit [Fintype V] in
lemma blue (h : Cap G b q) (ha : 1 ≤ a) : Ach G a b 0 q :=
  ⟨⊥,bot_le,cap_empty a ha,h.mono sdiff_le le_rfl⟩

lemma budget_P (G : SimpleGraph V) (d : ℕ) : Budget G d (P G d) := by
  apply Nat.sInf_mem (s := {h | Budget G d h})
  refine ⟨2 * Fintype.card V,?_⟩
  intro a b hab p q hpq
  by_cases h : Fintype.card V ≤ p
  · exact (red (cap_order G a) hab.2.1).mono h (Nat.zero_le _)
  exact (blue (cap_order G b) hab.1).mono (Nat.zero_le _) (show Fintype.card V ≤ q by omega)

omit [Fintype V] in
lemma Budget.le (u : Budget G d h) : P G d ≤ h := Nat.sInf_le (s := {h | Budget G d h}) u

omit [Fintype V] in
lemma spare_of_flex (u : Flex G 1 1 h) : Spare G h := by
  intro p q hp
  exact ⟨min 2 p,2-min 2 p,by omega,by omega,by omega,u _ _ (by omega)⟩

lemma spare_P (G : SimpleGraph V) : Spare G (P G 1) :=
  spare_of_flex (budget_P G 1 1 1 ⟨le_rfl,le_rfl,rfl⟩)

lemma starP_le (G : SimpleGraph V) : starP G ≤ P G 1 :=
  Nat.sInf_le (s := {h | Spare G h}) (spare_P G)

lemma spare_starP (G : SimpleGraph V) : Spare G (starP G) :=
  Nat.sInf_mem (s := {h | Spare G h}) ⟨_,spare_P G⟩

def Separated (G H : SimpleGraph V) :=
  ∀ ⦃v w z⦄, G.Adj v w → H.Adj v z → False

omit [Fintype V] in
lemma Cap.join (u : Cap G a p) (v : Cap H a q) (ha : 1 ≤ a)
    (hs : a = 1 ∨ Separated G H) : Cap (G ⊔ H) a (p+q) := by
  intro ι t f hf hd
  have aux (i) (hi : i ∈ t) : ∃ g : Fan V,
      (∀ w, g.uses w → (f i).uses w) ∧ (Good G a g ∨ Good H a g) := by
    have h := hf i hi
    obtain ⟨w,hw⟩ := card_pos.mp (ha.trans h.1)
    rcases hs with rfl|sep
    · refine ⟨⟨(f i).c,{w}⟩,?_,?_⟩
      · rintro x (e|e)
        · exact .inl e
        · exact .inr ((mem_singleton.mp e).symm ▸ hw)
      simpa [Good] using (show G.Adj (f i).c w ∨ H.Adj (f i).c w from h.2 w hw)
    refine ⟨f i,fun _ h ↦ h,?_⟩
    rcases h.2 w hw with g|g
    · exact .inl ⟨h.1,fun x hx ↦ (show G.Adj _ _ ∨ H.Adj _ _ from h.2 x hx).resolve_right
        (fun e ↦ sep g e)⟩
    exact .inr ⟨h.1,fun x hx ↦ (show G.Adj _ _ ∨ H.Adj _ _ from h.2 x hx).resolve_left
      (fun e ↦ sep e g)⟩
  have ex (i) : ∃ g : Fan V, i ∉ t ∨
      (∀ w, g.uses w → (f i).uses w) ∧ (Good G a g ∨ Good H a g) := by
    by_cases h : i ∈ t
    · obtain ⟨g,hg⟩ := aux i h
      exact ⟨g,.inr hg⟩
    exact ⟨f i,.inl h⟩
  choose g hg₀ using ex
  have hg (i) (hi : i ∈ t) := (hg₀ i).resolve_left (not_not.mpr hi)
  have pair (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hne : i ≠ j) : Apart (g i) (g j) :=
    fun w h k ↦ hd i hi j hj hne w ((hg i hi).1 w h) ((hg j hj).1 w k)
  let r := fun i ↦ Good G a (g i)
  rw [← card_filter_add_card_filter_not (s := t) r]
  exact Nat.add_le_add
    (u _ g (fun _ hi ↦ (mem_filter.mp hi).2)
      (fun i hi j hj ↦ pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1))
    (v _ g (fun i hi ↦ ((hg i (mem_filter.mp hi).1).2.resolve_left (mem_filter.mp hi).2))
      (fun i hi j hj ↦ pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1))

def Compatible (G H : SimpleGraph V) (a b : ℕ) :=
  a = 1 ∧ b = 1 ∨ Separated G H

omit [Fintype V] in
lemma Ach.join (u : Ach G a b p q) (v : Ach H a b x y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : Compatible G H a b) : Ach (G ⊔ H) a b (p+x) (q+y) := by
  obtain ⟨R,hr,ur,ub⟩ := u
  obtain ⟨S,hs',vr,vb⟩ := v
  refine ⟨R ⊔ S,sup_le_sup hr hs',ur.join vr ha ?_,Cap.mono (ub.join vb hb ?_) ?_ le_rfl⟩
  · exact hs.imp And.left fun z _ _ _ h k ↦ z (hr h) (hs' k)
  · exact hs.imp And.right fun z _ _ _ h k ↦ z h.1 k.1
  · intro i j h
    rcases h.1 with h'|h'
    · exact .inl ⟨h',fun k ↦ h.2 (.inl k)⟩
    exact .inr ⟨h',fun k ↦ h.2 (.inr k)⟩

omit [Fintype V] in
lemma Flex.join (u : Flex G a b h) (v : Flex H a b k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : Compatible G H a b) : Flex (G ⊔ H) a b (h+k) := by
  intro p q hp
  let i := min p h
  let j := h-i
  exact ((u i j (by unfold j i; omega)).join (v (p-i) (q-j) (by unfold j i; omega)) ha hb hs).mono
    (by unfold i; omega) (by unfold j i; omega)

omit [Fintype V] in
lemma Flex.append (u : Flex G a b h) (v : Cap H a k) (w : Cap H b k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : Compatible G H a b) (hk : k ≤ h+1) :
    Flex (G ⊔ H) a b (h+k) := by
  intro p q hp
  by_cases e : k ≤ p
  · exact ((u (p-k) q (by omega)).join (red v hb) ha hb hs).mono (by omega) (by omega)
  exact ((u p (q-k) (by omega)).join (blue w ha) ha hb hs).mono (by omega) (by omega)

omit [Fintype V] in
lemma Flex.dummies (u : Flex G 1 1 h) (v : Spare H k) (hh : 2 ≤ h) :
    Flex (G ⊔ H) 1 1 (h+k) := by
  intro p q hp
  let x := min p (k+2)
  let y := k+2-x
  obtain ⟨i,j,e,hi,hj,hv⟩ := v x y (by unfold y x; omega)
  have hx : x ≤ p := min_le_left _ _
  have hy : y ≤ q := by unfold y x; omega
  exact ((u (p-x+i) (q-y+j) (by unfold y x at *; omega)).join hv le_rfl le_rfl
    (.inl ⟨rfl,rfl⟩)).mono (by omega) (by omega)


omit [Fintype V] in
lemma Cap.restore (v : V) (hc : Cap H a p)
    (he : ∀ x y, G.Adj x y → x ≠ v → y ≠ v → H.Adj x y) : Cap G a (p+1) := by
  intro ι u f hf hd
  let r := fun i ↦ ¬(f i).uses v
  rw [← card_filter_add_card_filter_not (s := u) r]
  apply Nat.add_le_add
  · apply hc _ f
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact ⟨(hf i hi).1,fun x hx ↦ he _ _ ((hf i hi).2 x hx)
        (fun e ↦ hv (.inl e.symm)) (fun e ↦ hv (.inr (e ▸ hx)))⟩
    · exact fun i hi j hj ↦ hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    obtain ⟨hj,hw⟩ := mem_filter.mp hj
    exact by_contra fun h ↦ hd i hi j hj h v (not_not.mp hv) (not_not.mp hw)

omit [Fintype V] in
lemma Ach.swap (u : Ach G a b p q) : Ach G b a q p := by
  obtain ⟨R,_,hr,hb⟩ := u
  exact ⟨G \ R,sdiff_le,hb,Cap.mono hr (fun _ _ h ↦ by_contra fun e ↦ h.2 ⟨h.1,e⟩) le_rfl⟩

omit [Fintype V] in
lemma Ach.restore (v : V) (u : Ach (G.deleteIncidenceSet v) a b p q) :
    Ach G a b p (q+1) := by
  obtain ⟨R,hr,h,g⟩ := u
  exact ⟨R,hr.trans (G.deleteIncidenceSet_le v),h,Cap.restore v g
    (fun _ _ hxy hx hy ↦ ⟨deleteIncidenceSet_adj.mpr ⟨hxy.1,hx,hy⟩,hxy.2⟩)⟩

omit [Fintype V] in
lemma Flex.restore (v : V) (u : Flex (G.deleteIncidenceSet v) a b h) :
    Flex G a b (h+1) := by
  intro p q hp
  cases q with
  | succ q => exact (u p q (by omega)).restore v
  | zero =>
    cases p with
    | zero => omega
    | succ p => exact ((u p 0 (by omega)).swap.restore v).swap

omit [Fintype V] in
lemma Spare.restore (v : V) (u : Spare (G.deleteIncidenceSet v) h) : Spare G (h+1) := by
  intro p q hp
  by_cases hq : q = 0
  · obtain ⟨i,j,e,hi,hj,hg⟩ := u (p-1) q (by omega)
    refine ⟨i,j,e,by omega,hj,?_⟩
    exact (hg.swap.restore v).swap.mono (by omega) le_rfl
  obtain ⟨i,j,e,hi,hj,hg⟩ := u p (q-1) (by omega)
  exact ⟨i,j,e,hi,by omega,(hg.restore v).mono le_rfl (by omega)⟩


lemma P_del (v : V) (d : ℕ) : P G d ≤ P (G.deleteIncidenceSet v) d + 1 :=
  Budget.le fun a b hab ↦ (budget_P _ _ a b hab).restore v

lemma starP_del (v : V) : starP G ≤ starP (G.deleteIncidenceSet v) + 1 :=
  Nat.sInf_le (s := {h | Spare G h}) ((spare_starP _).restore v)

lemma Witness.rank {r u : ℕ} (h : Witness G K r u) (hd : 1 ≤ d) (hu : d ≤ u) :
    r < P G d := by
  obtain ⟨s,t,n,m,i,j,hn,hm,h,_,rfl,rfl⟩ := h
  have := hn.2 i
  have := hm.2 j
  let a := min d (n i)
  let b := d+1-a
  have hab : Split d a b := by unfold Split b a; omega
  by_contra! hle
  obtain ⟨R,hr,hc,hb⟩ := budget_P G d a b hab i.val j.val hle
  rcases h R hr with g|g
  · have := Cap.initial hc g hn i (min_le_right _ _)
    omega
  have := Cap.initial hb g hm j (by unfold b a; omega)
  omega

lemma L_rank (r : ℕ) (hd : 1 ≤ d) (hl : d ≤ L G K r) : r < P G d := by
  by_contra! he
  have : L G K r ≤ d-1 := L_le fun u hu ↦ by
    by_contra! e
    exact (not_lt.mpr he) (hu.rank hd (by omega))
  omega

def Profile (G : SimpleGraph V) := ∀ K, ∑ r ∈ range K, L G K r ≤ E G

def Cost (G : SimpleGraph V) (N : ℕ) := ∑ i ∈ range N, P G (i+1)

def SpareCost (G : SimpleGraph V) (N : ℕ) :=
  ∑ i ∈ range N, if i = 0 then starP G else P G (i+1)

lemma profile_bound (G : SimpleGraph V) (K : ℕ) :
    ∑ r ∈ range K, L G K r ≤ Cost G (2 * Fintype.card V) := by
  let N := 2 * Fintype.card V
  let w := fun (r i : ℕ) ↦ if r < P G (i+1) then 1 else 0
  calc
    _ ≤ ∑ r ∈ range K, ∑ i ∈ range N, w r i := by
      apply sum_le_sum
      intro r _
      have h : L G K r ≤ N := Finset.sup_le fun i hi ↦
        Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
      have hs : range (L G K r) ⊆ (range N).filter (fun i ↦ r < P G (i+1)) := by
        intro i hi
        have hu := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (hu.trans_le h),L_rank r (by omega) hu⟩
      simpa [w, ← sum_filter] using card_le_card hs
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      have hs : (range K).filter (fun r ↦ r < P G (i+1)) ⊆ range (P G (i+1)) :=
        fun _ hr ↦ mem_range.mpr (mem_filter.mp hr).2
      simpa [w, ← sum_filter] using card_le_card hs

lemma profile_total (h : Profile G) (hn : Sizes n) (hm : Sizes m) (hf : Force G n m)
    (_hs : 1 ≤ s) : total n m ≤ E G := by
  rw [total_eq]
  refine le_trans (sum_le_sum ?_) (h (s+t-1))
  intro r _
  apply Finset.sup_le
  rintro ⟨i,j⟩ hij
  have he : (i.val+1)+(j.val+1)=2+r := (mem_filter.mp hij).2
  exact Witness.le_L ⟨s,t,n,m,i,j,hn,hm,hf,by omega,by omega,rfl⟩


/- Odd blocks with no exits except through the deletion set. -/
variable {ι : Type}

structure Blocks (G : SimpleGraph V) (S : Set V) (u : Finset ι) (B : ι → Set V) : Prop where
  odd : ∀ i ∈ u, Odd (B i).ncard
  away : ∀ i ∈ u, ∀ v ∈ B i, v ∉ S
  closed : ∀ i ∈ u, ∀ v ∈ B i, ∀ w, G.Adj v w → w ∉ S → w ∈ B i
  unique : ∀ i ∈ u, ∀ j ∈ u, ∀ v ∈ B i, v ∈ B j → i = j

omit [Fintype V] in
lemma Blocks.card {S : Set V} {u : Finset ι} {B : ι → Set V} (h : Blocks G S u B)
    {A : Set V} (ha : A.Finite) (sub : ∀ i ∈ u, B i ⊆ A) : #u ≤ A.ncard := by
  have ex (i : u) : ∃ v, v ∈ B i.val := Set.nonempty_of_ncard_ne_zero
    (h.odd i.val i.property).pos.ne'
  choose f hf using ex
  let g : u → A := fun i ↦ ⟨f i,sub _ i.property (hf i)⟩
  have hin : Function.Injective g := by
    intro i j e
    have he : f i = f j := congrArg Subtype.val e
    exact Subtype.ext (h.unique _ i.property _ j.property _ (hf i) (he.symm ▸ hf j))
  let := ha.fintype
  simpa [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective g hin

def DefBound (G : SimpleGraph V) (r : ℕ) :=
  ∀ {ι : Type} (S : Set V) (u : Finset ι) (B : ι → Set V), Blocks G S u B →
    (∀ i ∈ u, ∀ v ∈ B i, G.degree v = D G) → #u ≤ S.ncard + r

def deficiency (G : SimpleGraph V) := sInf {r | DefBound G r}

lemma def_bound (G : SimpleGraph V) : DefBound G (deficiency G) := by
  apply Nat.sInf_mem (s := {r | DefBound G r})
  refine ⟨Fintype.card V,?_⟩
  intro ι S u B h _
  have := h.card (Set.finite_univ : (Set.univ : Set V).Finite) (fun _ _ ↦ Set.subset_univ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  omega


/- Tutte's criterion with one unit of parity slack, tested on disjoint odd blocks. -/
lemma tutte_blocks (G : SimpleGraph V) (he : Even (Fintype.card V))
    (test : ∀ {ι : Type} (S : Set V) (u : Finset ι) (B : ι → Set V),
      Blocks G S u B → #u ≤ S.ncard + 1) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro S h
  let T := (⊤ : G.Subgraph).deleteVerts S
  let H := T.coe
  let u := H.oddComponents.toFinset
  let B := fun c : H.ConnectedComponent ↦ (Subtype.val : T.verts → V) '' c.supp
  have ht : T.verts = Sᶜ := by ext; simp [T]
  have hb : Blocks G S u B := by
    constructor
    · intro i hi
      unfold B
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact show i ∈ H.oddComponents from Set.mem_toFinset.mp hi
    · rintro i _ _ ⟨x,_,rfl⟩
      exact show x.val ∈ Sᶜ from ht ▸ x.property
    · rintro i _ _ ⟨x,hx,rfl⟩ w hxy hw
      let y : T.verts := ⟨w,by rw [ht]; exact hw⟩
      have ha : H.Adj x y := by
        change T.Adj x.val w
        exact Subgraph.deleteVerts_adj.mpr
          ⟨Set.mem_univ _,(show x.val ∈ Sᶜ from ht ▸ x.property),Set.mem_univ _,hw,hxy⟩
      exact ⟨y,i.mem_supp_of_adj_mem_supp hx ha,rfl⟩
    · rintro i _ j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      obtain rfl := Subtype.ext e
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_supp_connectedComponent H hne) hx hy
  have le := test S u B hb
  have hu : #u = H.oddComponents.ncard := (Set.toFinset_card _).trans (Set.fintypeCard_eq_ncard _)
  change S.ncard < H.oddComponents.ncard at h
  have eq : H.oddComponents.ncard = S.ncard+1 := by omega
  have hp := odd_ncard_oddComponents H
  change Odd H.oddComponents.ncard ↔ Odd (Nat.card T.verts) at hp
  have heq : Nat.card T.verts = Sᶜ.ncard := by rw [Nat.card_coe_set_eq,ht]
  rw [heq,eq] at hp
  have hc := Set.ncard_compl_add_ncard S
  rw [Nat.card_eq_fintype_card] at hc
  rw [Nat.odd_iff,Nat.odd_iff] at hp
  rw [Nat.even_iff] at he
  omega

def auxN (V : Type) [Fintype V] (r : ℕ) := Fintype.card V + 2*r + 2

abbrev Aux (V : Type) [Fintype V] (r : ℕ) := V ⊕ Fin (auxN V r)

def augRel (G : SimpleGraph V) (r : ℕ) : Aux V r → Aux V r → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr j => G.degree x ≠ D G ∨ j.val < r
  | .inr j, .inl x => G.degree x ≠ D G ∨ j.val < r
  | .inr j, .inr k => j ≠ k

def aug (G : SimpleGraph V) (r : ℕ) : SimpleGraph (Aux V r) where
  Adj := augRel G r
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := ⟨by rintro (x|x); exact G.loopless.irrefl x; exact fun h ↦ h rfl⟩

lemma aug_perfect (G : SimpleGraph V) (r : ℕ) (hr : DefBound G r) :
    ∃ M : (aug G r).Subgraph, M.IsPerfectMatching := by
  apply tutte_blocks
  · rw [Fintype.card_sum, Fintype.card_fin]
    exact ⟨Fintype.card V+r+1,by unfold auxN; omega⟩
  intro ι S u B h
  let l : V → Aux V r := Sum.inl
  let z : Fin (auxN V r) → Aux V r := Sum.inr
  have il : Function.Injective l := Sum.inl_injective
  have iz : Function.Injective z := Sum.inr_injective
  by_cases all : ∀ j, z j ∈ S
  · have hsub (i) (hi : i ∈ u) : B i ⊆ Set.range l := by
      rintro (v|j) hv
      · exact ⟨v,rfl⟩
      exact (h.away _ hi _ hv (all j)).elim
    have hu := h.card (Set.toFinite _) hsub
    have hs := Set.ncard_le_ncard (show Set.range z ⊆ S from Set.range_subset_iff.mpr all)
    rw [Set.ncard_range_of_injective il,Nat.card_eq_fintype_card] at hu
    rw [Set.ncard_range_of_injective iz,Nat.card_eq_fintype_card,Fintype.card_fin] at hs
    unfold auxN at hs
    omega
  push Not at all
  obtain ⟨j,hj⟩ := all
  have touch (i) (hi : i ∈ u) (k) (hk : z k ∈ B i) : z j ∈ B i := by
    by_cases e : k = j
    · exact e ▸ hk
    exact h.closed _ hi _ hk _ (show (aug G r).Adj (z k) (z j) from e) hj
  let pure := fun i ↦ z j ∉ B i
  have other : #(u.filter fun i ↦ ¬pure i) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    exact h.unique _ (mem_filter.mp hi).1 _ (mem_filter.mp hk).1 _
      (not_not.mp (mem_filter.mp hi).2) (not_not.mp (mem_filter.mp hk).2)
  rw [← card_filter_add_card_filter_not (s := u) pure]
  apply Nat.add_le_add _ other
  let t := u.filter pure
  have main (i) (hi : i ∈ t) : B i ⊆ Set.range l := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    rintro (v|k) hv
    · exact ⟨v,rfl⟩
    exact (hn (touch i hi k hv)).elim
  let C := fun i ↦ l ⁻¹' B i
  let A := l ⁻¹' S
  have ht : Blocks G A t C := by
    constructor
    · intro i hi
      unfold C
      rw [Set.ncard_preimage_of_injective_subset_range il (main i hi)]
      exact h.odd i (mem_filter.mp hi).1
    · exact fun i hi v hv ↦ h.away i (mem_filter.mp hi).1 (l v) hv
    · exact fun i hi v hv w hadj hw ↦
        h.closed i (mem_filter.mp hi).1 (l v) hv (l w) hadj hw
    · exact fun i hi k hk v hv hw ↦
        h.unique i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 (l v) hv hw
  have deg (i) (hi : i ∈ t) (v) (hv : v ∈ C i) : G.degree v = D G := by
    by_contra hn
    exact (mem_filter.mp hi).2 (h.closed i (mem_filter.mp hi).1 (l v) hv (z j)
      (show (aug G r).Adj (l v) (z j) from Or.inl hn) hj)
  rcases t.eq_empty_or_nonempty with he|⟨i,hi⟩
  · change #t ≤ _
    simp [he]
  obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (ht.odd _ hi).pos.ne'
  let U := fun k : Fin r ↦ z ⟨k.val,by unfold auxN; omega⟩
  have iu : Function.Injective U := fun _ _ e ↦ Fin.ext (congrArg (@Fin.val (auxN V r)) (iz e))
  have uS (k) : U k ∈ S := by
    by_contra hn
    have hz := h.closed _ (mem_filter.mp hi).1 (l v) hv (U k)
      (show (aug G r).Adj (l v) (U k) from Or.inr k.isLt) hn
    exact (mem_filter.mp hi).2 (touch _ (mem_filter.mp hi).1 _ hz)
  have sub : l '' A ∪ Set.range U ⊆ S :=
    Set.union_subset (Set.image_preimage_subset _ _) (Set.range_subset_iff.mpr uS)
  have dis : Disjoint (l '' A) (Set.range U) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,e⟩
    cases e
  have hs := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ il,
    Set.ncard_range_of_injective iu,Nat.card_eq_fintype_card,Fintype.card_fin] at hs
  exact (hr A t C ht deg).trans hs

def Thin (M : SimpleGraph V) := ∀ ⦃v x y⦄, M.Adj v x → M.Adj v y → x = y

def misses (G M : SimpleGraph V) := {v | G.degree v = D G ∧ ¬∃ w, M.Adj v w}

lemma matching_bound (G : SimpleGraph V) :
    ∃ M ≤ G, Thin M ∧ (misses G M).ncard ≤ deficiency G := by
  let r := deficiency G
  obtain ⟨T,ht⟩ := aug_perfect G r (def_bound G)
  let l : V → Aux V r := Sum.inl
  let M : SimpleGraph V :=
    { Adj := fun x y ↦ T.Adj (l x) (l y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  refine ⟨M,fun _ _ h ↦ T.adj_sub h,fun _ _ _ h g ↦
    Sum.inl.inj (ht.1.eq_of_adj_left h g),?_⟩
  let U := fun k : Fin r ↦ (Sum.inr (α := V) (⟨k.val,by unfold auxN; omega⟩ : Fin (auxN V r)))
  have ex (v : misses G M) : ∃ k, T.Adj (l v.val) (U k) := by
    obtain ⟨w,hw,_⟩ := Subgraph.isPerfectMatching_iff.mp ht (l v.val)
    cases w with
    | inl x => exact (v.property.2 ⟨x,hw⟩).elim
    | inr k =>
      have hh : G.degree v.val ≠ D G ∨ k.val < r := T.adj_sub hw
      exact ⟨⟨k.val,hh.resolve_left (not_not.mpr v.property.1)⟩,hw⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    have h := hf x
    rw [e] at h
    exact Subtype.ext (Sum.inl.inj (ht.1.eq_of_adj_right h (hf y)))
  simpa only [Set.fintypeCard_eq_ncard,Fintype.card_fin,r] using Fintype.card_le_of_injective f inj


lemma deficiency_le (hM : H ≤ G) (ht : Thin H) :
    deficiency G ≤ (misses G H).ncard := by
  apply Nat.sInf_le (s := {r | DefBound G r})
  intro ι S u B hb hd
  have exits (i) (hi : i ∈ u) :
      ∃ y, y ∈ S ∪ misses G H ∧
        ((y ∈ B i ∧ ¬∃ x, H.Adj y x) ∨ ∃ x ∈ B i, H.Adj x y) := by
    by_contra hn
    let J := H.comap (Subtype.val : B i → V)
    have hp : (⊤ : J.Subgraph).IsPerfectMatching := by
      apply Subgraph.isPerfectMatching_iff.mpr
      intro v
      obtain ⟨w,hw⟩ : ∃ w, H.Adj v.val w := by
        by_contra he
        exact hn ⟨v.val,.inr ⟨hd _ hi _ v.property,he⟩,.inl ⟨v.property,he⟩⟩
      have hs : w ∉ S := fun e ↦ hn ⟨w,.inl e,.inr ⟨_,v.property,hw⟩⟩
      have hw' := hb.closed _ hi _ v.property w (hM hw) hs
      exact ⟨⟨w,hw'⟩,hw,fun y hy ↦ Subtype.ext (ht hy hw)⟩
    have he := hp.even_card
    rw [Set.fintypeCard_eq_ncard] at he
    exact Nat.not_odd_iff_even.mpr he (hb.odd i hi)
  choose f hf hu using fun i : u ↦ exits i.val i.property
  let A := S ∪ misses G H
  let g : u → A := fun i ↦ ⟨f i,hf i⟩
  have hin : Function.Injective g := by
    intro i j e
    have he : f i = f j := congrArg Subtype.val e
    have hi := hu i
    rw [he] at hi
    apply Subtype.ext
    rcases hi with ⟨h,h'⟩|⟨x,hx,h⟩ <;> rcases hu j with ⟨k,k'⟩|⟨y,hy,k⟩
    · exact hb.unique _ i.property _ j.property _ h k
    · exact (h' ⟨_,k.symm⟩).elim
    · exact (k' ⟨_,h.symm⟩).elim
    · exact hb.unique _ i.property _ j.property _ hx ((ht k.symm h.symm) ▸ hy)
  have he := Fintype.card_le_of_injective g hin
  rw [Fintype.card_coe,Set.fintypeCard_eq_ncard] at he
  exact he.trans (Set.ncard_union_le _ _)

lemma matching_exact (G : SimpleGraph V) :
    ∃ M ≤ G, Thin M ∧ (misses G M).ncard = deficiency G := by
  obtain ⟨M,h,t,e⟩ := matching_bound G
  exact ⟨M,h,t,le_antisymm e (deficiency_le h t)⟩

/- The regular multigraph input, with parallel edges counted by a symmetric matrix. -/
def RegularFactor (W : Type) [Fintype W] :=
  ∀ (w : W → W → ℕ) (M k : ℕ), (∀ x, w x x = 0) → (∀ x y, w x y = w y x) →
    (∀ x, ∑ y, w x y = M) → (∃ J : SimpleGraph W,
      (∀ x y, J.Adj x y → 0 < w x y) ∧ ∀ x, ∃! y, J.Adj x y) →
    k ≤ M → ∃ f : W → W → ℕ, (∀ x y, f x y ≤ w x y) ∧
      (∀ x y, f x y = f y x) ∧ ∀ x, ∑ y, f x y = k

section Gadget
variable {X I : Type} [Fintype X] {F : SimpleGraph X} {S : Set X}
  {u : Finset I} {B : I → Set X}

def hits (u : Finset I) (B : I → Set X) (A : Set X) :=
  u.filter (fun i ↦ Odd (B i ∩ A).ncard)

lemma hit_le (h : Blocks F S u B) (A : Set X) :
    #(hits u B A) + (S ∩ A).ncard ≤ A.ncard := by
  let H := hits u B A
  have ex (i : H) : ∃ v, v ∈ B i.val ∩ A :=
    Set.nonempty_of_ncard_ne_zero (mem_filter.mp i.property).2.pos.ne'
  choose f hf using ex
  let g : H → ↥(A \ S) := fun i ↦
    ⟨f i,(hf i).2,h.away _ (mem_filter.mp i.property).1 _ (hf i).1⟩
  have hin : Function.Injective g := by
    intro i j e
    have he : f i = f j := congrArg Subtype.val e
    exact Subtype.ext (h.unique _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1
      _ (hf i).1 (he.symm ▸ (hf j).1))
  have hh := Fintype.card_le_of_injective g hin
  rw [Fintype.card_coe,Set.fintypeCard_eq_ncard] at hh
  rw [Set.inter_comm]
  rw [add_comm]
  exact (Nat.add_le_add_left hh _).trans (Set.ncard_inter_add_ncard_sdiff_eq_ncard A S).le

lemma part_size {Y : Type} [Fintype Y] (f : X → Y) (A : Set X) :
    ∑ y, (A ∩ {x | f x = y}).ncard = A.ncard := by
  have e (y : Y) : (A ∩ {x | f x = y}).ncard = #(A.toFinset.filter (fun x ↦ f x = y)) := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext
    simp
  simp_rw [e]
  exact (sum_card_fiberwise_eq_card_filter A.toFinset univ f).trans (by
    simp [Set.ncard_eq_toFinset_card'])

lemma part_hits {Y : Type} [Fintype Y] (h : Blocks F S u B) (f : X → Y) :
    #u ≤ ∑ y, #(hits u B {x | f x = y}) := by
  simp only [hits,card_filter]
  rw [sum_comm]
  rw [show #u = ∑ _i ∈ u, (1 : ℕ) by simp]
  apply sum_le_sum
  intro i hi
  have ho := h.odd i hi
  rw [← part_size f] at ho
  by_contra! hn
  have hall := sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _) |>.mp
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn))
  apply Nat.not_even_iff_odd.mpr ho
  apply Finset.even_sum
  intro y hy
  exact Nat.not_odd_iff_even.mp (fun e ↦ by simpa [e] using hall y hy)

lemma paired_hits (h : Blocks F S u B) (A : Set X)
    (P : SimpleGraph X) (le : P ≤ F)
    (pair : ∀ x ∈ A, ∃! y, y ∈ A ∧ P.Adj x y) :
    #(hits u B A) ≤ (S ∩ A).ncard := by
  let H := hits u B A
  have ex (i : H) : ∃ y ∈ S ∩ A, ∃ x ∈ B i.val ∩ A, P.Adj x y := by
    by_contra hn
    let J := P.comap (Subtype.val : ↥(B i.val ∩ A) → X)
    have hp : (⊤ : J.Subgraph).IsPerfectMatching := by
      apply Subgraph.isPerfectMatching_iff.mpr
      intro v
      obtain ⟨w,⟨hw,he⟩,hu⟩ := pair v.val v.property.2
      have hs : w ∉ S := fun e ↦ hn ⟨w,⟨e,hw⟩,_,v.property,he⟩
      have hb := h.closed _ (mem_filter.mp i.property).1 _ v.property.1 w (le he) hs
      exact ⟨⟨w,hb,hw⟩,he,fun y hy ↦ Subtype.ext (hu y.val ⟨y.property.2,hy⟩)⟩
    have he := hp.even_card
    rw [Set.fintypeCard_eq_ncard] at he
    exact Nat.not_odd_iff_even.mpr he (mem_filter.mp i.property).2
  choose f hf he using ex
  let g : H → ↥(S ∩ A) := fun i ↦ ⟨f i,hf i⟩
  have inj : Function.Injective g := by
    intro i j e
    obtain ⟨x,hx,h1⟩ := he i
    obtain ⟨y,hy,h2⟩ := he j
    rw [show f i = f j from congrArg Subtype.val e] at h1
    have eq := (pair _ (hf j).2).unique ⟨hx.2,h1.symm⟩ ⟨hy.2,h2.symm⟩
    exact Subtype.ext (h.unique _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1
      _ hx.1 (eq.symm ▸ hy.1))
  simpa only [Fintype.card_coe,Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective g inj

/- The two exceptional kinds of site have opposite linear corrections.
At a mixed site all surviving local vertices belong to a single block if touched. -/
lemma local_hits (h : Blocks F S u B) (L C A : Set X)
    (sub : A ⊆ L) (dis : Disjoint L C) (join : ∀ x ∈ L, ∀ y ∈ C, F.Adj x y)
    (par : A.ncard % 2 = C.ncard % 2) :
    #(hits u B (A ∪ C)) + (if L ⊆ S then A.ncard else 0) +
        (if ¬ L ⊆ S ∧ C ⊆ S then C.ncard else 0) ≤
    (S ∩ (A ∪ C)).ncard + (if L ⊆ S then C.ncard else 0) +
        (if ¬ L ⊆ S ∧ C ⊆ S then A.ncard else 0) := by
  have bound := hit_le h (A ∪ C)
  rw [Set.ncard_union_eq (dis.mono_left sub)] at bound
  by_cases hl : L ⊆ S
  · have ha := Set.ncard_le_ncard (show A ⊆ S ∩ (A ∪ C) from
      fun _ hx ↦ ⟨hl (sub hx),.inl hx⟩)
    simp only [hl,not_true_eq_false,false_and,if_true,if_false]
    omega
  by_cases hc : C ⊆ S
  · have ha := Set.ncard_le_ncard (show C ⊆ S ∩ (A ∪ C) from
      fun _ hx ↦ ⟨hc hx,.inr hx⟩)
    simp only [hl,hc,not_false_eq_true,true_and,if_true,if_false]
    omega
  simp only [hl,hc,and_false,if_false,add_zero]
  obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp hl
  obtain ⟨y,hy,hys⟩ := Set.not_subset.mp hc
  let H := hits u B (A ∪ C)
  have touch (i) (hi : i ∈ H) : x ∈ B i ∧ y ∈ B i := by
    have hi' := (mem_filter.mp hi).1
    obtain ⟨z,hz,hz'⟩ := Set.nonempty_of_ncard_ne_zero (mem_filter.mp hi).2.pos.ne'
    rcases hz' with hz'|hz'
    · have hh := h.closed _ hi' _ hz _ (join z (sub hz') y hy) hys
      exact ⟨h.closed _ hi' _ hh _ (join x hx y hy).symm hxs,hh⟩
    have hh := h.closed _ hi' _ hz _ (join x hx z hz').symm hxs
    exact ⟨hh,h.closed _ hi' _ hh _ (join x hx y hy) hys⟩
  have one : #H ≤ 1 := card_le_one.mpr fun i hi j hj ↦
    h.unique _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 _ (touch i hi).1 (touch j hj).1
  by_cases hn : (S ∩ (A ∪ C)).Nonempty
  · exact one.trans ((Set.ncard_pos (Set.toFinite _)).mpr hn)
  suffices H = ∅ by change #H ≤ _; simp [this]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hi' := (mem_filter.mp hi).1
  have eq : B i ∩ (A ∪ C) = A ∪ C := by
    apply Set.inter_eq_self_of_subset_right
    intro z hz
    have hs : z ∉ S := fun e ↦ hn ⟨z,e,hz⟩
    rcases hz with hz|hz
    · exact h.closed _ hi' _ (touch i hi).2 _ (join z (sub hz) y hy).symm hs
    exact h.closed _ hi' _ (touch i hi).1 _ (join x hx z hz) hs
  have ho := (mem_filter.mp hi).2
  rw [eq,Set.ncard_union_eq (dis.mono_left sub),Nat.odd_iff] at ho
  omega

lemma endpoint {M m : ℕ} (hm : m ≤ M) (s t : ℕ) :
    ∃ n, (n = 0 ∨ n = 1 ∨ n = M ∨ n = M-1) ∧ n ≤ M ∧ n % 2 = m % 2 ∧
      s*m + t*n ≤ s*n + t*m := by
  by_cases e : s ≤ t
  · refine ⟨m%2,by omega,by omega,by omega,?_⟩
    have he := Nat.mul_le_mul_right (m-m%2) e
    rw [Nat.mul_sub,Nat.mul_sub] at he
    have := Nat.mul_le_mul_left s (show m%2 ≤ m by omega)
    have := Nat.mul_le_mul_left t (show m%2 ≤ m by omega)
    omega
  obtain ⟨n,hn,hl,hu,hp⟩ : ∃ n, (n = M ∨ n = M-1) ∧ m ≤ n ∧ n ≤ M ∧ n%2 = m%2 := by
    by_cases h : M%2 = m%2
    · exact ⟨M,by omega⟩
    exact ⟨M-1,by omega⟩
  refine ⟨n,.inr (.inr hn),hu,hp,?_⟩
  have he := Nat.mul_le_mul_right (n-m) (show t ≤ s by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at he
  have := Nat.mul_le_mul_left s hl
  have := Nat.mul_le_mul_left t hl
  omega

lemma site_test {M m : ℕ} (hm : m ≤ M) (h : Blocks F S u B)
    (L C : V → Set X) (dis : ∀ v, Disjoint (L v) (C v))
    (join : ∀ v, ∀ x ∈ L v, ∀ y ∈ C v, F.Adj x y)
    (size : ∀ v, (C v).ncard = m)
    (ends : ∀ n, (n = 0 ∨ n = 1 ∨ n = M ∨ n = M-1) → n ≤ M →
      ∃ (f : X → Option V) (P : SimpleGraph X), P ≤ F ∧
        (∀ x, f x = none → ∃! y, f y = none ∧ P.Adj x y) ∧
        ∀ v, ∃ A ⊆ L v, A.ncard = n ∧ {x | f x = some v} = A ∪ C v) :
    #u ≤ S.ncard := by
  let a := fun v ↦ L v ⊆ S
  let b := fun v ↦ ¬ L v ⊆ S ∧ C v ⊆ S
  let da : DecidablePred a := fun _ ↦ Classical.propDecidable _
  let db : DecidablePred b := fun v ↦ inferInstanceAs (Decidable (¬ L v ⊆ S ∧ C v ⊆ S))
  obtain ⟨n,hn,hl,hp,he⟩ := endpoint hm #(univ.filter a) #(univ.filter b)
  obtain ⟨f,P,le,pair,loc⟩ := ends n hn hl
  have e (v : V) : #(hits u B {x | f x = some v}) + (if a v then n else 0) +
      (if b v then m else 0) ≤ (S ∩ {x | f x = some v}).ncard +
      (if a v then m else 0) + (if b v then n else 0) := by
    obtain ⟨A,hs,ha,eq⟩ := loc v
    have hh := local_hits h (L v) (C v) A hs (dis v) (join v) (by rw [ha,size,hp])
    rw [ha,size,← eq] at hh
    exact hh
  have hsum := sum_le_sum (s := univ) (fun v _ ↦ e v)
  have ea (k : ℕ) : (∑ v, if a v then k else 0) = #(univ.filter a) * k :=
    (sum_filter a (fun _ ↦ k)).symm.trans (by simp)
  have eb (k : ℕ) : (∑ v, if b v then k else 0) = #(univ.filter b) * k :=
    (sum_filter b (fun _ ↦ k)).symm.trans (by simp)
  simp only [sum_add_distrib,ea,eb] at hsum
  have h0 := paired_hits h {x | f x = none} P le pair
  have hh := part_hits h f
  have hs := part_size f S
  rw [Fintype.sum_option] at hh hs
  omega

end Gadget

section Ports
variable {Z : Type} [Fintype Z] {m M : ℕ}

abbrev Nodes (Z V : Type) (m : ℕ) := Z ⊕ (V × Fin m)

def siteRel (v : Z → V) (r : Z → Z) : Nodes Z V m → Nodes Z V m → Prop
  | .inl i,.inl j => r i = j
  | .inl i,.inr j => v i = j.1
  | .inr j,.inl i => v i = j.1
  | .inr _,.inr _ => False

def gadget (v : Z → V) (r : Z → Z) (inv : Function.Involutive r)
    (ne : ∀ i, r i ≠ i) : SimpleGraph (Nodes Z V m) where
  Adj := siteRel v r
  symm := by
    constructor
    rintro (i|i) (j|j) e
    · exact (show r i = j from e) ▸ inv i
    · exact e
    · exact e
    · exact e
  loopless := by
    constructor
    rintro (i|i) e
    · exact ne i e
    exact e

def locals (v : Z → V) (m : ℕ) (x : V) : Set (Nodes Z V m) :=
  Sum.inl '' {i | v i = x}

def helpers (Z : Type) (m : ℕ) (x : V) : Set (Nodes Z V m) :=
  Set.range (fun a : Fin m ↦ Sum.inr (x,a))

omit [Fintype V] [Fintype Z] in
lemma helper_size (x : V) : (helpers Z m x).ncard = m := by
  unfold helpers
  rw [Set.ncard_range_of_injective (by intros i j h; exact (Prod.mk.inj (Sum.inr.inj h)).2),
    Nat.card_eq_fintype_card,Fintype.card_fin]

lemma gadget_match (v : Z → V) (r : Z → Z) (inv : Function.Involutive r)
    (ne : ∀ i, r i ≠ i) (hm : m ≤ M) (ev : Even (Fintype.card V))
    (sz : ∀ x, {i | v i = x}.ncard = M)
    (mark : Z → Prop) (sym : ∀ i, mark (r i) ↔ mark i)
    (one : ∀ x, {i | v i = x ∧ mark i}.ncard = 1) :
    ∃ T : (gadget (m := m) v r inv ne).Subgraph, T.IsPerfectMatching := by
  have ez : Fintype.card Z = Fintype.card V * M := by
    have hh := part_size v Set.univ
    simp only [Set.univ_inter,sz,sum_const,card_univ,smul_eq_mul,Set.ncard_univ,
      Nat.card_eq_fintype_card] at hh
    exact hh.symm
  apply tutte_blocks
  · rw [Fintype.card_sum,Fintype.card_prod,ez]
    exact (ev.mul_right _).add (ev.mul_right _)
  intro I S u B h
  apply le_trans _ (Nat.le_succ _)
  apply site_test hm h (locals v m) (helpers Z m)
  · intro x
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,_,rfl⟩ ⟨j,e⟩
    cases e
  · rintro x _ ⟨i,hi,rfl⟩ _ ⟨a,rfl⟩
    exact hi
  · exact fun _ ↦ helper_size _
  intro n hn hl
  obtain ⟨U,hu,hs⟩ : ∃ U : Z → Prop, (∀ i, U (r i) ↔ U i) ∧
      ∀ x, {i | v i = x ∧ U i}.ncard = n := by
    rcases hn with rfl|rfl|rfl|rfl
    · exact ⟨fun _ ↦ False,fun _ ↦ Iff.rfl,by simp⟩
    · exact ⟨mark,sym,one⟩
    · exact ⟨fun _ ↦ True,fun _ ↦ Iff.rfl,by simpa using sz⟩
    refine ⟨fun i ↦ ¬ mark i,fun i ↦ not_congr (sym i),fun x ↦ ?_⟩
    have hh := Set.ncard_inter_add_ncard_sdiff_eq_ncard {i | v i = x} {i | mark i}
    change {i | v i = x ∧ mark i}.ncard + {i | v i = x ∧ ¬ mark i}.ncard = _ at hh
    rw [one,sz] at hh
    change {i | v i = x ∧ ¬ mark i}.ncard = _
    omega
  let f : Nodes Z V m → Option V := Sum.elim
    (fun i ↦ if U i then some (v i) else none) (fun j ↦ some j.1)
  refine ⟨f,gadget v r inv ne,le_rfl,?_,?_⟩
  · rintro (i|j) hi
    · have he : ¬ U i := by simpa [f] using hi
      refine ⟨.inl (r i),⟨by simp [f,hu,he],rfl⟩,?_⟩
      rintro (k|k) hk
      · exact congrArg Sum.inl (show r i = k from hk.2).symm
      · simp [f] at hk
    · simp [f] at hi
  intro x
  refine ⟨Sum.inl '' {i | v i = x ∧ U i},Set.image_mono (fun _ e ↦ e.1),?_,?_⟩
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective,hs]
  ext z
  rcases z with i|⟨y,j⟩
  · by_cases e : U i <;> simp [f,helpers,e]
  · simp [f,helpers,eq_comm]

lemma port_factor (v : Z → V) (r : Z → Z) (inv : Function.Involutive r)
    (ne : ∀ i, r i ≠ i) (hm : m ≤ M) (ev : Even (Fintype.card V))
    (sz : ∀ x, {i | v i = x}.ncard = M)
    (mark : Z → Prop) (sym : ∀ i, mark (r i) ↔ mark i)
    (one : ∀ x, {i | v i = x ∧ mark i}.ncard = 1) :
    ∃ U : Set Z, (∀ i, r i ∈ U ↔ i ∈ U) ∧ ∀ x, {i | v i = x ∧ i ∈ U}.ncard = M-m := by
  obtain ⟨T,ht⟩ := gadget_match v r inv ne hm ev sz mark sym one
  let l : Z → Nodes Z V m := Sum.inl
  let U := {i | T.Adj (l i) (l (r i))}
  refine ⟨U,fun i ↦ ?_,fun x ↦ ?_⟩
  · simp only [U,Set.mem_ofPred_eq,inv i]
    exact ⟨fun e ↦ e.symm,fun e ↦ e.symm⟩
  choose g hg hu using Subgraph.isPerfectMatching_iff.mp ht
  let A := {i | v i = x ∧ i ∉ U}
  have bij : Set.BijOn (g ∘ l) A (helpers Z m x) := by
    refine ⟨?_,fun i _ j _ e ↦ Sum.inl.inj (ht.1.eq_of_adj_right
      (show T.Adj (l i) (g (l j)) from (show g (l i) = g (l j) from e) ▸ hg (l i)) (hg (l j))),?_⟩
    · rintro i ⟨hi,hn⟩
      have e := hg (l i)
      change g (l i) ∈ _
      cases he : g (l i) with
      | inl j =>
        rw [he] at e
        have eq : r i = j := T.adj_sub e
        subst j
        exact (hn e).elim
      | inr j =>
        rw [he] at e
        have eq : v i = j.1 := T.adj_sub e
        exact ⟨j.2,congrArg Sum.inr (Prod.ext (hi.symm.trans eq) rfl)⟩
    rintro _ ⟨j,rfl⟩
    have e := hg (.inr (x,j))
    cases he : g (.inr (x,j)) with
    | inl i =>
      rw [he] at e
      refine ⟨i,⟨T.adj_sub e,fun h ↦ ?_⟩,(hu _ _ e.symm).symm⟩
      have eq := ht.1.eq_of_adj_left e.symm (show T.Adj (l i) (l (r i)) from h)
      cases eq
    | inr k =>
      rw [he] at e
      exact False.elim (T.adj_sub e)
  have hA : A.ncard = m := bij.ncard_eq.trans (helper_size x)
  have hh := Set.ncard_inter_add_ncard_sdiff_eq_ncard {i | v i = x} U
  rw [sz] at hh
  exact Nat.eq_sub_of_add_eq (by rw [← hA]; exact hh)

lemma matrix_of_ports (v : Z → V) (r : Z → Z) (inv : Function.Involutive r)
    (U : Set Z) (sym : ∀ i, r i ∈ U ↔ i ∈ U) (k : ℕ)
    (sz : ∀ x, {i | v i = x ∧ i ∈ U}.ncard = k) :
    ∃ f : V → V → ℕ, (∀ x y, f x y ≤ {i | v i = x ∧ v (r i) = y}.ncard) ∧
      (∀ x y, f x y = f y x) ∧ ∀ x, ∑ y, f x y = k := by
  let A := fun x y ↦ {i | v i = x ∧ i ∈ U} ∩ {i | v (r i) = y}
  refine ⟨fun x y ↦ (A x y).ncard,fun x y ↦ Set.ncard_le_ncard
    (fun _ hi ↦ ⟨hi.1.1,hi.2⟩),fun x y ↦ ?_,fun x ↦ ?_⟩
  · have bij : Set.BijOn r (A x y) (A y x) := by
      refine ⟨fun i hi ↦ ⟨⟨hi.2,(sym i).mpr hi.1.2⟩,?_⟩,inv.injective.injOn,?_⟩
      · change v (r (r i)) = x
        rw [inv i]
        exact hi.1.1
      exact fun i hi ↦ ⟨r i,⟨⟨hi.2,(sym i).mpr hi.1.2⟩,
        show v (r (r i)) = y by rw [inv i]; exact hi.1.1⟩,inv i⟩
    exact bij.ncard_eq
  exact (part_size (fun i ↦ v (r i)) {i | v i = x ∧ i ∈ U}).trans (sz x)

end Ports

theorem regularFactor (V : Type) [Fintype V] : RegularFactor V := by
  intro w M k loop sym deg matchH hk
  obtain ⟨J,sub,hJ⟩ := matchH
  have hp : (⊤ : J.Subgraph).IsPerfectMatching := Subgraph.isPerfectMatching_iff.mpr hJ
  let Z := Σ x : V, Σ y : V, Fin (w x y)
  let v : Z → V := fun i ↦ i.1
  let r : Z → Z := fun i ↦ ⟨i.2.1,i.1,Fin.cast (sym _ _) i.2.2⟩
  have inv : Function.Involutive r := by
    rintro ⟨x,y,j⟩
    simp [r]
  have ne (i : Z) : r i ≠ i := by
    rintro h
    have eq : i.2.1 = i.1 := congrArg v h
    have hi : 0 < w i.1 i.2.1 := Nat.zero_lt_of_lt i.2.2.isLt
    rw [eq,loop] at hi
    omega
  have count (x y : V) : {i | v i = x ∧ v (r i) = y}.ncard = w x y := by
    let g : Fin (w x y) → Z := fun j ↦ ⟨x,y,j⟩
    have eq : {i | v i = x ∧ v (r i) = y} = Set.range g := by
      ext i
      rcases i with ⟨a,b,j⟩
      constructor
      · rintro ⟨(e : a = x),(h : b = y)⟩
        subst a b
        exact ⟨j,rfl⟩
      rintro ⟨j,hj⟩
      rw [← hj]
      exact ⟨rfl,rfl⟩
    have inj : Function.Injective g := by
      intro i j e
      exact Fin.ext (congrArg (fun z : Z ↦ z.2.2.val) e)
    rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  have sz (x : V) : {i | v i = x}.ncard = M := by
    rw [← part_size (fun i ↦ v (r i)),← deg x]
    exact sum_congr rfl fun y _ ↦ count x y
  let mark : Z → Prop := fun i ↦ J.Adj i.1 i.2.1 ∧ i.2.2.val = 0
  have ms (i : Z) : mark (r i) ↔ mark i := and_congr (J.adj_comm _ _) Iff.rfl
  have one (x : V) : {i | v i = x ∧ mark i}.ncard = 1 := by
    obtain ⟨y,hy,hu⟩ := hJ x
    let z : Z := ⟨x,y,⟨0,sub _ _ hy⟩⟩
    suffices {i | v i = x ∧ mark i} = {z} by rw [this,Set.ncard_singleton]
    ext i
    constructor
    · rcases i with ⟨a,b,j⟩
      rintro ⟨(h : a = x),he,hj⟩
      subst a
      have eq : b = y := hu _ he
      subst b
      have : j = ⟨0,sub _ _ hy⟩ := Fin.ext hj
      subst j
      exact rfl
    rintro (rfl : i = z)
    exact ⟨rfl,hy,rfl⟩
  obtain ⟨U,hU,hc⟩ := port_factor v r inv ne (Nat.sub_le M k) hp.even_card sz mark ms one
  rw [Nat.sub_sub_self hk] at hc
  obtain ⟨f,hl,hs,hd⟩ := matrix_of_ports v r inv U hU k hc
  exact ⟨f,fun x y ↦ (hl x y).trans (count x y).le,hs,hd⟩

def Covered (G : SimpleGraph V) (M : ℕ) :=
  ∃ H ≤ G, Thin H ∧ ∀ v, G.degree v = M → ∃ w, H.Adj v w

def DegreeSplit (V : Type) [Fintype V] :=
  ∀ (G : SimpleGraph V) (M k : ℕ), D G ≤ M → Covered G M → k ≤ M →
    ∃ R ≤ G, D R ≤ k ∧ D (G \ R) ≤ M-k

def wt (G : SimpleGraph V) (v w : V) : ℕ := if G.Adj v w then 1 else 0

lemma wt_sum (G : SimpleGraph V) (v : V) : ∑ w, wt G v w = G.degree v := by
  have he : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  simp [wt,he]

def doubleWt (G : SimpleGraph V) (M : ℕ) : V ⊕ V → V ⊕ V → ℕ
  | .inl x, .inl y | .inr x, .inr y => wt G x y
  | .inl x, .inr y | .inr x, .inl y => if x = y then M-G.degree x else 0

lemma double_sum (G : SimpleGraph V) {M : ℕ} (h : D G ≤ M) (v : V ⊕ V) :
    ∑ w, doubleWt G M v w = M := by
  rw [Fintype.sum_sum_type]
  cases v with
  | inl x =>
    simp only [doubleWt,wt_sum,sum_ite_eq,mem_univ,if_true]
    have := (G.degree_le_maxDegree x).trans h
    omega
  | inr x =>
    simp only [doubleWt,wt_sum,sum_ite_eq,mem_univ,if_true]
    have := (G.degree_le_maxDegree x).trans h
    omega

lemma double_match (G : SimpleGraph V) {M : ℕ} (h : D G ≤ M) (hc : Covered G M) :
    ∃ J : SimpleGraph (V ⊕ V), (∀ x y, J.Adj x y → 0 < doubleWt G M x y) ∧
      ∀ x, ∃! y, J.Adj x y := by
  obtain ⟨H,hle,ht,hh⟩ := hc
  let gap := fun x ↦ ¬∃ y, H.Adj x y
  let A : V ⊕ V → V ⊕ V → Prop := fun x y ↦ match x,y with
    | .inl u, .inl v | .inr u, .inr v => H.Adj u v
    | .inl u, .inr v | .inr u, .inl v => u = v ∧ gap u
  let J : SimpleGraph (V ⊕ V) :=
    { Adj := A
      symm := by
        constructor
        rintro (x|x) (y|y) hxy <;> simp only [A] at *
        · exact hxy.symm
        · exact ⟨hxy.1.symm,hxy.1 ▸ hxy.2⟩
        · exact ⟨hxy.1.symm,hxy.1 ▸ hxy.2⟩
        · exact hxy.symm
      loopless := ⟨by rintro (x|x) <;> exact H.loopless.irrefl x⟩ }
  have off (x y) (hxy : x = y ∧ gap x) : 0 < if x = y then M-G.degree x else 0 := by
    rw [if_pos hxy.1]
    have := (G.degree_le_maxDegree x).trans h
    have hn : G.degree x ≠ M := fun e ↦ hxy.2 (hh x e)
    omega
  refine ⟨J,?_,?_⟩
  · rintro (x|x) (y|y) hxy
    · exact show 0 < wt G x y by simp [wt,hle (show H.Adj x y from hxy)]
    · exact off x y hxy
    · exact off x y hxy
    · exact show 0 < wt G x y by simp [wt,hle (show H.Adj x y from hxy)]
  rintro (x|x)
  · by_cases g : gap x
    · refine ⟨.inr x,⟨rfl,g⟩,?_⟩
      rintro (y|y) e
      · exact (g ⟨y,e⟩).elim
      exact congrArg Sum.inr (show x = y ∧ gap x from e).1.symm
    obtain ⟨y,hy⟩ := not_not.mp g
    refine ⟨.inl y,hy,?_⟩
    rintro (z|z) e
    · exact congrArg Sum.inl (ht e hy)
    exact ((show x = z ∧ gap x from e).2 ⟨y,hy⟩).elim
  · by_cases g : gap x
    · refine ⟨.inl x,⟨rfl,g⟩,?_⟩
      rintro (y|y) e
      · exact congrArg Sum.inl (show x = y ∧ gap x from e).1.symm
      exact (g ⟨y,e⟩).elim
    obtain ⟨y,hy⟩ := not_not.mp g
    refine ⟨.inr y,hy,?_⟩
    rintro (z|z) e
    · exact ((show x = z ∧ gap x from e).2 ⟨y,hy⟩).elim
    exact congrArg Sum.inr (ht e hy)

lemma D_le (G : SimpleGraph V) (k : ℕ) (h : ∀ v, G.degree v ≤ k) : D G ≤ k :=
  G.maxDegree_le_of_forall_degree_le k h

lemma degree_mono (h : H ≤ G) (v : V) : H.degree v ≤ G.degree v := degree_le_of_le h

lemma degree_adj {x : V} (h : 0 < G.degree x) : ∃ y, G.Adj x y :=
  (G.degree_pos_iff_exists_adj x).mp h

set_option maxHeartbeats 800000 in
lemma split_of_factor (law : RegularFactor (V ⊕ V)) : DegreeSplit V := by
  intro G M k h hc hk
  let w := doubleWt G M
  have refl (x) : w x x = 0 := by cases x <;> simp [w,doubleWt,wt]
  have sym (x y) : w x y = w y x := by
    cases x <;> cases y <;> simp only [w,doubleWt,wt]
    · rw [adj_comm]
    · split <;> split <;> grind
    · split <;> split <;> grind
    · rw [adj_comm]
  obtain ⟨f,hf,hs,hr⟩ := law w M k refl sym (double_sum G h) (double_match G h hc) hk
  let l : V → V ⊕ V := Sum.inl
  let R : SimpleGraph V :=
    { Adj := fun x y ↦ 0 < f (l x) (l y)
      symm := ⟨fun x y e ↦ by rw [hs]; exact e⟩
      loopless := ⟨fun x ↦ not_lt.mpr ((hf _ _).trans (refl (l x)).le)⟩ }
  have orig (x y) : f (l x) (l y) ≤ wt G x y := hf _ _
  have le : R ≤ G := by
    intro x y e
    have hp := lt_of_lt_of_le (show 0 < f (l x) (l y) from e) (orig x y)
    by_contra hn
    simp [wt,hn] at hp
  refine ⟨R,le,D_le R k ?_, D_le (G \ R) (M-k) ?_⟩
  · intro x
    have e := hr (l x)
    rw [Fintype.sum_sum_type] at e
    rw [← wt_sum]
    refine le_trans (sum_le_sum (g := fun y ↦ f (l x) (l y)) ?_) (le_trans (Nat.le_add_right _ _) e.le)
    intro y _
    unfold wt
    split
    next hxy => exact hxy
    exact Nat.zero_le _
  · intro x
    have e := hr (l x)
    have t := double_sum G h (l x)
    rw [Fintype.sum_sum_type] at e t
    have h₁ : (∑ y, wt (G \ R) x y) + (∑ y, f (l x) (l y)) ≤ ∑ y, w (l x) (l y) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro y _
      change wt (G \ R) x y + f (l x) (l y) ≤ wt G x y
      by_cases he : (G \ R).Adj x y
      · have hn : ¬0 < f (l x) (l y) := he.2
        simp [wt,he,he.1,Nat.eq_zero_of_not_pos hn]
      simpa [wt,he] using orig x y
    rw [wt_sum] at h₁
    have h₂ : ∑ y, f (l x) (.inr y) ≤ ∑ y, w (l x) (.inr y) := sum_le_sum fun _ _ ↦ hf _ _
    unfold l w at *
    omega

set_option maxHeartbeats 800000 in
lemma flex_delete_misses (split : DegreeSplit V) {M : ℕ} (pos : 0 < M) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : a+b=M+2) (u : Finset V) (h : D G ≤ M)
    (hm : H ≤ G) (ht : Thin H)
    (hu : ∀ v, v ∈ u → ¬∃ w, H.Adj v w)
    (hc : ∀ v, G.degree v = M → (∃ w, H.Adj v w) ∨ v ∈ u) :
    Flex G a b #u := by
  induction u using Finset.induction_on generalizing G with
  | empty =>
    have cover : Covered G M := ⟨H,hm,ht,fun v hv ↦
      (hc v hv).resolve_right (notMem_empty _)⟩
    obtain ⟨R,hr,hf,hg⟩ := split G M (a-1) h cover (by omega)
    intro p q _
    exact Ach.mono (G := G) (a := a) (b := b) (p := 0) (q := 0)
      ⟨R,hr,cap_zero (by omega),cap_zero (by omega)⟩ (Nat.zero_le _) (Nat.zero_le _)
  | @insert v u hv ih =>
    rw [card_insert_of_notMem hv]
    apply Flex.restore v
    have d := degree_mono (G.deleteIncidenceSet_le v)
    have dm (x) : G.degree x ≤ M := (G.degree_le_maxDegree x).trans h
    apply ih (G := G.deleteIncidenceSet v) (D_le _ M
      (fun x ↦ (d x).trans (dm x))) _ (fun x hx ↦ hu _ (mem_insert_of_mem hx))
    · intro x hx
      have hu' := hc x (le_antisymm (dm x) (hx.ge.trans (d x)))
      by_cases he : x = v
      · subst x
        have hp := degree_adj (G := G.deleteIncidenceSet v) (x := v) (pos.trans_eq hx.symm)
        obtain ⟨w,hw⟩ := hp
        exact ((deleteIncidenceSet_adj.mp hw).2.1 rfl).elim
      exact hu'.imp_right fun hmem ↦ (mem_insert.mp hmem).resolve_left he
    · intro x y hxy
      have hn := hu v (mem_insert_self _ _)
      exact deleteIncidenceSet_adj.mpr ⟨hm hxy,fun e ↦ hn ⟨y,e ▸ hxy⟩,
        fun e ↦ hn ⟨x,e ▸ hxy.symm⟩⟩

lemma P_top (law : DegreeSplit V) (G : SimpleGraph V) :
    P G (D G+1) ≤ deficiency G := by
  by_cases h0 : D G = 0
  · apply Budget.le
    intro a b hab p q _
    have ha := hab.1
    exact (red (cap_zero (G := G) (a := a) (by omega)) hab.2.1).mono
      (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨H,hm,ht,hc⟩ := matching_bound G
  apply Budget.le
  intro a b hab p q h
  obtain ⟨ha,hb,he⟩ := hab
  apply flex_delete_misses law (Nat.pos_of_ne_zero h0) ha hb he (misses G H).toFinset le_rfl hm ht
  · intro v hv
    exact (show v ∈ misses G H from Set.mem_toFinset.mp hv).2
  · intro v hv
    by_cases e : ∃ w, H.Adj v w
    · exact .inl e
    exact .inr (Set.mem_toFinset.mpr (show v ∈ misses G H from ⟨hv,e⟩))
  · rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
    exact hc.trans h

lemma P_above (law : DegreeSplit V) (h : D G+1 < d) : P G d = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Budget.le
  intro a b hab p q _
  obtain ⟨ha,hb,he⟩ := hab
  have cover : Covered G (d-1) := by
    refine ⟨⊥,bot_le,fun _ _ _ h ↦ False.elim h,fun v hv ↦ ?_⟩
    have : G.degree v ≤ D G := G.degree_le_maxDegree v
    omega
  obtain ⟨R,hr,hf,hg⟩ := law G (d-1) (a-1) (by omega) cover (by omega)
  exact Ach.mono (G := G) (a := a) (b := b) (p := 0) (q := 0)
    ⟨R,hr,cap_zero (by omega),cap_zero (by omega)⟩ (Nat.zero_le _) (Nat.zero_le _)


lemma P_high (h : 2 * D G ≤ d) : P G d = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Budget.le
  intro a b hab p q _
  obtain ⟨ha,hb,he⟩ := hab
  by_cases e : D G < a
  · exact (red (cap_zero e) hb).mono (Nat.zero_le _) (Nat.zero_le _)
  exact (blue (cap_zero (G := G) (a := b) (by omega)) ha).mono (Nat.zero_le _) (Nat.zero_le _)

/- Simultaneous edge induction. All partial sums are bounded uniformly. -/

def Cutoff (G : SimpleGraph V) := ∀ d, D G < d → P G d = 0

def Sharp (G : SimpleGraph V) := ∀ N, Cost G N ≤ E G

structure Claims (G : SimpleGraph V) : Prop where
  one : ∀ N, Cost G N ≤ E G + 1
  spare : ∀ N, SpareCost G N ≤ E G
  two : 3 ≤ D G → 0 < deficiency G → Sharp G
  three : Profile G

def Smaller (e : ℕ) :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W), E H < e → Claims H

lemma Sharp.claims (h : Sharp G) : Claims G := by
  refine ⟨fun N ↦ (h N).trans (Nat.le_succ _),fun N ↦ le_trans ?_ (h N),
    fun _ _ ↦ h, fun K ↦ (profile_bound G K).trans (h _)⟩
  apply sum_le_sum
  intro i _
  split
  next he => subst i; exact starP_le G
  exact le_rfl

lemma sum_charge (f g : ℕ → ℕ) (N M : ℕ)
    (h : ∀ i, f i ≤ g i + 1) (h0 : ∀ i, M ≤ i → f i = 0) :
    ∑ i ∈ range N, f i ≤ (∑ i ∈ range N, g i) + M := by
  calc
    _ ≤ ∑ i ∈ range N, (g i + if i < M then 1 else 0) := by
      apply sum_le_sum
      intro i _
      split
      · exact h i
      next hn => rw [h0 i (by omega)]; omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply Nat.add_le_add_left
      have sub : (range N).filter (fun i ↦ i < M) ⊆ range M :=
        fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2
      simpa [← sum_filter] using card_le_card sub

lemma peel_claims (hD : 3 ≤ D G) (h0 : deficiency G = 0) (hz : Cutoff G)
    (ih : Smaller (E G)) : Claims G := by
  have : Nonempty V := by
    by_contra! he
    have h : D G = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  change D G = _ at hv
  let H := G.deleteIncidenceSet v
  have he : E H + D G = E G := by rw [hv]; exact E_del G v
  have ht := ih H (by omega)
  refine ⟨?_,?_,fun _ h ↦ (by omega),?_⟩
  · intro N
    have h : Cost G N ≤ Cost H N + D G :=
      sum_charge _ _ N _ (fun _ ↦ P_del v _) (fun _ _ ↦ hz _ (by omega))
    have := ht.one N
    omega
  · intro N
    have h : SpareCost G N ≤ SpareCost H N + D G := by
      apply sum_charge
      · intro i
        by_cases hi : i = 0
        · simpa only [if_pos hi] using starP_del (G := G) v
        simpa only [if_neg hi] using P_del (G := G) v (i+1)
      · intro i hi
        rw [if_neg (show i ≠ 0 by omega)]
        exact hz _ (by omega)
    have := ht.spare N
    omega
  · intro K
    cases K with
    | zero => simp
    | succ K =>
      have head : L G (K+1) 0 ≤ D G := by
        by_contra! h
        have := L_rank 0 (Nat.succ_pos _) (show D G + 1 ≤ L G (K+1) 0 from h)
        rw [hz _ (by omega)] at this
        omega
      rw [sum_range_succ']
      exact (Nat.add_le_add ((sum_le_sum fun r _ ↦ L_shift (G := G) (K := K) v r).trans
        (ht.three K)) head).trans he.le

-- A failure of the cutoff also forces positive deficiency.
def Exceptional (G : SimpleGraph V) := 0 < deficiency G ∨ ¬ Cutoff G

lemma Exceptional.positive (h : Exceptional G) :
    0 < deficiency G := by
  have split := split_of_factor (regularFactor (V ⊕ V))
  rcases h with h|h
  · exact h
  by_contra! hz
  apply h
  intro d hd
  by_cases he : d = D G+1
  · subst d
    exact Nat.eq_zero_of_le_zero ((P_top split G).trans hz)
  exact P_above split (by omega)

/- Section 4: paths and cycles. -/
def Room (G : SimpleGraph V) (k : ℕ) :=
  ∃ A : Set V, A.ncard ≤ k ∧ ∀ x y, G.Adj x y → x ∈ A

lemma Room.cap (u : Room G k) (e : k / 2 ≤ p) : Cap G 1 p := by
  obtain ⟨A,h,he⟩ := u
  exact (cap_half G le_rfl A he).mono le_rfl (by omega)

omit [Fintype V] in
lemma Room.join (u : Room G k) (w : Room H h) (e : k+h ≤ p) : Room (G ⊔ H) p := by
  obtain ⟨A,ha,hg⟩ := u
  obtain ⟨B,hb,hh⟩ := w
  exact ⟨A ∪ B,(Set.ncard_union_le _ _).trans ((Nat.add_le_add ha hb).trans e),
    fun x y hxy ↦ Or.imp (hg x y) (hh x y) hxy⟩

lemma Room.pack (u : Room G k) (hf : Pack G n) (hn : Sizes n)
    (i : Fin s) (hi : 2 ≤ n i) : 2*s+i.val+1 ≤ k := by
  obtain ⟨A,ha,hg⟩ := u
  obtain ⟨f,hf,hd⟩ := hf
  choose e he ha' using fun j ↦ (hf j).realize
  have mem (j : Fin s) (b : Fin (n j + 1)) : e j b ∈ A := by
    by_cases h : b = 0
    · subst b
      let a : Fin (n j + 1) := ⟨1,Nat.succ_le_succ (hn.2 j)⟩
      exact hg _ _ (ha' j a (by simp [a,Fin.ext_iff]))
    exact hg _ _ (ha' j b h).symm
  let g : (Σ j, Fin (n j + 1)) → A := fun ⟨j,b⟩ ↦ ⟨e j b,mem j b⟩
  have inj : Function.Injective g := by
    rintro ⟨j,b⟩ ⟨l,c⟩ h
    have eq : e j b = e l c := congrArg Subtype.val h
    have : j = l := by_contra fun hne ↦ hd j l hne _ (he j b) (eq.symm ▸ he l c)
    subst l
    rw [(e j).injective eq]
  have h := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_sigma,Fintype.card_fin,Set.fintypeCard_eq_ncard] at h
  have hh : (∑ j : Fin s, (2 + if j ≤ i then 1 else 0)) ≤ k := by
    refine (sum_le_sum ?_).trans (h.trans ha)
    intro j _
    split
    next h => have := hn.1 h; omega
    have := hn.2 j
    omega
  have eq : (univ.filter (fun j : Fin s ↦ j ≤ i)) = Iic i := by ext; simp
  rw [sum_add_distrib,← sum_filter,eq] at hh
  simp [Fin.card_Iic] at hh
  omega

/-- Red can use an extra matching unit, with at most z additional vertices. -/
def Tilt (G : SimpleGraph V) (p q z : ℕ) :=
  ∃ R ≤ G, Room R (2*(p+1)+z) ∧ Cap R 1 (p+1) ∧ Cap (G \ R) 1 q

def Fit (G : SimpleGraph V) (v p q : ℕ) :=
  ∃ i j, i+j=v ∧ p ≤ i ∧ q ≤ j ∧ Ach G 1 1 i j

def SpanTilt (G : SimpleGraph V) (v p q z : ℕ) :=
  ∀ i, p ≤ i → i+q ≤ v → Tilt G i (v-i) z

def Band (G : SimpleGraph V) (v h : ℕ) :=
  ∀ p q, p+q ≤ v → Fit G v p q ∨
    (v < p+q+2 ∧ ∃ z w, z+w < h ∧ SpanTilt G v p q z ∧ SpanTilt G v q p w)

structure Low (G : SimpleGraph V) (v z h : ℕ) : Prop where
  cap : Cap G 1 v
  band : Band G v h
  second : P G 2 ≤ z
  third : P G 3 ≤ h
  cost : v+z+h ≤ E G
  spare : starP G + z + h ≤ E G
  ratio : 3*(z+h) ≤ 2*E G

variable {v z w : ℕ}

omit [Fintype V] in
lemma Tilt.addBlue (t : Tilt G p q z) (c : Cap H 1 v) (e : q+v ≤ k) :
    Tilt (G ⊔ H) p k z := by
  obtain ⟨R,hr,u,a,b⟩ := t
  exact ⟨R,hr.trans le_sup_left,u,a,(b.join c le_rfl (.inl rfl)).mono
    (fun _ _ h ↦ Or.imp_left (fun he ↦ ⟨he,h.2⟩) h.1) e⟩

omit [Fintype V] in
lemma Tilt.addRed (t : Tilt G p q z) (c : Cap H 1 v) (r : Room H (2*v+h))
    (e : p+v = k) (e' : q ≤ x) : Tilt (G ⊔ H) k x (z+h) := by
  obtain ⟨R,hr,u,a,b⟩ := t
  refine ⟨R ⊔ H,sup_le_sup hr le_rfl,u.join r (by omega),
    (a.join c le_rfl (.inl rfl)).mono le_rfl (by omega),b.mono ?_ e'⟩
  intro i j hij
  exact ⟨(show G.Adj i j ∨ H.Adj i j from hij.1).resolve_right (fun e ↦ hij.2 (.inr e)),
    fun e ↦ hij.2 (.inl e)⟩

omit [Fintype V] in
lemma Band.side (u : Band G v h) (c : Cap H 1 k) (r : Room H (2*k+w))
    (p q : ℕ) (e : p+q ≤ v+k) (eq : k ≤ q) :
    Fit (G ⊔ H) (v+k) p q ∨ (v+k < p+q+2 ∧
      ∃ i j, i+j < h+w ∧ SpanTilt (G ⊔ H) (v+k) p q i ∧ SpanTilt (G ⊔ H) (v+k) q p j) := by
  rcases u p (q-k) (by omega) with ⟨i,j,he,hi,hj,t⟩|⟨lt,i,j,he,t,b⟩
  · left
    exact ⟨i+0,j+k,by omega,by omega,by omega,
      t.join (blue c le_rfl) le_rfl le_rfl (.inl ⟨rfl,rfl⟩)⟩
  exact .inr ⟨by omega,i,j+w,by omega,fun l hl he ↦
    (t l hl (by omega)).addBlue c (by omega),fun l hl he ↦
    (b (l-k) (by omega) (by omega)).addRed c r (by omega) (by omega)⟩

omit [Fintype V] in
lemma Band.join (u : Band G v h) (t : Band H k w) (c : Cap G 1 v) (d : Cap H 1 k)
    (r : Room G (2*v+h)) (s : Room H (2*k+w)) : Band (G ⊔ H) (v+k) (h+w) := by
  intro p q e
  by_cases eq : k ≤ q
  · exact u.side d s p q e eq
  by_cases ep : v ≤ p
  · rw [sup_comm,add_comm v k,add_comm h w]
    rcases t.side c r q p (by omega) ep with ⟨i,j,he,hi,hj,b⟩|⟨lt,i,j,he,a,b⟩
    · exact .inl ⟨j,i,by omega,hj,hi,b.swap⟩
    exact .inr ⟨by omega,j,i,by omega,b,a⟩
  exact .inl ⟨v+0,0+k,by omega,by omega,by omega,
    (red c le_rfl).join (blue d le_rfl) le_rfl le_rfl (.inl ⟨rfl,rfl⟩)⟩

omit [Fintype V] in
lemma Tilt.restore (x : V) (t : Tilt (G.deleteIncidenceSet x) p q z) (e : q+1 ≤ k) :
    Tilt G p k z := by
  obtain ⟨R,hr,u,a,b⟩ := t
  exact ⟨R,hr.trans (G.deleteIncidenceSet_le x),u,a,(Cap.restore (G := G \ R) x b
    (fun _ _ h hx hy ↦ ⟨deleteIncidenceSet_adj.mpr ⟨h.1,hx,hy⟩,h.2⟩)).mono le_rfl e⟩

omit [Fintype V] in
lemma Band.restore (x : V) (u : Band (G.deleteIncidenceSet x) v h)
    (c : Cap G 1 (v+1)) : Band G (v+1) h := by
  intro p q e
  by_cases hp : p = 0
  · exact .inl ⟨0,v+1,by omega,by omega,by omega,blue c le_rfl⟩
  by_cases hq : q = 0
  · exact .inl ⟨v+1,0,by omega,by omega,by omega,red c le_rfl⟩
  rcases u (p-1) (q-1) (by omega) with ⟨i,j,he,hi,hj,t⟩|⟨lt,i,j,he,t,b⟩
  · by_cases ep : p ≤ i
    · exact .inl ⟨i,j+1,by omega,ep,by omega,t.restore x⟩
    exact .inl ⟨i+1,j,by omega,by omega,by omega,(t.swap.restore x).swap⟩
  exact .inr ⟨by omega,i,j,he,fun l hl he ↦
    (t l (by omega) (by omega)).restore x (by omega),fun l hl he ↦
    (b l (by omega) (by omega)).restore x (by omega)⟩


omit [Fintype V] in
lemma Spare.join (u : Spare G h) (t : Spare H k) : Spare (G ⊔ H) (h+k) := by
  intro p q e
  let a := min p (h+2)
  let b := h+2-a
  have ea : a ≤ p := min_le_left _ _
  have eb : b ≤ q := by unfold b a; omega
  obtain ⟨i,j,he,hi,hj,r⟩ := u a b (by unfold b a; omega)
  obtain ⟨l,m,eq,hl,hm,s⟩ := t (p-a+i) (q-b+j) (by unfold b a; omega)
  exact ⟨l,m,eq,by omega,by omega,
    (r.join s le_rfl le_rfl (.inl ⟨rfl,rfl⟩)).mono (by omega) (by omega)⟩

omit [Fintype V] in
lemma Band.flex (u : Band G v h) : Flex G 1 1 (v+1) := by
  intro p q e
  rcases u (min (p-1) v) (v-min (p-1) v) (by omega) with
    ⟨i,j,he,hi,hj,r⟩|⟨_,z,w,_,a,b⟩
  · exact r.mono (by omega) (by omega)
  by_cases hp : p = 0
  · obtain ⟨R,hr,_,c,d⟩ := b v (by omega) (by omega)
    exact (show Ach G 1 1 (v+1) (v-v) from ⟨R,hr,c,d⟩).swap.mono (by omega) (by omega)
  obtain ⟨R,hr,_,c,d⟩ := a (min (p-1) v) le_rfl (by omega)
  exact Ach.mono ⟨R,hr,c,d⟩ (by omega) (by omega)

lemma Tilt.obstruction (u : Tilt G (s-1) (t-1) z) (hf : Force G n m)
    (hn : Sizes n) (hm : Sizes m) (i : Fin s) (j : Fin t) (hi : 2 ≤ n i) : i.val < z := by
  obtain ⟨R,hr,r,_,c⟩ := u
  rcases hf R hr with a|b
  · have := r.pack a hn i hi
    omega
  have jt := j.isLt
  have := c.initial b hm ⟨t-1,by omega⟩ (hm.2 _)
  simp only at this
  omega

lemma Band.diagonal (u : Band G v h) (hd : D G ≤ 2)
    (e : v < K) : L G K (h-1) ≤ 2 := by
  apply L_le
  rintro d ⟨s,t,n,m,i,j,hn,hm,hf,hk,he,rfl⟩
  have upperAll {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} (f : Force G n m)
      (hm : Sizes m) (i : Fin s) (j : Fin t) : n i ≤ 2 := by
    rcases f G le_rfl with ⟨g,hg,_⟩|b
    · exact (hg i).le_D.trans hd
    have := (cap_empty 1 le_rfl).initial (by simpa using b : Pack ⊥ m) hm j (hm.2 _)
    omega
  have ni := upperAll hf hm i j
  have mj := upperAll hf.swap hn j i
  by_contra! hgt
  have kv : K ≤ v+1 := by
    by_contra! hn'
    have := u.flex (s-1) (t-1) (by omega)
    obtain ⟨R,hr,a,b⟩ := this
    rcases hf R hr with g|g
    · have := a.initial g hn ⟨s-1,by omega⟩ (hn.2 _)
      simp only at this
      omega
    have := b.initial g hm ⟨t-1,by omega⟩ (hm.2 _)
    simp only at this
    omega
  rcases u (s-1) (t-1) (by omega) with ⟨p,q,eq,ep,eq',R,hr,a,b⟩|⟨_,z,w,lt,a,b⟩
  · rcases hf R hr with g|g
    · have := a.initial g hn ⟨s-1,by omega⟩ (hn.2 _)
      simp only at this
      omega
    have := b.initial g hm ⟨t-1,by omega⟩ (hm.2 _)
    simp only at this
    omega
  have A := a (s-1) le_rfl (by omega)
  have B := b (t-1) le_rfl (by omega)
  rw [show v-(s-1) = t-1 by omega] at A
  rw [show v-(t-1) = s-1 by omega] at B
  have := A.obstruction hf hn hm i j (by omega)
  have := B.obstruction hf.swap hm hn j i (by omega)
  omega

lemma sum_three (f : ℕ → ℕ) (N : ℕ) (hz : ∀ i, 3 ≤ i → f i = 0) :
    ∑ i ∈ range N, f i ≤ f 0 + f 1 + f 2 := by
  have he : ∑ i ∈ range (max N 3), f i = ∑ i ∈ range 3, f i := by
    symm
    exact sum_subset (range_mono (le_max_right _ _)) fun i _ hi ↦ hz i (by simpa using hi)
  have hh := sum_le_sum_of_subset (f := f) (range_mono (le_max_left N 3))
  rw [he] at hh
  simpa [sum_range_succ] using hh

lemma Low.claims (u : Low G v z h) (hd : D G ≤ 2) : Claims G := by
  have b1 : P G 1 ≤ v+1 := by
    apply Budget.le
    rintro a b ⟨ha,hb,e⟩
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact u.band.flex
  have hz : ∀ i, 3 ≤ i → P G (i+1) = 0 := fun i hi ↦ P_high (by omega)
  have c := u.cost
  have y := u.second
  have t := u.third
  refine ⟨fun N ↦ (sum_three (fun i ↦ P G (i+1)) N hz).trans ?_,?_,by omega,?_⟩
  · change P G 1 + P G 2 + P G 3 ≤ _
    omega
  · intro N
    refine (sum_three (fun i ↦ if i = 0 then starP G else P G (i+1)) N ?_).trans ?_
    · intro i hi
      simp [show i ≠ 0 by omega,hz i hi]
    change starP G + P G 2 + P G 3 ≤ _
    have := u.spare
    omega
  intro K
  have rank (r d) (hd : 1 ≤ d) (hl : d ≤ L G K r) := L_rank r hd hl
  have dd : ∀ r, L G K r ≤ 3 := by
    intro r
    by_contra! g
    have := rank r 4 (by omega) g
    have hh : P G 4 = 0 := hz 3 le_rfl
    omega
  have estimate (l j : ℕ) (hl : ∀ r, r < K → 1 ≤ L G K r → r < l)
      (hj : ∀ r, 3 ≤ L G K r → r < j) (cost : l+z+j ≤ E G) :
      ∑ r ∈ range K, L G K r ≤ E G := by
    have est (m : ℕ) : (∑ r ∈ range K, if r < m then 1 else 0) ≤ m := by
      have sub : (range K).filter (fun r ↦ r < m) ⊆ range m :=
        fun _ hr ↦ mem_range.mpr (mem_filter.mp hr).2
      simpa [← sum_filter] using card_le_card sub
    have dom (r : ℕ) (hr : r ∈ range K) : L G K r ≤ (if r < l then 1 else 0) +
        (if r < z then 1 else 0) + (if r < j then 1 else 0) := by
      have a := hl r (mem_range.mp hr)
      have b : 2 ≤ L G K r → r < z := fun e ↦ (rank r 2 (by omega) e).trans_le y
      have d := hj r
      have := dd r
      split_ifs <;> omega
    refine le_trans (sum_le_sum dom) ?_
    rw [sum_add_distrib,sum_add_distrib]
    exact (Nat.add_le_add (Nat.add_le_add (est l) (est z)) (est j)).trans cost
  by_cases hv : K ≤ v
  · exact estimate v h (fun _ hr _ ↦ hr.trans_le hv)
      (fun r l ↦ (rank r 3 (by omega) l).trans_le t) c
  by_cases he : h = 0
  · have bv : P G 1 ≤ v := by
      apply Budget.le
      rintro a b ⟨ha,hb,e⟩ p q hp
      obtain rfl : a = 1 := by omega
      obtain rfl : b = 1 := by omega
      rcases u.band (min p v) (v-min p v) (by omega) with ⟨i,j,eq,hi,hj,g⟩|⟨_,l,m,lt,_⟩
      · exact g.mono (by omega) (by omega)
      omega
    exact estimate v h (fun r _ l ↦ (rank r 1 le_rfl l).trans_le bv)
      (fun r l ↦ (rank r 3 (by omega) l).trans_le t) c
  have diag := u.band.diagonal hd (by omega : v < K)
  refine estimate (v+1) (h-1) (fun r _ l ↦ (rank r 1 le_rfl l).trans_le b1) ?_ (by omega)
  intro r g
  by_contra! hr
  have := L_antitone G K (show h-1 ≤ r from hr)
  omega


/-- An edge simple trail. Its endpoints can coincide. -/
def stepEdge (f : ℕ → V) (i : ℕ) := s(f i, f (i+1))

structure Trail (G : SimpleGraph V) (f : ℕ → V) (N : ℕ) : Prop where
  link : ∀ i, i < N → G.Adj (f i) (f (i+1))
  inj : ∀ i j, i < N → j < N → stepEdge f i = stepEdge f j → i = j

variable {f : ℕ → V} {N : ℕ}

def track (f : ℕ → V) (N : ℕ) (A : ℕ → Prop) : SimpleGraph V :=
  fromRel fun x y ↦ ∃ i, i < N ∧ A i ∧ f i = x ∧ f (i+1) = y

def route (f : ℕ → V) (N : ℕ) := track f N (fun _ ↦ True)

omit [Fintype V] in
lemma track_iff {A : ℕ → Prop} {x y : V} :
    (track f N A).Adj x y ↔ x ≠ y ∧ ∃ i, i < N ∧ A i ∧ stepEdge f i = s(x,y) := by
  constructor
  · rintro ⟨h,⟨i,hi,a,rfl,rfl⟩|⟨i,hi,a,rfl,rfl⟩⟩
    · exact ⟨h,i,hi,a,rfl⟩
    exact ⟨h,i,hi,a,Sym2.eq_swap⟩
  rintro ⟨h,i,hi,a,e⟩
  refine ⟨h,?_⟩
  rcases Sym2.eq_iff.mp e with g|g
  · exact .inl ⟨i,hi,a,g.1,g.2⟩
  exact .inr ⟨i,hi,a,g.1,g.2⟩

omit [Fintype V] in
lemma Trail.sub (u : Trail G f N) : route f N ≤ G := by
  intro x y e
  rcases e.2 with ⟨i,hi,_,rfl,rfl⟩|⟨i,hi,_,rfl,rfl⟩
  · exact u.link _ hi
  exact (u.link _ hi).symm

lemma Trail.length_le (u : Trail G f N) : N ≤ E (route f N) := by
  let g : Fin N → Sym2 V := fun i ↦ stepEdge f i
  have inj : Function.Injective g :=
    fun i j h ↦ Fin.ext (u.inj _ _ i.isLt j.isLt h)
  have sub : g '' Set.univ ⊆ (route f N).edgeSet := by
    rintro _ ⟨i,_,rfl⟩
    exact track_iff.mpr ⟨(u.link _ i.isLt).ne,i,i.isLt,trivial,rfl⟩
  have := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_fin] at this
  exact this

lemma Trail.bound (u : Trail G f N) : N ≤ E G :=
  u.length_le.trans (Set.ncard_le_ncard (by
    rintro ⟨x,y⟩ h
    exact u.sub h))

lemma two_neighbors (hd : D G ≤ 2) {a b c x : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c) (ne : a ≠ b) :
    c = a ∨ c = b := by
  by_contra! h
  have sub : ({c,a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_neighborFinset]
    rcases hi with rfl|rfl|rfl <;> assumption
  have hh := (card_le_card sub).trans ((card_neighborFinset_eq_degree G x).le.trans
    ((G.degree_le_maxDegree x).trans hd))
  simp [h.1,h.2,ne] at hh

lemma Trail.inside (u : Trail G f N) (hd : D G ≤ 2) {i : ℕ}
    (hi : 0 < i) (hn : i < N) {y : V} (hy : G.Adj (f i) y) :
    s(f i,y) = stepEdge f (i-1) ∨ s(f i,y) = stepEdge f i := by
  have e : i-1+1 = i := by omega
  have l := u.link (i-1) (by omega)
  rw [e] at l
  have ne : f (i-1) ≠ f (i+1) := by
    intro h
    have := u.inj (i-1) i (by omega) hn (by unfold stepEdge; rw [e,h,Sym2.eq_swap])
    omega
  rcases two_neighbors hd l.symm (u.link i hn) hy ne with rfl|rfl
  · left
    unfold stepEdge
    rw [e,Sym2.eq_swap]
  exact .inr rfl

lemma Trail.distinct (u : Trail G f N) (hd : D G ≤ 2) {i j : ℕ}
    (hi : i < j) (hj : j ≤ N) (eq : f i = f j) : i = 0 ∧ j = N := by
  have gap : i+1 < j := by
    by_contra! h
    exact (u.link i (by omega)).ne (by rwa [show i+1 = j by omega])
  constructor
  · by_contra! h
    have l := (u.link (j-1) (by omega)).symm
    rw [show j-1+1 = j by omega,← eq] at l
    have e : stepEdge f (j-1) = s(f i,f (j-1)) := by
      unfold stepEdge
      rw [show j-1+1 = j by omega,eq,Sym2.eq_swap]
    rcases u.inside hd (by omega : 0 < i) (by omega) l with a|a
    · have := u.inj _ _ (by omega) (by omega) (e.trans a)
      omega
    have := u.inj _ _ (by omega) (by omega) (e.trans a)
    omega
  by_contra! h
  have l := u.link i (by omega)
  rw [eq] at l
  have e : stepEdge f i = s(f j,f (i+1)) := by unfold stepEdge; rw [eq]
  rcases u.inside hd (by omega : 0 < j) (by omega) l with a|a
  · have := u.inj _ _ (by omega) (by omega) (e.trans a)
    omega
  have := u.inj _ _ (by omega) (by omega) (e.trans a)
  omega

lemma longest (G : SimpleGraph V) (hne : ∃ x y, G.Adj x y) (hd : D G ≤ 2) :
    ∃ f N, 0 < N ∧ Trail G f N ∧ Separated (route f N) (G \ route f N) := by
  let S := (range (E G+1)).filter (fun k ↦ ∃ f, Trail G f k)
  have mem {k : ℕ} {f : ℕ → V} (u : Trail G f k) : k ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u.bound),f,u⟩
  obtain ⟨x,y,xy⟩ := hne
  have one : 1 ∈ S := by
    apply mem (f := fun i ↦ if i = 0 then x else y)
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using xy
    intros
    omega
  let N := S.max' ⟨1,one⟩
  have pos : 0 < N := le_max' S 1 one
  obtain ⟨f,u⟩ := (mem_filter.mp (S.max'_mem ⟨1,one⟩)).2
  change Trail G f N at u
  refine ⟨f,N,pos,u,?_⟩
  intro a b c h g
  have atV : ∃ i, i ≤ N ∧ f i = a := by
    rcases h.2 with ⟨i,hi,_,rfl,rfl⟩|⟨i,hi,_,rfl,rfl⟩
    · exact ⟨i,by omega,rfl⟩
    exact ⟨i+1,hi,rfl⟩
  obtain ⟨i,hi,rfl⟩ := atV
  have out (j) (hj : j < N) : stepEdge f j ≠ s(f i,c) :=
    fun e ↦ g.2 (track_iff.mpr ⟨g.1.ne,j,hj,trivial,e⟩)
  have no {F : ℕ → V} (t : Trail G F (N+1)) : False :=
    (Nat.not_succ_le_self N) (le_max' S _ (mem t))
  by_cases l : i = 0
  · subst i
    let F : ℕ → V := fun j ↦ if j = 0 then c else f (j-1)
    have suc (j) : stepEdge F (j+1) = stepEdge f j := by simp [stepEdge,F]
    have zero : stepEdge F 0 = s(f 0,c) := by exact Sym2.eq_swap
    apply no (F := F)
    constructor
    · rintro (_|j) hj
      · exact g.1.symm
      simpa [F] using u.link j (by omega)
    rintro (_|j) (_|k) hj hk eq
    · rfl
    · rw [zero,suc] at eq
      exact (out k (by omega) eq.symm).elim
    · rw [suc,zero] at eq
      exact (out j (by omega) eq).elim
    rw [suc,suc] at eq
    exact congrArg Nat.succ (u.inj _ _ (by omega) (by omega) eq)
  by_cases r : i = N
  · subst i
    let F : ℕ → V := fun j ↦ if j ≤ N then f j else c
    have old (j) (hj : j < N) : stepEdge F j = stepEdge f j := by
      simp [stepEdge,F,hj.le,show j+1 ≤ N from hj]
    have last : stepEdge F N = s(f N,c) := by simp [stepEdge,F]
    apply no (F := F)
    constructor
    · intro j hj
      by_cases e : j = N
      · subst j
        simpa [F] using g.1
      simpa [F,show j ≤ N by omega,show j+1 ≤ N by omega] using u.link j (by omega)
    intro j k hj hk eq
    by_cases ej : j = N
    · subst j
      by_contra! h
      rw [last,old k (by omega)] at eq
      exact out k (by omega) eq.symm
    rw [old j (by omega)] at eq
    by_cases ek : k = N
    · subst k
      rw [last] at eq
      exact (out j (by omega) eq).elim
    rw [old k (by omega)] at eq
    exact u.inj _ _ (by omega) (by omega) eq
  rcases u.inside hd (by omega : 0 < i) (by omega) g.1 with e|e
  · exact out _ (by omega) e.symm
  exact out _ (by omega) e.symm


lemma P_remove (G : SimpleGraph V) (S : Finset V) (d : ℕ)
    (base : ∀ H : SimpleGraph V, H ≤ G → (∀ x y, H.Adj x y → x ∉ S) → Budget H d 0) :
    P G d ≤ #S := by
  induction S using Finset.induction_on generalizing G with
  | empty => simpa using (base G le_rfl (by simp)).le
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx]
    apply (P_del x d).trans
    refine Nat.add_le_add_right (ih _ ?_) _
    intro H hs ho
    apply base H (hs.trans (G.deleteIncidenceSet_le x))
    intro i j e hi
    rcases mem_insert.mp hi with rfl|h
    · exact (deleteIncidenceSet_adj.mp (hs e)).2.1 rfl
    exact ho _ _ e h

lemma cap_unique (u : ∀ x y z, G.Adj x y → G.Adj x z → y = z) : Cap G 2 0 := by
  apply cap_zero
  apply Nat.lt_succ_of_le
  apply D_le
  intro x
  rw [← card_neighborFinset_eq_degree]
  exact card_le_one.mpr fun i hi j hj ↦
    u x i j ((mem_neighborFinset _ _ _).mp hi) ((mem_neighborFinset _ _ _).mp hj)

lemma Trail.sparse (u : Trail G f N) (hd : D G ≤ 2) (A : ℕ → Prop)
    (sub : ∀ x y, H.Adj x y → ∃ i, i < N ∧ A i ∧ stepEdge f i = s(x,y))
    (sep : ∀ i j, i < j → j < N → A i → A j →
      i+1 < j ∧ (i = 0 → j+1 = N → f 0 ≠ f N)) : Cap H 2 0 := by
  apply cap_unique
  have dis (i j : ℕ) (h : i < j) (hj : j < N) (a : A i) (b : A j)
      (x : V) (hi : f i = x ∨ f (i+1) = x) (he : f j = x ∨ f (j+1) = x) : False := by
    obtain ⟨lt,ne⟩ := sep i j h hj a b
    rcases hi with rfl|rfl <;> rcases he with e|e
    · have := u.distinct hd (by omega : i < j) hj.le e.symm
      omega
    · obtain ⟨rfl,eq⟩ := u.distinct hd (by omega : i < j+1) hj e.symm
      exact ne rfl eq (by rw [← eq,e])
    · have := u.distinct hd lt hj.le e.symm
      omega
    have := u.distinct hd (by omega : i+1 < j+1) hj e.symm
    omega
  intro x y z hy hz
  obtain ⟨i,hi,a,e⟩ := sub _ _ hy
  obtain ⟨j,hj,b,g⟩ := sub _ _ hz
  have endpt {l : ℕ} {v : V} (e : stepEdge f l = s(x,v)) : f l = x ∨ f (l+1) = x := by
    rcases Sym2.eq_iff.mp e with h|h
    · exact .inl h.1
    exact .inr h.2
  rcases lt_trichotomy i j with h|rfl|h
  · exact (dis i j h hj a b x (endpt e) (endpt g)).elim
  · rcases Sym2.eq_iff.mp (e.symm.trans g) with h|h
    · exact h.2
    exact (hz.ne h.1).elim
  exact (dis j i h hi b a x (endpt g) (endpt e)).elim

lemma Trail.second (u : Trail G f N) (hd : D G ≤ 2) (l k : ℕ)
    (hl : l ≤ 2) (hk : N ≤ l+3*k) (endEq : N = l+3*k → f 0 = f N)
    (wrap : f 0 = f N → l = 0 ∧ 0 < k) : P (route f N) 2 ≤ k := by
  let S := (range k).image fun i ↦ f (l+3*i)
  have size : #S ≤ k := card_image_le.trans (card_range k).le
  refine (P_remove _ S _ ?_).trans size
  intro H hs ho
  let A := fun i ↦ f i ∉ S ∧ f (i+1) ∉ S
  have occ (i : ℕ) (hi : i < k) : f (l+3*i) ∈ S :=
    mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  have nz (i : ℕ) (hi : i < l+3*k) (h : f i ∉ S) : i < l ∨ (i-l)%3 ≠ 0 := by
    by_contra! e
    exact h (by simpa only [show l+3*((i-l)/3) = i by omega] using occ ((i-l)/3) (by omega))
  have c : Cap H 2 0 := by
    apply u.sparse hd A
    · intro x y e
      obtain ⟨_,i,hi,_,eq⟩ := track_iff.mp (hs e)
      refine ⟨i,hi,?_,eq⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ho _ _ e,ho _ _ e.symm⟩
      exact ⟨ho _ _ e.symm,ho _ _ e⟩
    intro i j hij hj a b
    have first := nz i (by omega) a.1
    have mid := nz j (by omega) b.1
    have tail : j+1 < l+3*k → j+1 < l ∨ (j+1-l)%3 ≠ 0 := fun h ↦ nz _ h b.2
    have final (h : j+1 = N) (e : f 0 = f N) : False := by
      have wh := wrap e
      have mem := occ 0 wh.2
      simp only [wh.1,mul_zero,add_zero] at mem
      exact b.2 (by rw [h,← e]; exact mem)
    constructor
    · by_contra! g
      have eq : j+1 = N := by omega
      exact final eq (endEq (by omega))
    exact fun _ e h ↦ final e h
  rintro a b ⟨ha,hb,he⟩ p q _
  rcases show (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (red c le_rfl).mono (Nat.zero_le _) (Nat.zero_le _)
  exact (blue c le_rfl).mono (Nat.zero_le _) (Nat.zero_le _)

lemma Trail.third (u : Trail G f N) (hd : D G ≤ 2) (k : ℕ)
    (wrap : f 0 = f N → N%2 = 1 → 1 ≤ k) : P (route f N) 3 ≤ k := by
  let S := (range k).image fun _ ↦ f 0
  have size : #S ≤ k := card_image_le.trans (card_range k).le
  refine (P_remove _ S _ ?_).trans size
  intro H hs ho
  have bound : D H ≤ 2 :=
    D_le _ _ fun x ↦ (degree_mono (hs.trans u.sub) x).trans ((G.degree_le_maxDegree x).trans hd)
  rintro a b ⟨ha,hb,he⟩ p q _
  by_cases h : 3 ≤ a
  · exact (red (cap_zero (G := H) (a := a) (by omega)) hb).mono (Nat.zero_le _) (Nat.zero_le _)
  by_cases g : 3 ≤ b
  · exact (blue (cap_zero (G := H) (a := b) (by omega)) ha).mono (Nat.zero_le _) (Nat.zero_le _)
  obtain rfl : a = 2 := by omega
  obtain rfl : b = 2 := by omega
  let R := H ⊓ track f N (fun i ↦ i%2 = 0)
  have alt (J : SimpleGraph V) (le : J ≤ H) (l : ℕ)
      (par : ∀ x y, J.Adj x y → ∃ i, i < N ∧ i%2 = l ∧ stepEdge f i = s(x,y)) :
      Cap J 2 0 := by
    apply u.sparse hd (fun i ↦ i%2 = l ∧ f i ∉ S)
    · intro x y e
      obtain ⟨i,hi,hp,eq⟩ := par _ _ e
      refine ⟨i,hi,⟨hp,?_⟩,eq⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ho _ _ (le e)
      exact ho _ _ (le e).symm
    rintro i j hij hj ⟨pi,si⟩ ⟨pj,_⟩
    refine ⟨by omega,?_⟩
    rintro rfl e h
    exact si (mem_image.mpr ⟨0,mem_range.mpr (wrap h (by omega)),rfl⟩)
  refine Ach.mono (p := 0) (q := 0) ⟨R,inf_le_left,alt R inf_le_left 0 ?_,
    alt (H \ R) sdiff_le 1 ?_⟩ (Nat.zero_le _) (Nat.zero_le _)
  · exact fun _ _ e ↦ (track_iff.mp e.2).2
  intro x y e
  obtain ⟨ne,i,hi,_,eq⟩ := track_iff.mp (hs e.1)
  refine ⟨i,hi,?_,eq⟩
  by_contra! h
  exact e.2 ⟨e.1,track_iff.mpr ⟨ne,i,hi,by omega,eq⟩⟩


omit [Fintype V] in
lemma room_image (f : ℕ → V) (l k : ℕ)
    (h : ∀ x y, G.Adj x y → ∃ i, l ≤ i ∧ i < l+k ∧ f i = x) : Room G k := by
  let g : Fin k → V := fun i ↦ f (l+i.val)
  refine ⟨g '' Set.univ,(Set.ncard_image_le).trans ?_,?_⟩
  · simp [Nat.card_eq_fintype_card]
  intro x y e
  obtain ⟨i,hi,hj,rfl⟩ := h _ _ e
  refine ⟨⟨i-l,by omega⟩,Set.mem_univ _,?_⟩
  change f (l+(i-l)) = f i
  rw [Nat.add_sub_of_le hi]

omit [Fintype V] in
lemma route_cut (f : ℕ → V) (N l : ℕ) (hl : l ≤ N) :
    ∃ R ≤ route f N, Room R (l+1) ∧ Room (route f N \ R) (N+1-l) := by
  let R := track f N (fun i ↦ i < l)
  refine ⟨R,?_,room_image f 0 _ ?_,room_image f l _ ?_⟩
  · intro x y e
    obtain ⟨ne,i,hi,_,eq⟩ := track_iff.mp e
    exact track_iff.mpr ⟨ne,i,hi,trivial,eq⟩
  · intro x y e
    rcases e.2 with ⟨i,hi,h,rfl,rfl⟩|⟨i,hi,h,rfl,rfl⟩
    · exact ⟨i,by omega,by omega,rfl⟩
    exact ⟨i+1,by omega,by omega,rfl⟩
  intro x y e
  obtain ⟨ne,i,hi,_,eq⟩ := track_iff.mp e.1
  have h : l ≤ i := le_of_not_gt fun g ↦ e.2 (track_iff.mpr ⟨ne,i,hi,g,eq⟩)
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,by omega,by omega,rfl⟩
  exact ⟨i+1,by omega,by omega,rfl⟩

omit [Fintype V] in
lemma route_room (f : ℕ → V) (N k : ℕ) (le : N ≤ k) (eq : N = k → f 0 = f N) :
    Room (route f N) k := by
  apply room_image f 0
  intro x y e
  rcases e.2 with ⟨i,hi,_,rfl,rfl⟩|⟨i,hi,_,rfl,rfl⟩
  · exact ⟨i,by omega,by omega,rfl⟩
  by_cases h : i+1 < k
  · exact ⟨i+1,by omega,by omega,rfl⟩
  exact ⟨0,by omega,by omega,by rw [show i+1=N by omega]; exact eq (by omega)⟩

lemma route_flex (f : ℕ → V) (N : ℕ) : Flex (route f N) 1 1 ((N+1)/2) := by
  intro p q e
  by_cases h : 2*p ≤ N
  · obtain ⟨R,hr,a,b⟩ := route_cut f N (2*p) h
    exact ⟨R,hr,a.cap (by omega),b.cap (by omega)⟩
  exact (red ((route_room f N (N+1) (by omega) (by omega)).cap (by omega : (N+1)/2 ≤ p))
    le_rfl).mono le_rfl (Nat.zero_le _)

omit [Fintype V] in
lemma Flex.band (a : Flex G 1 1 v) (h : ℕ) : Band G v h := by
  intro p q e
  exact .inl ⟨p,v-p,by omega,le_rfl,by omega,a _ _ (by omega)⟩

lemma odd_band (f : ℕ → V) (N : ℕ) (odd : N%2 = 1) (sm : N/2 ≤ 3)
    (c : Cap (route f N) 1 (N/2)) : Band (route f N) (N/2) 1 := by
  have t (i : ℕ) (hi : i ≤ N/2) : Tilt (route f N) i (N/2-i) 0 := by
    obtain ⟨R,hr,r,b⟩ := route_cut f N (2*i+1) (by omega)
    rw [show 2*i+1+1 = 2*(i+1)+0 by omega] at r
    exact ⟨R,hr,r,r.cap (by omega),b.cap (by omega)⟩
  intro p q e
  by_cases h : N/2 < p+q+2
  · exact .inr ⟨h,0,0,by omega,fun i _ hi ↦ t i (by omega),fun i _ hi ↦ t i (by omega)⟩
  by_cases hp : p = 0
  · exact .inl ⟨0,N/2,by omega,by omega,by omega,blue c le_rfl⟩
  exact .inl ⟨N/2,0,by omega,by omega,by omega,red c le_rfl⟩

omit [Fintype V] in
lemma starP_flex (u : Flex G 1 1 v) : starP G ≤ v :=
  Nat.sInf_le (s := {k | Spare G k}) (spare_of_flex u)

omit [Fintype V] in
lemma starP_small (u : Cap G 1 v) (hv : v ≤ 3) : starP G ≤ v := by
  apply Nat.sInf_le (s := {k | Spare G k})
  change Spare G v
  intro p q hp
  by_cases h : v ≤ p
  · exact ⟨2-min q 2,min q 2,by omega,by omega,by omega,
      (red u le_rfl).mono (by omega) (by omega)⟩
  exact ⟨min p 2,2-min p 2,by omega,by omega,by omega,
    (blue u le_rfl).mono (by omega) (by omega)⟩

/-- Extra two-edge paths can be appended after any troublesome cycle. -/
def Carries (G : SimpleGraph V) (v h : ℕ) :=
  ∀ (J : SimpleGraph V) (k w : ℕ), Cap J 1 k → Room J (2*k+w) → Band J k w →
    Band (J ⊔ G) (k+v) (w+h)

omit [Fintype V] in
lemma Band.carries (b : Band G v h) (c : Cap G 1 v) (r : Room G (2*v+h)) :
    Carries G v h := fun _ _ _ d s a ↦ a.join b d c s r

omit [Fintype V] in
lemma Band.unit (b : Band G v h) (d : Cap G 1 v) (c : Cap H 1 1) : Band (G ⊔ H) (v+1) h := by
  intro p q e
  by_cases hp : p = 0
  · exact .inl ⟨0,v+1,by omega,by omega,by omega,blue (d.join c le_rfl (.inl rfl)) le_rfl⟩
  by_cases hq : q = 0
  · exact .inl ⟨v+1,0,by omega,by omega,by omega,red (d.join c le_rfl (.inl rfl)) le_rfl⟩
  rcases b (p-1) (q-1) (by omega) with ⟨i,j,he,hi,hj,t⟩|⟨lt,i,j,he,t,a⟩
  · by_cases ep : p ≤ i
    · exact .inl ⟨i+0,j+1,by omega,by omega,by omega,
        t.join (blue c le_rfl) le_rfl le_rfl (.inl ⟨rfl,rfl⟩)⟩
    exact .inl ⟨i+1,j+0,by omega,by omega,by omega,
      t.join (red c le_rfl) le_rfl le_rfl (.inl ⟨rfl,rfl⟩)⟩
  exact .inr ⟨by omega,i,j,he,fun l hl he ↦
    (t l (by omega) (by omega)).addBlue c (by omega),fun l hl he ↦
    (a l (by omega) (by omega)).addBlue c (by omega)⟩


lemma Trail.low (u : Trail G f N) (hd : D G ≤ 2) (pos : 0 < N) :
    ∃ v z h, Low (route f N) v z h ∧ (Room (route f N) (2*v+h) ∨ v = 1 ∧ h = 0) := by
  have len := u.length_le
  have flex := route_flex f N
  have sp := starP_flex flex
  by_cases cl : f 0 = f N
  · have size : 3 ≤ N := by
      by_contra! he
      by_cases eq : N = 1
      · subst N
        exact (u.link 0 (by omega)).ne cl
      obtain rfl : N = 2 := by omega
      have := u.inj 0 1 (by omega) (by omega) (by
        change s(f 0,f 1) = s(f 1,f 2)
        rw [cl,Sym2.eq_swap])
      omega
    have s₂ := u.second hd 0 ((N+2)/3) (by omega) (by omega) (fun _ ↦ cl) (by omega)
    have s₃ := u.third hd (N%2) (by omega)
    by_cases short : N%2 = 1 ∧ N/2 ≤ 3
    · have r := route_room f N (2*(N/2)+1) (by omega) (fun _ ↦ cl)
      have c := r.cap (by omega : (2*(N/2)+1)/2 ≤ N/2)
      have := starP_small c short.2
      have smallCases : N = 3 ∨ N = 5 ∨ N = 7 := by omega
      exact ⟨N/2,(N+2)/3,1,⟨c,odd_band f N short.1 short.2 c,s₂,by omega,by omega,
        by omega,by omega⟩,.inl r⟩
    have dich : N%2 = 0 ∨ 9 ≤ N := by omega
    have r := route_room f N (2*((N+1)/2)+N%2) (by omega) (fun _ ↦ cl)
    have c := (route_room f N N le_rfl (fun _ ↦ cl)).cap (by omega : N/2 ≤ (N+1)/2)
    exact ⟨(N+1)/2,(N+2)/3,N%2,⟨c,flex.band _,s₂,s₃,by omega,by omega,by omega⟩,.inl r⟩
  have s₂ := u.second hd 2 ((N+1)/3) (by omega) (by omega) (by omega) (fun h ↦ (cl h).elim)
  have s₃ := u.third hd 0 (fun h ↦ (cl h).elim)
  let h := if N = 2 then 0 else (N+1)%2
  have hh : h = 0 ∧ N = 2 ∨ h = (N+1)%2 ∧ N ≠ 2 := by unfold h; split <;> omega
  have c := (route_room f N (N+1) (by omega) (by omega)).cap le_rfl
  refine ⟨(N+1)/2,(N+1)/3,h,⟨c,flex.band _,s₂,by omega,by omega,by omega,by omega⟩,?_⟩
  by_cases e : N = 2
  · exact .inr (by omega)
  exact .inl (route_room f N _ (by omega) (by omega))

lemma P_join (e : Separated G H) (d : ℕ) : P (G ⊔ H) d ≤ P G d + P H d := by
  apply Budget.le
  intro a b s
  exact (budget_P G d _ _ s).join (budget_P H d _ _ s) s.1 s.2.1 (.inr e)

lemma E_join (e : Separated G H) : E (G ⊔ H) = E G + E H := by
  have eq : (G ⊔ H).edgeSet = G.edgeSet ∪ H.edgeSet := by
    ext ⟨x,y⟩
    rfl
  have dis : Disjoint G.edgeSet H.edgeSet := by
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ h k
    exact e (show G.Adj x y from h) (show H.Adj x y from k)
  unfold E
  rw [eq,Set.ncard_union_eq dis]

lemma Low.combine {l : ℕ} (u : Low G v z h) (b : Low H k l w) (a : Carries H k w)
    (e : Separated G H) (r : Room G (2*v+h) ∨ v = 1 ∧ h = 0) :
    Low (G ⊔ H) (v+k) (z+l) (h+w) ∧ Carries (G ⊔ H) (v+k) (h+w) := by
  have c := u.cap.join b.cap le_rfl (.inl rfl)
  have carry : Carries (G ⊔ H) (v+k) (h+w) := by
    intro J x y d s f
    rcases r with r|⟨rfl,rfl⟩
    · rw [← sup_assoc,← add_assoc,← add_assoc]
      exact a _ _ _ (d.join u.cap le_rfl (.inl rfl)) (s.join r (by omega))
        (f.join u.band d u.cap s r)
    rw [sup_comm G H,← sup_assoc,zero_add,show x+(1+k) = x+k+1 by omega]
    exact (a _ _ _ d s f).unit (d.join b.cap le_rfl (.inl rfl)) u.cap
  have band : Band (G ⊔ H) (v+k) (h+w) := by
    rcases r with r|⟨rfl,rfl⟩
    · exact a _ _ _ u.cap r u.band
    rw [sup_comm,add_comm 1,zero_add]
    exact b.band.unit b.cap u.cap
  have sp : starP (G ⊔ H) ≤ starP G + starP H :=
    Nat.sInf_le (s := {n | Spare (G ⊔ H) n}) ((spare_starP G).join (spare_starP H))
  have cu := u.cost
  have cb := b.cost
  have su := u.spare
  have sb := b.spare
  have ru := u.ratio
  have rb := b.ratio
  refine ⟨⟨c,band,(P_join e 2).trans (Nat.add_le_add u.second b.second),
    (P_join e 3).trans (Nat.add_le_add u.third b.third),?_,?_,?_⟩,carry⟩ <;>
    rw [E_join e] <;> omega

lemma low_all (e : ℕ) (G : SimpleGraph V) (eq : E G = e) (hd : D G ≤ 2) :
    ∃ v z h, Low G v z h ∧ Carries G v h := by
  induction e using Nat.strong_induction_on generalizing G with
  | h e ih =>
    by_cases h : ∃ x y, G.Adj x y
    · obtain ⟨f,N,pos,t,sep⟩ := longest G h hd
      have id : route f N ⊔ (G \ route f N) = G := by
        apply le_antisymm (sup_le t.sub sdiff_le)
        intro x y g
        by_cases h : (route f N).Adj x y
        · exact .inl h
        exact .inr ⟨g,h⟩
      have cost := E_join sep
      rw [id,eq] at cost
      have len := t.length_le
      have le : G \ route f N ≤ G := sdiff_le
      obtain ⟨k,l,w,b,a⟩ := ih (E (G \ route f N)) (by omega) _ rfl
        (D_le _ _ fun x ↦ (degree_mono le x).trans ((G.degree_le_maxDegree x).trans hd))
      obtain ⟨v,z,j,u,r⟩ := t.low hd pos
      exact ⟨v+k,z+l,j+w,by simpa only [id] using u.combine b a sep r⟩
    have bot : G = ⊥ := by
      ext x y
      exact iff_of_false (fun g ↦ h ⟨x,y,g⟩) (by simp)
    subst G
    have bd (d) : Budget (⊥ : SimpleGraph V) d 0 := fun a b s _ _ _ ↦
      (red (cap_empty a s.1) s.2.1).mono (Nat.zero_le _) (Nat.zero_le _)
    have b := (bd 1 1 1 ⟨le_rfl,le_rfl,rfl⟩).band 0
    have c : Cap (⊥ : SimpleGraph V) 1 0 := cap_empty _ le_rfl
    have r : Room (⊥ : SimpleGraph V) (2*0+0) := ⟨∅,by simp,by simp⟩
    exact ⟨0,0,0,⟨c,b,(bd 2).le,(bd 3).le,Nat.zero_le _,
      ((starP_le _).trans (bd 1).le).trans (Nat.zero_le _),Nat.zero_le _⟩,b.carries c r⟩

theorem small (G : SimpleGraph V) (h : D G ≤ 2) : Claims G := by
  obtain ⟨_,_,_,u,_⟩ := low_all _ G rfl h
  exact u.claims h

/- Section 5: cubic hosts. -/

/-- k previously removed stars can be spent on matchings. The saved r units
pay for the fourth threshold and m is available when appending pieces. -/
def Paid (G : SimpleGraph V) (k r m : ℕ) :=
  ∃ v, m ≤ k+v ∧ v + P G 2 + P G 3 + r ≤ E G ∧
    ∀ J : SimpleGraph V, Flex J 1 1 k → Flex (J ⊔ G) 1 1 (k+v)

variable {r M : ℕ}

lemma Paid.peel (x : V) (deg : G.degree x = 3)
    (u : Paid (G.deleteIncidenceSet x) (k+1) r M) : Paid G k r M := by
  obtain ⟨v,hm,c,b⟩ := u
  have e := E_del G x
  have a := P_del (G := G) x 2
  have d := P_del (G := G) x 3
  refine ⟨v+1,by omega,by omega,?_⟩
  intro J j
  let H := G.deleteIncidenceSet x
  have cap : Cap (G \ H) 1 1 := Cap.restore x (cap_empty 1 le_rfl)
    (fun _ _ h hx hy ↦ (h.2 (deleteIncidenceSet_adj.mpr ⟨h.1,hx,hy⟩)).elim)
  have f := b _ (j.append cap cap le_rfl le_rfl (.inl ⟨rfl,rfl⟩) (by omega))
  have id : (G \ H) ⊔ H = G := by
    apply le_antisymm (sup_le sdiff_le (G.deleteIncidenceSet_le x))
    intro a b h
    by_cases g : H.Adj a b
    · exact .inr g
    exact .inl ⟨h,g⟩
  change Flex (J ⊔ (G \ H) ⊔ H) 1 1 (k+1+v) at f
  rwa [sup_assoc,id,show k+1+v=k+(v+1) by omega] at f

lemma Paid.piece (u : Paid G k r M) (sep : Separated G H)
    (c : Cap H 1 v) (size : v ≤ M+1) (save : v + P H 2 + P H 3 + 1 ≤ E H) :
    Paid (G ⊔ H) k (r+1) M := by
  obtain ⟨l,hm,b,f⟩ := u
  have a := P_join sep 2
  have d := P_join sep 3
  refine ⟨l+v,by omega,?_,?_⟩
  · rw [E_join sep]
    omega
  intro J j
  rw [← sup_assoc,← add_assoc]
  exact (f _ j).append c c le_rfl le_rfl (.inl ⟨rfl,rfl⟩) (by omega)

lemma paid_remainder (G : SimpleGraph V) (hd : D G ≤ 3)
    (units : 2 ≤ k ∨ k = 1 ∧ D G = 3)
    (reserve : 3*M ≤ 3*k + E G + 2) : Paid G k 0 M := by
  generalize eq : E G = e
  induction e using Nat.strong_induction_on generalizing G k with
  | h e ih =>
    by_cases h : D G ≤ 2
    · obtain ⟨v,z,l,u,_⟩ := low_all _ G rfl h
      have sp := u.spare
      have ratio := u.ratio
      have a := u.second
      have b := u.third
      refine ⟨E G - (z+l),by omega,by omega,?_⟩
      intro J j p q hp
      exact j.dummies (spare_starP G) (by omega) p q (by omega)
    have : Nonempty V := by
      by_contra! empty
      have : D G = 0 := G.maxDegree_of_subsingleton
      omega
    obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
    change D G = _ at hx
    have deg : G.degree x = 3 := by omega
    have he := E_del G x
    apply Paid.peel x deg
    refine ih (E (G.deleteIncidenceSet x)) (by omega) (G := G.deleteIncidenceSet x) (k := k+1) ?_ ?_ ?_ rfl
    · exact D_le _ _ fun y ↦ (degree_mono (G.deleteIncidenceSet_le x) y).trans
        ((G.degree_le_maxDegree y).trans hd)
    · omega
    omega

lemma Paid.sharp (h : D G = 3) (u : Paid G 0 r M) (hr : deficiency G ≤ r) :
    Sharp G := by
  obtain ⟨v,_,c,b⟩ := u
  have flex : Flex G 1 1 v := by
    have empty : Flex (⊥ : SimpleGraph V) 1 1 0 := fun _ _ _ ↦
      (red (cap_empty 1 le_rfl) le_rfl).mono (Nat.zero_le _) (Nat.zero_le _)
    simpa using b _ empty
  have one : P G 1 ≤ v := by
    apply Budget.le
    rintro a b ⟨ha,hb,he⟩
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact flex
  have law := split_of_factor (regularFactor (V ⊕ V))
  have four := P_top law G
  rw [h] at four
  intro N
  unfold Cost
  have eq : ∑ i ∈ range 4, P G (i+1) = ∑ i ∈ range (max N 4), P G (i+1) := by
    apply sum_subset (range_mono (le_max_right _ _))
    intro i _ hi
    have : 4 ≤ i := by simpa using hi
    exact P_above law (by omega)
  refine (sum_le_sum_of_subset (f := fun i ↦ P G (i+1))
    (range_mono (le_max_left N 4))).trans ?_
  rw [← eq]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  change P G 1 + P G 2 + P G 3 + P G 4 ≤ E G
  change P G 4 ≤ deficiency G at four
  omega


/- Equality in the Tutte bound, with a minimal deleting set. -/
structure Barrier (G : SimpleGraph V) (S : Set V) (u : Finset ι) (B : ι → Set V)
    : Prop extends Blocks G S u B where
  full : ∀ i ∈ u, ∀ v ∈ B i, G.degree v = D G
  tight : #u = S.ncard + deficiency G
  least : ∀ {κ : Type} (T : Set V) (w : Finset κ) (C : κ → Set V), Blocks G T w C →
    (∀ i ∈ w, ∀ v ∈ C i, G.degree v = D G) →
    T.ncard + deficiency G ≤ #w → S.ncard ≤ T.ncard

lemma barrier_exists (bad : 0 < deficiency G) :
    ∃ (ι : Type) (S : Set V) (u : Finset ι) (B : ι → Set V), Barrier G S u B := by
  let Q := fun n : ℕ ↦ ∃ (ι : Type) (S : Set V) (u : Finset ι) (B : ι → Set V),
    Blocks G S u B ∧ (∀ i ∈ u, ∀ v ∈ B i, G.degree v = D G) ∧
    S.ncard + deficiency G ≤ #u ∧ S.ncard = n
  have ex : ∃ n, Q n := by
    by_contra hn
    have h : DefBound G (deficiency G - 1) := by
      intro ι S u B b f
      by_contra! h
      exact hn ⟨_,ι,S,u,B,b,f,by omega,rfl⟩
    have : deficiency G ≤ deficiency G - 1 :=
      Nat.sInf_le (s := {r | DefBound G r}) h
    omega
  obtain ⟨ι,S,u,B,b,f,c,e⟩ := Nat.find_spec ex
  refine ⟨ι,S,u,B,b,f,le_antisymm (def_bound G S u B b f) c,?_⟩
  intro κ T w C a g l
  rw [e]
  exact Nat.find_min' ex ⟨κ,T,w,C,a,g,l,rfl⟩

variable {S : Set V} {u : Finset ι} {B : ι → Set V}

lemma Barrier.two (b : Barrier G S u B) {x : V} (hx : x ∈ S) :
    2 ≤ #(u.filter fun i ↦ ∃ y ∈ B i, G.Adj x y) := by
  let r := fun i ↦ ∃ y ∈ B i, G.Adj x y
  let w := u.filter fun i ↦ ¬r i
  have sub : w ⊆ u := filter_subset _ _
  have h : Blocks G (S \ {x}) w B := by
    refine ⟨fun i hi ↦ b.odd i (sub hi),fun i hi v hv h ↦ b.away i (sub hi) v hv h.1,
      ?_,fun i hi j hj ↦ b.unique i (sub hi) j (sub hj)⟩
    intro i hi v hv z hz h
    apply b.closed i (sub hi) v hv z hz
    intro hs
    have e : z = x := by_contra fun n ↦ h ⟨hs,n⟩
    exact (mem_filter.mp hi).2 ⟨v,hv,e ▸ hz.symm⟩
  have t := b.tight
  have c : #(u.filter r) + #w = #u := card_filter_add_card_filter_not r
  have l : (S \ {x}).ncard + 1 = S.ncard := by
    simpa using Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx)
  change 2 ≤ #(u.filter r)
  by_contra! n
  have := b.least _ w B h (fun i hi ↦ b.full i (sub hi)) (by omega)
  omega

/- Counts within a vertex set. -/
def inside (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

def nbr (G : SimpleGraph V) (A : Finset V) (x : V) := ∑ y ∈ A, wt G x y

omit [Fintype V] in
lemma nbr_card (G : SimpleGraph V) (A : Finset V) (x : V) :
    nbr G A x = #(A.filter (G.Adj x)) := by simp [nbr,wt]

omit [Fintype V] in
lemma nbr_mono {A L : Finset V} (h : A ⊆ L) (x : V) : nbr G A x ≤ nbr G L x :=
  sum_le_sum_of_subset h

lemma nbr_add (G : SimpleGraph V) (A : Finset V) (x : V) :
    nbr G A x + nbr G Aᶜ x = G.degree x := by
  unfold nbr
  rw [sum_add_sum_compl,wt_sum]

lemma degree_inside (G : SimpleGraph V) (A : Finset V) (x : V) :
    (inside G A).degree x = if x ∈ A then nbr G A x else 0 := by
  rw [← card_neighborFinset_eq_degree,nbr_card]
  split
  next h => congr 1; ext y; rw [mem_neighborFinset,mem_filter]; exact ⟨fun e ↦ ⟨e.2.2,e.1⟩,fun e ↦ ⟨e.2,h,e.1⟩⟩
  next h => exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ e ↦ h ((mem_neighborFinset _ _ _).mp e).2.1)

lemma twice_inside (G : SimpleGraph V) (A : Finset V) :
    2 * E (inside G A) = ∑ x ∈ A, nbr G A x := by
  have e : E (inside G A) = #(inside G A).edgeFinset := by
    simp [E,edgeFinset,Set.ncard_eq_toFinset_card']
  rw [e,← sum_degrees_eq_twice_card_edges]
  simp_rw [degree_inside]
  rw [← sum_filter]
  simp

def exits (G : SimpleGraph V) (A : Finset V) := ∑ x ∈ A, nbr G Aᶜ x

lemma volume (G : SimpleGraph V) (A : Finset V) :
    2 * E (inside G A) + exits G A = ∑ x ∈ A, G.degree x := by
  rw [twice_inside,exits,← sum_add_distrib]
  simp_rw [nbr_add]

lemma Barrier.volume (b : Barrier G S u B) {i : ι} (hi : i ∈ u) :
    2 * E (inside G (B i).toFinset) + exits G (B i).toFinset = D G * (B i).ncard := by
  rw [SF561.volume,sum_congr rfl (g := fun _ ↦ D G)
    (fun x hx ↦ b.full i hi x (Set.mem_toFinset.mp hx))]
  rw [sum_const,smul_eq_mul,mul_comm,Set.ncard_eq_toFinset_card']


lemma exits_comm (G : SimpleGraph V) (A T : Finset V)
    (dis : Disjoint A T) (cl : ∀ x ∈ A, ∀ y, G.Adj x y → y ∉ T → y ∈ A) :
    exits G A = ∑ y ∈ T, nbr G A y := by
  have eq (x : V) (hx : x ∈ A) : nbr G Aᶜ x = nbr G T x := by
    rw [nbr_card,nbr_card]
    congr 1
    ext y
    simp only [mem_filter,mem_compl]
    exact ⟨fun h ↦ ⟨by_contra fun hn ↦ h.1 (cl x hx y h.2 hn),h.2⟩,
      fun h ↦ ⟨fun hy ↦ Finset.disjoint_left.mp dis hy h.1,h.2⟩⟩
  rw [exits,sum_congr rfl eq]
  unfold nbr
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [wt,adj_comm]

lemma Barrier.exit_sum (b : Barrier G S u B) :
    ∑ i ∈ u, exits G (B i).toFinset ≤ ∑ y ∈ S.toFinset, G.degree y := by
  have eq (i) (hi : i ∈ u) :
      exits G (B i).toFinset = ∑ y ∈ S.toFinset, nbr G (B i).toFinset y := by
    apply exits_comm
    · exact Finset.disjoint_left.mpr fun x hx hy ↦
        b.away i hi x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
    exact fun x hx y h hn ↦ Set.mem_toFinset.mpr
      (b.closed i hi x (Set.mem_toFinset.mp hx) y h (fun e ↦ hn (Set.mem_toFinset.mpr e)))
  rw [sum_congr rfl eq,sum_comm]
  apply sum_le_sum
  intro y _
  have dis : (↑u : Set ι).PairwiseDisjoint (fun i ↦ (B i).toFinset) := by
    intro i hi j hj hn
    exact Finset.disjoint_left.mpr fun x hx hy ↦ hn
      (b.unique i hi j hj x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
  unfold nbr
  rw [← sum_biUnion dis,← wt_sum]
  exact sum_le_sum_of_subset (subset_univ _)

def pieces (G : SimpleGraph V) (u : Finset ι) (B : ι → Set V) :=
  u.filter fun i ↦ exits G (B i).toFinset < D G

lemma Barrier.count (b : Barrier G S u B) :
    D G * (#u - #(pieces G u B)) + (∑ i ∈ pieces G u B, exits G (B i).toFinset) ≤
      ∑ y ∈ S.toFinset, G.degree y := by
  apply le_trans _ b.exit_sum
  have sub : pieces G u B ⊆ u := filter_subset _ _
  rw [← sum_sdiff sub,← card_sdiff_of_subset sub,mul_comm,← smul_eq_mul,← sum_const]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro i hi
  exact le_of_not_gt fun h ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)

lemma Barrier.nonempty (b : Barrier G S u B) (bad : 0 < deficiency G) (pos : 0 < D G) :
    (pieces G u B).Nonempty := by
  have e : (∑ y ∈ S.toFinset, G.degree y) ≤ S.ncard * D G := by
    rw [Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ ↦ G.degree_le_maxDegree y
  by_contra h
  have c := b.count.trans e
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,tsub_zero,mul_comm] at c
  exact (Nat.mul_lt_mul_of_pos_right (show S.ncard < #u by have := b.tight; omega) pos).not_ge
    (le_trans (Nat.le_add_right _ _) c)

lemma Barrier.order (b : Barrier G S u B) {i : ι} (hi : i ∈ pieces G u B) :
    D G < (B i).ncard := by
  obtain ⟨hu,hlt⟩ := mem_filter.mp hi
  have hn := (b.odd i hu).pos
  have e := b.volume hu
  let A := (B i).toFinset
  have sz : #A = (B i).ncard := by rw [Set.ncard_eq_toFinset_card']
  have bound : 2 * E (inside G A) ≤ #A * (#A - 1) := by
    rw [twice_inside,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [nbr_card,← card_erase_of_mem hx]
    exact card_le_card fun y hy ↦ mem_erase.mpr
      ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  rw [sz] at bound
  change 2 * E (inside G A) + exits G A = _ at e
  change exits G A < D G at hlt
  by_contra! hn'
  have id : (B i).ncard = (B i).ncard - 1 + 1 := by omega
  have mul := Nat.mul_le_mul_right ((B i).ncard - 1) hn'
  have eq : D G * (B i).ncard = D G * ((B i).ncard - 1) + D G := by
    rw [← Nat.mul_succ]; exact congrArg (D G * ·) id
  omega

lemma Barrier.single (b : Barrier G S u B) (h : D G = 3) {i : ι}
    (hi : i ∈ pieces G u B) :
    exits G (B i).toFinset = 1 ∧
    E (inside G (B i).toFinset) = 3 * ((B i).ncard / 2) + 1 := by
  obtain ⟨hu,hlt⟩ := mem_filter.mp hi
  have e := b.volume hu
  have p := b.odd i hu
  rw [Nat.odd_iff] at p
  rw [h] at e hlt
  omega

lemma Barrier.cubic_count (b : Barrier G S u B) (h : D G = 3) :
    3 * deficiency G + (3 * S.ncard - ∑ y ∈ S.toFinset, G.degree y) ≤
    2 * #(pieces G u B) := by
  have e := b.count
  have eq : (∑ i ∈ pieces G u B, exits G (B i).toFinset) = #(pieces G u B) := by
    rw [sum_congr rfl (g := fun _ ↦ 1) (fun i hi ↦ (b.single h hi).1)]
    simp
  rw [h,eq,b.tight] at e
  have l : (∑ y ∈ S.toFinset, G.degree y) ≤ 3 * S.ncard := by
    rw [mul_comm,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ ↦ (G.degree_le_maxDegree y).trans h.le
  omega

/- A maximum cut, on the support specified by A. -/
omit [Fintype V] in
lemma nbr_insert (G : SimpleGraph V) {A : Finset V} {x : V} (hx : x ∉ A) (y : V) :
    nbr G (insert x A) y = wt G x y + nbr G A y := by
  rw [nbr,sum_insert hx,nbr]
  simp only [wt,adj_comm]

lemma inside_insert (G : SimpleGraph V) {A : Finset V} {x : V} (hx : x ∉ A) :
    E (inside G (insert x A)) = E (inside G A) + nbr G A x := by
  have e := twice_inside G (insert x A)
  rw [sum_insert hx] at e
  simp_rw [nbr_insert G hx] at e
  rw [sum_add_distrib,← twice_inside,show wt G x x = 0 by simp [wt]] at e
  change _ = 0 + nbr G A x + (nbr G A x + _) at e
  omega

lemma cut_move (G : SimpleGraph V) {A L : Finset V}
    (dis : Disjoint A L)
    (opt : ∀ U W : Finset V, Disjoint U W → U ∪ W = A ∪ L →
      E (inside G A) + E (inside G L) ≤ E (inside G U) + E (inside G W)) :
    ∀ x ∈ A, 2 * nbr G A x ≤ G.degree x := by
  intro x hx
  have hl := Finset.disjoint_left.mp dis hx
  have e := opt (A.erase x) (insert x L)
    (by rw [disjoint_insert_right]; exact ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hx])
  rw [inside_insert G hl] at e
  have g := inside_insert G (notMem_erase x A)
  rw [insert_erase hx] at g
  have f := nbr_insert G (notMem_erase x A) x
  rw [insert_erase hx,show wt G x x = 0 by simp [wt]] at f
  have n := nbr_mono (G := G) (show L ⊆ Aᶜ from fun y hy ↦
    mem_compl.mpr fun h ↦ Finset.disjoint_left.mp dis h hy) x
  have := nbr_add G A x
  omega

lemma half_cut (G : SimpleGraph V) (A : Finset V) :
    ∃ T ⊆ A, #T ≤ #A / 2 ∧ ∀ x ∈ A \ T, 2 * nbr G (A \ T) x ≤ G.degree x := by
  let Q := fun n : ℕ ↦ ∃ U W : Finset V, Disjoint U W ∧ U ∪ W = A ∧
    E (inside G U) + E (inside G W) = n
  have ex : ∃ n, Q n := ⟨_,A,∅,by simp,by simp,rfl⟩
  obtain ⟨U,W,h,e,c⟩ := Nat.find_spec ex
  have opt (R T : Finset V) (d : Disjoint R T) (eq : R ∪ T = A) :
      E (inside G U) + E (inside G W) ≤ E (inside G R) + E (inside G T) :=
    c.le.trans (Nat.find_min' ex ⟨R,T,d,eq,rfl⟩)
  subst A
  rw [card_union_of_disjoint h]
  by_cases l : #W ≤ #U
  · refine ⟨W,subset_union_right,by omega,?_⟩
    rw [union_sdiff_cancel_right h]
    exact cut_move G h opt
  refine ⟨U,subset_union_left,by omega,?_⟩
  rw [union_comm,union_sdiff_cancel_right h.symm]
  apply cut_move G h.symm
  intro R T d eq
  rw [add_comm]
  exact opt R T d (eq.trans (union_comm _ _))

lemma cut_budget (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ 3) (d : ℕ) (lo : 2 ≤ d) : P G d ≤ #A / 2 := by
  obtain ⟨T,_,t,c⟩ := half_cut G A
  refine (P_remove G T d ?_).trans t
  intro H sub away
  have l : D H ≤ 1 := by
    apply D_le
    intro x
    by_cases e : 0 < H.degree x
    · obtain ⟨y,hy⟩ := degree_adj e
      have n := c x (mem_sdiff.mpr ⟨hs x y (sub hy),away x y hy⟩)
      have r : H ≤ inside G (A \ T) := fun a b h ↦
        ⟨sub h,mem_sdiff.mpr ⟨hs _ _ (sub h),away _ _ h⟩,
          mem_sdiff.mpr ⟨hs _ _ (sub h.symm),away _ _ h.symm⟩⟩
      have f := degree_mono r x
      rw [degree_inside] at f
      have := (G.degree_le_maxDegree x).trans hd
      split at f <;> omega
    omega
  have hz := P_high (G := H) (d := d) (by omega)
  rw [← hz]
  exact budget_P H d

lemma Paid.core (u : Paid G k r M) (sep : Separated G H) (A : Finset V)
    (hs : ∀ x y, H.Adj x y → x ∈ A) (hd : D H ≤ 3)
    (size : #A / 2 ≤ M+1) (e : 3*(#A / 2) + 1 ≤ E H) :
    Paid (G ⊔ H) k (r+1) M := by
  have c := cap_half H (a := 1) le_rfl (↑A) hs
  rw [Set.ncard_coe_finset] at c
  apply u.piece sep c size
  have := cut_budget H A hs hd 2 le_rfl
  have := cut_budget H A hs hd 3 (by decide)
  omega


/- Deleting an arbitrary set, keeping the ambient vertex type. -/
def dropSet (G : SimpleGraph V) (T : Finset V) := inside G Tᶜ

lemma drop_adj {T : Finset V} {x y : V} :
    (dropSet G T).Adj x y ↔ G.Adj x y ∧ x ∉ T ∧ y ∉ T := by
  simp [dropSet,inside]

lemma drop_empty (G : SimpleGraph V) : dropSet G ∅ = G := by
  ext; simp [drop_adj]

lemma drop_insert (G : SimpleGraph V) (T : Finset V) (x : V) :
    dropSet G (insert x T) = (dropSet G T).deleteIncidenceSet x := by
  ext; simp only [drop_adj,deleteIncidenceSet_adj,mem_insert]; tauto

lemma drop_P (G : SimpleGraph V) (T : Finset V) (d : ℕ) :
    P G d ≤ P (dropSet G T) d + #T := by
  induction T using Finset.induction_on with
  | empty => simp [drop_empty]
  | @insert x T hx ih =>
    rw [drop_insert,card_insert_of_notMem hx]
    have := P_del (G := dropSet G T) x d
    omega

lemma Paid.drop (T : Finset V) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y)
    (deg : ∀ x ∈ T, G.degree x = 3) (p : Paid (dropSet G T) #T r M) :
    Paid G 0 r M := by
  induction T using Finset.induction_on with
  | empty => simpa [drop_empty] using p
  | @insert x T hx ih =>
    rw [drop_insert,card_insert_of_notMem hx] at p
    have eq : (dropSet G T).degree x = 3 := by
      rw [← deg x (mem_insert_self _ _),← card_neighborFinset_eq_degree,
        ← card_neighborFinset_eq_degree]
      congr 1
      ext y
      rw [mem_neighborFinset,mem_neighborFinset,drop_adj]
      exact ⟨And.left,fun h ↦ ⟨h,hx,fun hy ↦ ind x (mem_insert_self _ _) y
        (mem_insert_of_mem hy) h⟩⟩
    exact ih (fun y hy z hz ↦ ind y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
      (fun y hy ↦ deg y (mem_insert_of_mem hy)) (Paid.peel x eq p)

/- Extra edges paid into the deleted set, counted only once. -/
lemma drop_energy (G : SimpleGraph V) (T : Finset V) :
    E (dropSet G T) + exits G T ≤ E G := by
  have flip : exits G T = exits G Tᶜ := by
    rw [exits_comm G T Tᶜ disjoint_compl_right (fun x _ y _ h ↦ by simpa using h)]
    simp [exits]
  have h := G.sum_degrees_eq_twice_card_edges
  have he : E G = #G.edgeFinset := by simp [E,edgeFinset,Set.ncard_eq_toFinset_card']
  rw [← he,← sum_add_sum_compl T,← volume,← volume,← flip] at h
  unfold dropSet
  omega

lemma Barrier.energy (b : Barrier G S u B) :
    E (dropSet G S.toFinset) + D G * (#u - #(pieces G u B)) +
      (∑ i ∈ pieces G u B, exits G (B i).toFinset) ≤ E G := by
  let T := S.toFinset
  have eq (i) (hi : i ∈ u) :
      exits G (B i).toFinset = ∑ y ∈ T, nbr G (B i).toFinset y := by
    apply exits_comm
    · exact Finset.disjoint_left.mpr fun x hx hy ↦
        b.away i hi x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
    exact fun x hx y h hn ↦ Set.mem_toFinset.mpr
      (b.closed i hi x (Set.mem_toFinset.mp hx) y h (fun e ↦ hn (Set.mem_toFinset.mpr e)))
  have all : (∑ i ∈ u, exits G (B i).toFinset) ≤ exits G T := by
    rw [sum_congr rfl eq,sum_comm]
    apply sum_le_sum
    intro y _
    have dis : (↑u : Set ι).PairwiseDisjoint (fun i ↦ (B i).toFinset) := by
      intro i hi j hj hn
      exact Finset.disjoint_left.mpr fun x hx hy ↦ hn
        (b.unique i hi j hj x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
    unfold nbr
    rw [← sum_biUnion dis]
    apply sum_le_sum_of_subset
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun e ↦ b.away i hi x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp e)
  refine le_trans ?_ (drop_energy G T)
  rw [add_assoc]
  apply Nat.add_le_add_left
  apply le_trans _ all
  have sub : pieces G u B ⊆ u := filter_subset _ _
  rw [← sum_sdiff sub,← card_sdiff_of_subset sub,mul_comm,← smul_eq_mul,← sum_const]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro i hi
  exact le_of_not_gt fun h ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)

lemma sharp_of_top (G : SimpleGraph V)
    (c : Cost G (D G) + deficiency G ≤ E G) : Sharp G := by
  intro N
  have law := split_of_factor (regularFactor (V ⊕ V))
  unfold Cost
  refine (sum_le_sum_of_subset (f := fun i ↦ P G (i+1))
    (range_mono (le_max_left N (D G+1)))).trans ?_
  rw [← sum_subset (range_mono (le_max_right N (D G+1)))
    (f := fun i ↦ P G (i+1)) (by
      intro i _ hi
      have : D G+1 ≤ i := by simpa using hi
      exact P_above law (by omega)),sum_range_succ]
  exact (Nat.add_le_add_left (P_top law G) _).trans c

lemma Barrier.sharp (b : Barrier G S u B) (pos : 1 ≤ D G) (bad : 0 < deficiency G)
    (joint : Cost (dropSet G S.toFinset) (D G) + D G * (#(pieces G u B) - 1) + 1 ≤
      E (dropSet G S.toFinset) + (∑ i ∈ pieces G u B, exits G (B i).toFinset) + (deficiency G - 1) * (D G - 1)) :
    Sharp G := by
  apply sharp_of_top
  have pay : Cost G (D G) ≤ Cost (dropSet G S.toFinset) (D G) + D G * S.ncard := by
    unfold Cost
    rw [Set.ncard_eq_toFinset_card']
    calc
      _ ≤ ∑ i ∈ range (D G), (P (dropSet G S.toFinset) (i+1) + #S.toFinset) :=
        sum_le_sum fun _ _ ↦ drop_P _ _ _
      _ = _ := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have n := (b.nonempty bad pos).card_pos
  have m := card_le_card (show pieces G u B ⊆ u from filter_subset _ _)
  have eq : D G * S.ncard + D G * (deficiency G - 1) =
      D G * (#u - #(pieces G u B)) + D G * (#(pieces G u B) - 1) := by
    rw [← Nat.mul_add,← Nat.mul_add]
    congr 1
    have := b.tight
    omega
  have h : (deficiency G - 1) * (D G - 1) + (deficiency G - 1) = D G * (deficiency G - 1) := by
    rw [← Nat.mul_succ,show (D G - 1).succ = D G by omega,mul_comm]
  have := b.energy
  omega

lemma join_spare_cost (sep : Separated G H) (h : 2 ≤ P G 1) (N : ℕ) :
    Cost (G ⊔ H) N ≤ Cost G N + SpareCost H N := by
  unfold Cost SpareCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl]
    apply Budget.le
    rintro a b ⟨ha,hb,he⟩
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact (budget_P _ _ 1 1 ⟨le_rfl,le_rfl,rfl⟩).dummies (spare_starP H) h
  rw [if_neg hi]
  exact P_join sep _

lemma join_remainder (sep : Separated G H) (h : 2 ≤ P G 1) (N : ℕ)
    (c : Claims H) : Cost (G ⊔ H) N ≤ Cost G N + E H :=
  (join_spare_cost sep h N).trans (Nat.add_le_add_left (c.spare N) _)

/- Section 7. Counting the vertices used by uniform packings. -/
omit [Fintype V] in
lemma cap_vertices (G : SimpleGraph V) (A : Finset V)
    (hs : ∀ x y, G.Adj x y → x ∈ A) (ha : 1 ≤ a)
    (lt : #A < (a+1)*(p+1)) : Cap G a p := by
  intro ι u f hf hd
  let U := fun i ↦ insert (f i).c (f i).l
  have dis : (↑u : Set ι).PairwiseDisjoint U := by
    intro i hi j hj hn
    exact Finset.disjoint_left.mpr fun x hx hy ↦ hd i hi j hj hn x
      (mem_insert.mp hx) (mem_insert.mp hy)
  have sub : u.biUnion U ⊆ A := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hx with rfl|hx
    · obtain ⟨y,hy⟩ := card_pos.mp (ha.trans (hf i hi).1)
      exact hs _ _ ((hf i hi).2 y hy)
    exact hs _ _ ((hf i hi).2 _ hx).symm
  have c : (a+1)*#u ≤ #A := by
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion dis,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have h : (f i).c ∉ (f i).l := fun h ↦ ((hf i hi).2 _ h).ne rfl
    unfold U
    rw [card_insert_of_notMem h]
    exact Nat.add_le_add_right (hf i hi).1 _
  by_contra! l
  exact lt.not_ge ((Nat.mul_le_mul_left (a+1) l).trans c)

omit [Fintype V] in
lemma vertex_test (G : SimpleGraph V) (A : Finset V)
    (hs : ∀ x y, G.Adj x y → x ∈ A) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lt : #A < (a+1)*(p+1)+q) : Ach G a b p q := by
  induction q generalizing G A with
  | zero => exact red (cap_vertices G A hs ha lt) hb
  | succ q ih =>
    by_cases e : A.Nonempty
    · obtain ⟨x,hx⟩ := e
      apply Ach.restore x
      apply ih (G.deleteIncidenceSet x) (A.erase x)
      · intro y z h
        obtain ⟨h,n,_⟩ := deleteIncidenceSet_adj.mp h
        exact mem_erase.mpr ⟨n,hs _ _ h⟩
      rw [card_erase_of_mem hx]
      have := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
      omega
    rw [not_nonempty_iff_eq_empty.mp e,card_empty] at lt
    exact (red (cap_vertices G A hs ha (p := p) (by
      rw [not_nonempty_iff_eq_empty.mp e,card_empty]; exact Nat.mul_pos (by omega) (by omega))) hb).mono
      le_rfl (Nat.zero_le _)

omit [Fintype V] in
lemma vertex_rank (G : SimpleGraph V) (A : Finset V)
    (hs : ∀ x y, G.Adj x y → x ∈ A) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (fail : ¬Ach G a b p q) :
    (a*b+a+b)*(p+q+1) + a*b ≤ (a+b)*#A := by
  have r : (a+1)*(p+1)+q ≤ #A := le_of_not_gt fun h ↦ fail (vertex_test _ _ hs ha hb h)
  have l : (b+1)*(q+1)+p ≤ #A := le_of_not_gt fun h ↦ fail (vertex_test _ _ hs hb ha h).swap
  nlinarith only [Nat.mul_le_mul_left b r,Nat.mul_le_mul_left a l]

omit [Fintype V] in
lemma vertex_row (G : SimpleGraph V) (A : Finset V)
    (hs : ∀ x y, G.Adj x y → x ∈ A) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℕ} (prod : t ≤ a*b) :
    Flex G a b (((a+b)*#A-t)/(t+a+b)) := by
  intro p q hp
  by_contra fail
  have h := vertex_rank G A hs ha hb fail
  have n := Nat.mul_le_mul_right (p+q+1) (Nat.add_le_add_right (Nat.add_le_add_right prod a) b)
  have lt := (Nat.div_lt_iff_lt_mul (show 0 < t+a+b by omega)).mp (Nat.lt_succ_of_le hp)
  rw [mul_comm (p+q).succ,Nat.succ_eq_add_one] at lt
  omega

omit [Fintype V] in
lemma vertex_bound (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (d : ℕ) : P G d ≤ ((d+1)*#A-d)/(2*d+1) := by
  apply Budget.le
  rintro a b ⟨ha,hb,he⟩
  have h : d ≤ a*b := by nlinarith
  have f := vertex_row G A hs ha hb h
  rwa [show d+a+b = 2*d+1 by omega,he] at f

omit [Fintype V] in
lemma vertex_middle (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (ha : 2 ≤ a) (hb : 2 ≤ b) : Flex G a b (#A / 2) := by
  intro p q hp
  by_contra fail
  have h := vertex_rank G A hs (by omega) (by omega) fail
  have k : a+b ≤ a*b := by nlinarith
  have s : #A < 2*(p+q+1) := by omega
  nlinarith only [Nat.mul_lt_mul_of_pos_left s (show 0 < a+b by omega),
    Nat.mul_le_mul_right (p+q+1) k,h,Nat.zero_le (a*b)]


set_option maxHeartbeats 1200000 in
lemma Barrier.independent (b : Barrier G S u B) (hd : D G = 3) :
    ∀ x ∈ S, ∀ z ∈ S, ¬G.Adj x z := by
  intro x hx z hz adj
  let r := fun i ↦ ∃ y ∈ B i, G.Adj x y
  let t := u.filter r
  have n := b.two hx
  change 2 ≤ #t at n
  have ex (i : t) : ∃ y ∈ B i.val, G.Adj x y := (mem_filter.mp i.property).2
  choose f hf hg using ex
  have mem (i : t) : i.val ∈ u := (mem_filter.mp i.property).1
  let L := (G.neighborFinset x).erase z
  let g : t → L := fun i ↦ ⟨f i,mem_erase.mpr
    ⟨fun e ↦ b.away _ (mem i) _ (hf i) (e.symm ▸ hz),(mem_neighborFinset _ _ _).mpr (hg i)⟩⟩
  have inj : Function.Injective g := fun i j e ↦ Subtype.ext
    (b.unique _ (mem i) _ (mem j) _ (hf i)
      ((show f i = f j from congrArg Subtype.val e).symm ▸ hf j))
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have nl : #L = G.degree x - 1 := by
    rw [← card_neighborFinset_eq_degree]
    exact card_erase_of_mem ((mem_neighborFinset _ _ _).mpr adj)
  have dx : G.degree x ≤ 3 := (G.degree_le_maxDegree x).trans hd.le
  have eq : #t = 2 := by omega
  obtain ⟨i,j,ne,et⟩ := card_eq_two.mp eq
  have two (d) (hd : d ∈ t) : d = i ∨ d = j := by rwa [et,mem_insert,mem_singleton] at hd
  have ti : i ∈ t := et.symm ▸ mem_insert_self _ _
  have tj : j ∈ t := et.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hi := (mem_filter.mp ti).1
  have hj := (mem_filter.mp tj).1
  have dis : Disjoint (B i) (B j) := Set.disjoint_left.mpr fun y hy hy' ↦
    ne (b.unique _ hi _ hj y hy hy')
  have nx : x ∉ B i ∪ B j := fun h ↦ h.elim (fun a ↦ b.away _ hi _ a hx)
    (fun a ↦ b.away _ hj _ a hx)
  let W := insert x (B i ∪ B j)
  let C := fun l ↦ if l = i then W else B l
  let w := u.erase j
  have keep (l : ι) (_hl : l ∈ w) : B l ⊆ C l := by
    unfold C
    split
    next e => subst l; exact fun _ h ↦ .inr (.inl h)
    exact Set.Subset.rfl
  have old (l : ι) (_hl : l ∈ w) (y : V) (hy : y ∈ C l) :
      (y = x ∧ l = i) ∨ (y ∈ B l) ∨ (l = i ∧ y ∈ B j) := by
    unfold C at hy
    split at hy
    next e =>
      subst l
      rcases hy with h|(h|h)
      · exact .inl ⟨h,rfl⟩
      · exact .inr (.inl h)
      exact .inr (.inr ⟨rfl,h⟩)
    exact .inr (.inl hy)
  have sub : w ⊆ u := erase_subset _ _
  have aw (l) (hl : l ∈ w) (y) (hy : y ∈ C l) (s : y ∈ S) : y = x ∧ l = i := by
    rcases old l hl y hy with h|h|⟨_,h⟩
    · exact h
    · exact (b.away _ (sub hl) _ h s).elim
    exact (b.away _ hj _ h s).elim
  have same (l) (hl : l ∈ w) (k) (hk : k ∈ w) (y) (hy : y ∈ B l) (hy' : y ∈ C k) : l = k := by
    rcases old k hk y hy' with ⟨rfl,_⟩|h|⟨_,h⟩
    · exact (b.away _ (sub hl) _ hy hx).elim
    · exact b.unique _ (sub hl) _ (sub hk) _ hy h
    exact ((mem_erase.mp hl).1 (b.unique _ (sub hl) _ hj _ hy h)).elim
  have blk : Blocks G (S \ {x}) w C := by
    constructor
    · intro l hl
      unfold C
      split
      · unfold W
        rw [Set.ncard_insert_of_notMem nx,Set.ncard_union_eq dis]
        exact ((b.odd _ hi).add_odd (b.odd _ hj)).add_odd (by decide : Odd 1)
      exact b.odd _ (sub hl)
    · exact fun l hl y hy s ↦ s.2 (aw l hl y hy s.1).1
    · intro l hl y hy v h hn
      by_cases s : v ∈ S
      · have e : v = x := by_contra fun h ↦ hn ⟨s,h⟩
        subst v
        have eq : l = i := by
          rcases old l hl y hy with a|a|a
          · exact a.2
          · have m : l ∈ t := mem_filter.mpr ⟨sub hl,y,a,h.symm⟩
            rw [et,mem_insert,mem_singleton] at m
            exact m.resolve_right (mem_erase.mp hl).1
          exact a.1
        rw [show C l = W by simp [C,eq]]
        exact Set.mem_insert _ _
      rcases old l hl y hy with ⟨rfl,rfl⟩|a|⟨rfl,a⟩
      · obtain ⟨a,ha⟩ := (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe]; omega⟩ |>.2
          ⟨v,mem_erase.mpr ⟨fun e ↦ s (e.symm ▸ hz),(mem_neighborFinset _ _ _).mpr h⟩⟩
        have m := two a.val a.property
        have hv : v ∈ B a.val := (show f a = v from congrArg Subtype.val ha) ▸ hf a
        rw [show C l = W by simp [C]]
        rcases m with mi|mj
        · rw [mi] at hv; exact .inr (.inl hv)
        rw [mj] at hv; exact .inr (.inr hv)
      · exact keep _ hl (b.closed _ (sub hl) _ a _ h s)
      rw [show C l = W by simp [C]]
      exact .inr (.inr (b.closed _ hj _ a _ h s))
    · intro l hl k hk y hy hy'
      rcases old l hl y hy with ⟨rfl,e⟩|a|⟨e,a⟩
      · exact e.trans (aw k hk _ hy' hx).2.symm
      · exact same l hl k hk y a hy'
      rcases old k hk y hy' with ⟨_,e'⟩|a'|⟨e',_⟩
      · exact e.trans e'.symm
      · exact (same k hk l hl y a' hy).symm
      exact e.trans e'.symm
  have full : ∀ l ∈ w, ∀ y ∈ C l, G.degree y = D G := by
    intro l hl y hy
    rcases old l hl y hy with ⟨rfl,_⟩|a|⟨_,a⟩
    · omega
    · exact b.full _ (sub hl) _ a
    exact b.full _ hj _ a
  have c : (S \ {x}).ncard + 1 = S.ncard := by
    simpa using Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx)
  have t := b.tight
  have e : #w = #u - 1 := card_erase_of_mem hj
  have := b.least _ w C blk full (by omega)
  omega

omit [Fintype V] in
lemma inside_le (G : SimpleGraph V) (A : Finset V) : inside G A ≤ G :=
  fun _ _ h ↦ h.1

lemma E_mono (h : H ≤ G) : E H ≤ E G :=
  Set.ncard_le_ncard (edgeSet_mono h)

lemma split_inside (G : SimpleGraph V) (A : Finset V)
    (cl : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A) :
    dropSet G A ⊔ inside G A = G ∧ Separated (dropSet G A) (inside G A) := by
  refine ⟨le_antisymm (sup_le (inside_le _ _) (inside_le _ _)) ?_,
    fun _ _ _ h k ↦ (drop_adj.mp h).2.1 k.2.1⟩
  intro x y h
  by_cases e : x ∈ A
  · exact .inr ⟨h,e,cl _ e _ h⟩
  exact .inl (drop_adj.mpr ⟨h,e,fun a ↦ e (cl _ a _ h.symm)⟩)

lemma inside_drop (G : SimpleGraph V) {A L : Finset V} (h : Disjoint A L) :
    inside (dropSet G A) L = inside G L := by
  ext x y
  exact ⟨fun e ↦ ⟨(drop_adj.mp e.1).1,e.2⟩,fun e ↦ ⟨drop_adj.mpr
    ⟨e.1,fun a ↦ Finset.disjoint_left.mp h a e.2.1,
     fun a ↦ Finset.disjoint_left.mp h a e.2.2⟩,e.2⟩⟩

lemma paid_family (G : SimpleGraph V) (w : Finset ι) (A : ι → Finset V)
    (L : Finset V) (hd : D G ≤ 3) (units : 1 ≤ k)
    (big : D (inside G L) = 3) (en : 3*M ≤ E (inside G L) + 2)
    (dis : (↑w : Set ι).PairwiseDisjoint A)
    (res : ∀ i ∈ w, Disjoint (A i) L)
    (cl : ∀ i ∈ w, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ A i)
    (cost : ∀ i ∈ w, ∃ l ≤ M+1, Cap (inside G (A i)) 1 l ∧
      l + P (inside G (A i)) 2 + P (inside G (A i)) 3 + 1 ≤ E (inside G (A i))) :
    Paid G k #w M := by
  induction w using Finset.induction_on generalizing G with
  | empty =>
    have h : D (inside G L) ≤ D G := D_le _ _ fun x ↦
      (degree_mono (inside_le _ _) x).trans (G.degree_le_maxDegree x)
    have := E_mono (inside_le G L)
    rw [card_empty]
    exact paid_remainder G hd (by omega) (by omega)
  | @insert i w hi ih =>
    have a := mem_insert_self i w
    have sub := subset_insert i w
    have eq := inside_drop G (res i a)
    have di (j) (hj : j ∈ w) : Disjoint (A i) (A j) :=
      dis a (sub hj) (fun e ↦ hi (e.symm ▸ hj))
    have hh : D (dropSet G (A i)) ≤ 3 := D_le _ _ fun x ↦
      (degree_mono (inside_le _ _) x).trans ((G.degree_le_maxDegree x).trans hd)
    have u := ih (dropSet G (A i)) hh (eq.symm ▸ big) (eq.symm ▸ en)
      (fun _ hj _ hl ↦ dis (sub hj) (sub hl)) (fun j hj ↦ res j (sub hj))
      (fun j hj x hx y h ↦ cl j (sub hj) x hx y (drop_adj.mp h).1)
      (fun j hj ↦ by rw [inside_drop G (di j hj)]; exact cost j (sub hj))
    obtain ⟨l,hl,c,s⟩ := cost i a
    obtain ⟨e,sep⟩ := split_inside G (A i) (cl i a)
    have paid := u.piece sep c hl s
    rwa [e,← card_insert_of_notMem hi] at paid

lemma Barrier.clean (b : Barrier G S u B) {i : ι} (hi : i ∈ u) :
    inside (dropSet G S.toFinset) (B i).toFinset = inside G (B i).toFinset :=
  inside_drop _ (Finset.disjoint_left.mpr fun x hx hy ↦
    b.away _ hi x (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp hx))

lemma Barrier.cubic_full (b : Barrier G S u B) (hd : D G = 3)
    (bad : 0 < deficiency G) (full : ∀ x ∈ S, G.degree x = 3) : Sharp G := by
  let w := pieces G u B
  let A := fun i ↦ (B i).toFinset
  have sub : w ⊆ u := filter_subset _ _
  obtain ⟨i,hi,largest⟩ := exists_max_image w (fun j ↦ #(A j)) (b.nonempty bad (by omega))
  have sz (j) : #(A j) = (B j).ncard := by rw [Set.ncard_eq_toFinset_card']
  have deg : D (dropSet G S.toFinset) ≤ 3 := D_le _ _ fun x ↦
    (degree_mono (inside_le _ _) x).trans ((G.degree_le_maxDegree x).trans hd.le)
  let H := dropSet G S.toFinset
  have dh (j) : D (inside H (A j)) ≤ 3 := D_le _ _ fun x ↦
    (degree_mono (inside_le _ _) x).trans ((H.degree_le_maxDegree x).trans deg)
  have energy (j) (hj : j ∈ w) : E (inside H (A j)) = 3*(#(A j)/2)+1 := by
    unfold H A
    rw [b.clean (sub hj),(b.single hd hj).2,Set.ncard_eq_toFinset_card']
  have big : D (inside H (A i)) = 3 := by
    have e := energy i hi
    have d := dh i
    have n := b.order hi
    rw [← sz] at n
    by_contra hn
    have le : 2 * E (inside H (A i)) ≤ #(A i) * 2 := by
      rw [twice_inside,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      have g : (inside H (A i)).degree x ≤ D (inside H (A i)) :=
        (inside H (A i)).degree_le_maxDegree x
      rw [degree_inside,if_pos hx] at g
      omega
    omega
  have unit : 1 ≤ #S.toFinset := by
    by_contra! he
    have ex := b.exit_sum
    have one := single_le_sum (f := fun j ↦ exits G (B j).toFinset)
      (fun _ _ ↦ Nat.zero_le _) (sub hi)
    rw [(b.single hd hi).1] at one
    rw [card_eq_zero.mp (by omega : #S.toFinset = 0),sum_empty] at ex
    omega
  have lt : deficiency G ≤ #(w.erase i) := by
    have e := b.cubic_count hd
    rw [card_erase_of_mem hi]
    unfold w
    omega
  refine Paid.sharp hd (M := #(A i)/2) ?_ lt
  apply Paid.drop S.toFinset
    (fun x hx y hy ↦ b.independent hd x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy))
    (fun x hx ↦ full x (Set.mem_toFinset.mp hx))
  have dis : (↑w : Set ι).PairwiseDisjoint A := by
    intro j hj l hl ne
    exact Finset.disjoint_left.mpr fun x hx hy ↦ ne
      (b.unique _ (sub hj) _ (sub hl) x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
  have er := erase_subset i w
  refine paid_family H _ A (A i) deg unit big (M := #(A i)/2) (by rw [energy i hi]; omega)
    (fun _ hj _ hl ↦ dis (er hj) (er hl))
    (fun j hj ↦ dis (er hj) hi (mem_erase.mp hj).1) ?_ ?_
  · intro j hj x hx y h
    obtain ⟨h,_,hn⟩ := drop_adj.mp h
    exact Set.mem_toFinset.mpr (b.closed _ (sub (er hj)) _ (Set.mem_toFinset.mp hx)
      y h (fun a ↦ hn (Set.mem_toFinset.mpr a)))
  intro j hj
  have l := largest j (er hj)
  change #(A j) ≤ #(A i) at l
  have hs : ∀ x y, (inside H (A j)).Adj x y → x ∈ A j := fun _ _ h ↦ h.2.1
  have c := cap_half (inside H (A j)) (a := 1) le_rfl (A j : Set V) hs
  rw [Set.ncard_coe_finset] at c
  refine ⟨#(A j)/2,by omega,c,?_⟩
  have := cut_budget _ _ hs (dh j) 2 le_rfl
  have := cut_budget _ _ hs (dh j) 3 (by decide)
  rw [energy j (er hj)]
  omega


lemma Barrier.degree_two (b : Barrier G S u B) {x : V} (hx : x ∈ S) : 2 ≤ G.degree x := by
  let t := u.filter fun i ↦ ∃ y ∈ B i, G.Adj x y
  have ex (i : t) : ∃ y ∈ B i.val, G.Adj x y := (mem_filter.mp i.property).2
  choose f hf hg using ex
  let g : t → G.neighborFinset x := fun i ↦ ⟨f i,(mem_neighborFinset _ _ _).mpr (hg i)⟩
  have inj : Function.Injective g := fun i j e ↦ Subtype.ext
    (b.unique _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1 _
      (hf i) ((show f i = f j from congrArg Subtype.val e).symm ▸ hf j))
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe,card_neighborFinset_eq_degree] at le
  exact (b.two hx).trans le

/- Zero exits imply closure even before deleting S. -/
lemma no_exits {A : Finset V} (h : exits G A = 0) {x y : V}
    (hx : x ∈ A) (e : G.Adj x y) : y ∈ A := by
  by_contra hy
  have p : 0 < nbr G Aᶜ x := by
    rw [nbr_card]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_compl.mpr hy,e⟩⟩
  have l : nbr G Aᶜ x ≤ exits G A := single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  omega

lemma Barrier.zero_count (b : Barrier G S u B) {i : ι} (hi : i ∈ pieces G u B) :
    #(((pieces G u B).erase i).filter fun j ↦ exits G (B j).toFinset = 0) < deficiency G := by
  let w := ((pieces G u B).erase i).filter fun j ↦ exits G (B j).toFinset = 0
  have sub : w ⊆ u := (filter_subset _ _).trans ((erase_subset _ _).trans (filter_subset _ _))
  have h : Blocks G ∅ w B := by
    refine ⟨fun j hj ↦ b.odd j (sub hj),fun _ _ _ _ ↦ Set.notMem_empty _,
      ?_,fun j hj k hk ↦ b.unique j (sub hj) k (sub hk)⟩
    intro j hj x hx y e _
    exact Set.mem_toFinset.mp (no_exits (mem_filter.mp hj).2 (Set.mem_toFinset.mpr hx) e)
  change #w < deficiency G
  by_contra! e
  have l := b.least ∅ w B h (fun j hj ↦ b.full j (sub hj)) (by simpa using e)
  have t := b.tight
  have g : w ⊆ u.erase i := fun j hj ↦ mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hj).1).1,sub hj⟩
  have n := card_le_card g
  have a := (mem_filter.mp hi).1
  have p := card_pos.mpr (show u.Nonempty from ⟨i,a⟩)
  rw [card_erase_of_mem a] at n
  rw [Set.ncard_empty] at l
  omega

/- The large-side bound from a maximum cut applies at all high thresholds. -/
lemma degree_after_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A) :
    ∃ T ⊆ A, #T ≤ #A / 2 ∧ 2 * D (dropSet G T) ≤ D G := by
  obtain ⟨T,sub,l,c⟩ := half_cut G A
  refine ⟨T,sub,l,?_⟩
  suffices D (dropSet G T) ≤ D G / 2 by omega
  apply D_le
  intro x
  by_cases h : 0 < (dropSet G T).degree x
  · obtain ⟨y,hy⟩ := degree_adj h
    obtain ⟨e,hx,_⟩ := drop_adj.mp hy
    have m := mem_sdiff.mpr (show x ∈ A ∧ x ∉ T from ⟨hs _ _ e,hx⟩)
    have n : 2 * nbr G (A \ T) x ≤ D G := (c x m).trans (G.degree_le_maxDegree x)
    have r : dropSet G T ≤ inside G (A \ T) := by
      intro v w g
      obtain ⟨a,b,d⟩ := drop_adj.mp g
      exact ⟨a,mem_sdiff.mpr ⟨hs _ _ a,b⟩,mem_sdiff.mpr ⟨hs _ _ a.symm,d⟩⟩
    have f := degree_mono r x
    rw [degree_inside,if_pos m] at f
    omega
  omega

lemma flex_drop (G : SimpleGraph V) (T : Finset V) (h : Flex (dropSet G T) a b 0) :
    Flex G a b #T := by
  induction T using Finset.induction_on generalizing G with
  | empty => simpa [drop_empty] using h
  | @insert x T hx ih =>
    have eq : dropSet G (insert x T) = dropSet (G.deleteIncidenceSet x) T := by
      ext; simp only [drop_adj,deleteIncidenceSet_adj,mem_insert]; tauto
    rw [eq] at h
    rw [card_insert_of_notMem hx]
    exact (ih _ h).restore x

lemma high_half (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G < 2*d) : P G d ≤ #A / 2 := by
  obtain ⟨T,_,l,h⟩ := degree_after_cut G A hs
  apply Budget.le
  rintro a b ⟨ha,hb,e⟩
  by_cases mid : 2 ≤ a ∧ 2 ≤ b
  · exact vertex_middle _ _ hs mid.1 mid.2
  have f : Flex (dropSet G T) a b 0 := by
    intro p q _
    by_cases g : D (dropSet G T) < a
    · exact (red (cap_zero g) hb).mono (Nat.zero_le _) (Nat.zero_le _)
    exact (blue (cap_zero (G := dropSet G T) (a := b) (by omega)) ha).mono
      (Nat.zero_le _) (Nat.zero_le _)
  exact fun p q hp ↦ flex_drop G T f p q (l.trans hp)

/- Three independent sets for the marking argument. A vertex in C is used
twice. Its marked neighbors must all take the third color. -/
omit [Fintype V] in
lemma mark_extend (G : SimpleGraph V) (X Y : Finset V) (sub : Y ⊆ X)
    (low : ∀ x ∈ X, nbr G X x ≤ 2)
    (ind : ∀ x ∈ Y, ∀ y ∈ Y, ¬G.Adj x y) :
    ∃ f : V → Fin 3, (∀ x ∈ Y, f x = 2) ∧
      ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x ≠ f y := by
  suffices ∀ T ⊆ X, Disjoint T Y → ∃ f : V → Fin 3, (∀ x ∈ Y, f x = 2) ∧
      ∀ x ∈ T ∪ Y, ∀ y ∈ T ∪ Y, G.Adj x y → f x ≠ f y by
    simpa only [sdiff_union_of_subset sub] using
      this (X \ Y) sdiff_subset (Finset.disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hx).2 hy)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    rw [empty_union]
    exact ⟨fun _ ↦ 2,fun _ _ ↦ rfl,fun x hx y hy h ↦ (ind x hx y hy h).elim⟩
  | @insert x T hx ih =>
    intro l d
    rw [disjoint_insert_left] at d
    obtain ⟨f,fix,proper⟩ := ih ((subset_insert _ _).trans l) d.2
    let colors := (X.filter (G.Adj x)).image f
    have c : #colors ≤ 2 := by
      have h := low x (l (mem_insert_self _ _))
      rw [nbr_card] at h
      exact card_image_le.trans h
    obtain ⟨a,ha⟩ : ∃ a : Fin 3, a ∉ colors := by
      by_contra! h
      have := card_le_card (show univ ⊆ colors from fun a _ ↦ h a)
      simp at this
      omega
    have other (y) (hy : y ∈ T ∪ Y) : y ≠ x := by
      rintro rfl
      exact (mem_union.mp hy).elim hx d.1
    have safe (y) (hy : y ∈ T ∪ Y) (e : G.Adj x y) : a ≠ f y := fun he ↦ ha
      (mem_image.mpr ⟨y,mem_filter.mpr ⟨(union_subset ((subset_insert _ _).trans l) sub) hy,e⟩,
        he.symm⟩)
    refine ⟨Function.update f x a,fun y hy ↦ ?_,?_⟩
    · rw [Function.update_of_ne (other y (mem_union_right _ hy)),fix y hy]
    rw [insert_union]
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact (e.ne rfl).elim
    · rw [Function.update_self,Function.update_of_ne (other _ hv')]
      exact safe _ hv' e
    · rw [Function.update_self,Function.update_of_ne (other _ hu')]
      exact (safe _ hu' e.symm).symm
    rw [Function.update_of_ne (other _ hu'),Function.update_of_ne (other _ hv')]
    exact proper _ hu' _ hv' e

omit [Fintype V] in
lemma mark_choice (G : SimpleGraph V) (C X : Finset V)
    (ic : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (low : ∀ x ∈ X, nbr G X x ≤ 2)
    (ix : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y →
      (∃ z ∈ C, G.Adj x z) → ¬∃ z ∈ C, G.Adj y z)
    (w : Finset ι) (mark : ι → V) (inX : ∀ i ∈ w, mark i ∈ C ∪ X) :
    ∃ T ⊆ C ∪ X, (∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) ∧
      #w + #(w.filter fun i ↦ mark i ∈ C) ≤ 3 * #(w.filter fun i ↦ mark i ∈ T) := by
  let Y := X.filter fun x ↦ ∃ z ∈ C, G.Adj x z
  obtain ⟨f,fix,proper⟩ := mark_extend G X Y (filter_subset _ _) low
    (fun x hx y hy e ↦ ix x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
      (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  let T := fun a : Fin 3 ↦ (C ∪ X).filter fun x ↦ (x ∈ C ∧ a ≠ 2) ∨ (x ∈ X ∧ f x = a)
  let L := fun a ↦ w.filter fun i ↦ mark i ∈ T a
  obtain ⟨a,_,mx⟩ := exists_max_image univ (fun a ↦ #(L a)) univ_nonempty
  refine ⟨T a,filter_subset _ _,?_,?_⟩
  · intro x hx y hy e
    rcases (mem_filter.mp hx).2 with ⟨cx,ax⟩|⟨ux,fx⟩ <;>
      rcases (mem_filter.mp hy).2 with ⟨cy,ay⟩|⟨uy,fy⟩
    · exact ic x cx y cy e
    · exact ax (fy.symm.trans (fix y (mem_filter.mpr ⟨uy,x,cx,e.symm⟩)))
    · exact ay (fx.symm.trans (fix x (mem_filter.mpr ⟨ux,y,cy,e⟩)))
    exact proper x ux y uy e (fx.trans fy.symm)
  have e (b) : #(L b) = ∑ i ∈ w, if mark i ∈ T b then 1 else 0 := by simp [L]
  have bound : (∑ b, #(L b)) ≤ 3 * #(L a) := by
    simpa using sum_le_sum mx
  apply le_trans _ bound
  simp_rw [e]
  have eq : #w + #(w.filter fun i ↦ mark i ∈ C) =
      ∑ i ∈ w, (1 + if mark i ∈ C then 1 else 0) := by simp [sum_add_distrib]
  rw [sum_comm,eq]
  apply sum_le_sum
  intro i hi
  have m := inX i hi
  rw [Fin.sum_univ_three]
  by_cases c : mark i ∈ C
  · simp [T,c]
  have h := (mem_union.mp m).resolve_left c
  have alt : f (mark i) = 0 ∨ f (mark i) = 1 ∨ f (mark i) = 2 := by omega
  rcases alt with h'|h'|h' <;> simp [T,c,h,h']

/- For a pendant the larger side of a maximum cut need not suffice at
threshold two. Carry an explicit flexible second budget from the reserve. -/
def Fund (G : SimpleGraph V) (k r M z : ℕ) :=
  ∃ v t, M ≤ k+v ∧ z ≤ t ∧ v+t+P G 3+r ≤ E G ∧ P G 2 ≤ t ∧
    ∀ J : SimpleGraph V, Flex J 1 1 k → Flex (J ⊔ G) 1 1 (k+v)

lemma Fund.peel (x : V) (deg : G.degree x = 3)
    (u : Fund (G.deleteIncidenceSet x) (k+1) r M z) : Fund G k r M (z+1) := by
  obtain ⟨v,t,hm,ht,c,p,b⟩ := u
  have e := E_del G x
  have a := P_del (G := G) x 2
  have d := P_del (G := G) x 3
  refine ⟨v+1,t+1,by omega,by omega,by omega,by omega,?_⟩
  intro J j
  let H := G.deleteIncidenceSet x
  have cap : Cap (G \ H) 1 1 := Cap.restore x (cap_empty 1 le_rfl)
    (fun _ _ h hx hy ↦ (h.2 (deleteIncidenceSet_adj.mpr ⟨h.1,hx,hy⟩)).elim)
  have f := b _ (j.append cap cap le_rfl le_rfl (.inl ⟨rfl,rfl⟩) (by omega))
  have id : (G \ H) ⊔ H = G := by
    apply le_antisymm (sup_le sdiff_le (G.deleteIncidenceSet_le x))
    intro a b h
    by_cases g : H.Adj a b
    · exact .inr g
    exact .inl ⟨h,g⟩
  change Flex (J ⊔ (G \ H) ⊔ H) 1 1 (k+1+v) at f
  rwa [sup_assoc,id,show k+1+v=k+(v+1) by omega] at f

lemma fund_reserve (G : SimpleGraph V) (L : Finset V) (hd : D G ≤ 3)
    (en : 3*M ≤ 3*k + E (inside G L) + 2)
    (rich : #L + 2*z ≤ E (inside G L) + 1) (unit : 2 ≤ k+z) :
    Fund G k 0 M z := by
  induction z generalizing G L k with
  | zero =>
    have := E_mono (inside_le G L)
    obtain ⟨v,h,c,b⟩ := paid_remainder G hd (.inl (by omega : 2 ≤ k)) (M := M) (by omega)
    exact ⟨v,_,h,Nat.zero_le _,c,le_rfl,b⟩
  | succ z ih =>
    obtain ⟨x,hx,h⟩ : ∃ x ∈ L, 3 ≤ nbr G L x := by
      by_contra! n
      have p : 2 * E (inside G L) ≤ #L * 2 := by
        rw [twice_inside,← smul_eq_mul,← sum_const]
        exact sum_le_sum fun x hx ↦ Nat.le_of_lt_succ (n x hx)
      omega
    have g := (G.degree_le_maxDegree x).trans hd
    have := nbr_add G L x
    have e := E_del (inside G L) x
    rw [degree_inside,if_pos hx] at e
    have eq : (inside G L).deleteIncidenceSet x =
        inside (G.deleteIncidenceSet x) (L.erase x) := by
      ext; simp only [inside,deleteIncidenceSet_adj,mem_erase]; tauto
    rw [eq] at e
    have sz := card_erase_of_mem hx
    have pos := card_pos.mpr (show L.Nonempty from ⟨x,hx⟩)
    apply Fund.peel x (by omega)
    exact ih _ (L.erase x) (D_le _ _ fun y ↦ (degree_mono (G.deleteIncidenceSet_le x) y).trans
      ((G.degree_le_maxDegree y).trans hd)) (by omega) (by omega) (by omega)

def Charge3 (H : SimpleGraph V) (M : ℕ) :=
  ∃ l m, l ≤ M+1 ∧ m ≤ M ∧ Cap H 1 l ∧ l+m+P H 3+1 ≤ E H ∧
    Ach H 1 2 m 0 ∧ ∀ p q, m ≤ p+q → 2*p ≤ m → Ach H 1 2 p q

lemma Fund.add (u : Fund G k r M z) (sep : Separated G H) (c : Charge3 H M)
    (room : M ≤ 2*z+2) : Fund (G ⊔ H) k (r+1) M z := by
  obtain ⟨l,m,hl,hm,cap,s,endp,part⟩ := c
  obtain ⟨v,t,hv,ht,c,p,b⟩ := u
  refine ⟨v+l,t+m,by omega,by omega,?_,?_,?_⟩
  · have := P_join sep 3
    rw [E_join sep]
    omega
  · have f : Flex (G ⊔ H) 1 2 (t+m) := by
      intro i j h
      have a := budget_P G 2 1 2 ⟨le_rfl,by decide,rfl⟩
      by_cases e : m ≤ i
      · exact ((a (i-m) j (by omega)).join endp le_rfl (by decide) (.inr sep)).mono
          (by omega) (by omega)
      let y := i-t
      have v := part y (m-y) (by omega) (by unfold y; omega)
      exact ((a (i-y) (j-(m-y)) (by unfold y; omega)).join v le_rfl (by decide)
        (.inr sep)).mono (by unfold y; omega) (by unfold y; omega)
    apply Budget.le
    rintro a b ⟨ha,hb,e⟩
    rcases (show a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f
    exact fun i j eq ↦ (f j i (by omega)).swap
  intro J j
  rw [← sup_assoc,← add_assoc]
  exact (b _ j).append cap cap le_rfl le_rfl (.inl ⟨rfl,rfl⟩) (by omega)

lemma fund_family (G : SimpleGraph V) (w : Finset ι) (A : ι → Finset V)
    (L : Finset V) (hd : D G ≤ 3) (units : 2 ≤ k+z) (room : M ≤ 2*z+2)
    (rich : #L + 2*z ≤ E (inside G L) + 1) (en : 3*M ≤ 3*k + E (inside G L) + 2)
    (dis : (↑w : Set ι).PairwiseDisjoint A)
    (res : ∀ i ∈ w, Disjoint (A i) L)
    (cl : ∀ i ∈ w, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ A i)
    (cost : ∀ i ∈ w, Charge3 (inside G (A i)) M) :
    Paid G k #w M := by
  suffices Fund G k #w M z by
    obtain ⟨v,t,hv,_,c,p,b⟩ := this
    exact ⟨v,hv,by omega,b⟩
  induction w using Finset.induction_on generalizing G with
  | empty => rw [card_empty]; exact fund_reserve G L hd en rich units
  | @insert i w hi ih =>
    have a := mem_insert_self i w
    have sub := subset_insert i w
    have eq := inside_drop G (res i a)
    have di (j) (hj : j ∈ w) : Disjoint (A i) (A j) :=
      dis a (sub hj) (fun e ↦ hi (e.symm ▸ hj))
    have hh : D (dropSet G (A i)) ≤ 3 := D_le _ _ fun x ↦
      (degree_mono (inside_le _ _) x).trans ((G.degree_le_maxDegree x).trans hd)
    have u := ih (dropSet G (A i)) hh (eq.symm ▸ rich) (eq.symm ▸ en)
      (fun _ hj _ hl ↦ dis (sub hj) (sub hl)) (fun j hj ↦ res j (sub hj))
      (fun j hj x hx y h ↦ cl j (sub hj) x hx y (drop_adj.mp h).1)
      (fun j hj ↦ by rw [inside_drop G (di j hj)]; exact cost j (sub hj))
    obtain ⟨e,sep⟩ := split_inside G (A i) (cl i a)
    have paid := u.add sep (cost i a) room
    rwa [e,← card_insert_of_notMem hi] at paid

lemma charge_leaf (G : SimpleGraph V) (A : Finset V) (x : V) (hx : x ∉ A)
    (hd : D G ≤ 3) (leaf : nbr G A x = 1) (odd : Odd #A)
    (size : #A/2 ≤ M) (en : E (inside G A) = 3*(#A/2)+1) :
    Charge3 (inside G (insert x A)) M := by
  let H := inside G (insert x A)
  let m := #A/2
  have sz := card_insert_of_notMem hx
  rw [Nat.odd_iff] at odd
  have hs : ∀ y z, H.Adj y z → y ∈ insert x A := fun _ _ h ↦ h.2.1
  have ca := cap_half H (a := 1) le_rfl (↑(insert x A)) hs
  rw [Set.ncard_coe_finset] at ca
  have id : #A = 2*m+1 := by unfold m; omega
  have third : P H 3 ≤ m := by
    obtain ⟨T,sub,l,c⟩ := half_cut G A
    have low : D (dropSet H T) ≤ 2 := by
      apply D_le
      intro y
      let U := insert x (A \ T)
      have r : dropSet H T ≤ inside G U := by
        have f (z) (h : z ∈ insert x A) (k : z ∉ T) : z ∈ U :=
          mem_insert.mpr ((mem_insert.mp h).imp_right fun h ↦ mem_sdiff.mpr ⟨h,k⟩)
        intro i j e
        obtain ⟨h,a,b⟩ := drop_adj.mp e
        exact ⟨h.1,f i h.2.1 a,f j h.2.2 b⟩
      apply (degree_mono r y).trans
      rw [degree_inside]
      split
      next h =>
        unfold U
        rw [nbr_insert G (fun e ↦ hx (mem_sdiff.mp e).1)]
        rcases mem_insert.mp h with rfl|h
        · have := nbr_mono (G := G) (show A \ T ⊆ A from sdiff_subset) y
          simp only [wt,if_neg (show ¬G.Adj y y from fun h ↦ h.ne rfl)]
          omega
        have n := (c y h).trans ((G.degree_le_maxDegree y).trans hd)
        unfold wt
        split <;> omega
      exact Nat.zero_le _
    apply Budget.le
    rintro a b ⟨ha,hb,e⟩
    by_cases mid : a = 2 ∧ b = 2
    · obtain ⟨rfl,rfl⟩ := mid
      have j := vertex_row H _ hs ha hb (t := 4) le_rfl
      exact fun p q hp ↦ j p q (by omega)
    have f : Flex (dropSet H T) a b 0 := by
      intro p q _
      by_cases g : D (dropSet H T) < a
      · exact (red (cap_zero g) hb).mono (Nat.zero_le _) (Nat.zero_le _)
      exact (blue (cap_zero (G := dropSet H T) (a := b) (by omega)) ha).mono
        (Nat.zero_le _) (Nat.zero_le _)
    exact fun p q hp ↦ flex_drop H T f p q (l.trans hp)
  refine ⟨m+1,m,by omega,size,ca.mono le_rfl (by omega),?_,?_,?_⟩
  · have e : E H = 3*m+2 := by unfold H; rw [inside_insert G hx,leaf,en]
    change m+1+m+P H 3+1 ≤ E H
    omega
  · have cc := cap_half (inside G A) (a := 1) le_rfl (↑A) (fun _ _ e ↦ e.2.1)
    rw [Set.ncard_coe_finset] at cc
    refine ⟨inside G A,fun _ _ e ↦ ⟨e.1,mem_insert_of_mem e.2.1,mem_insert_of_mem e.2.2⟩,cc,?_⟩
    have unique (y z) (e : (H \ inside G A).Adj y z) :
        y = x ∧ z ∈ A ∧ G.Adj x z ∨ z = x ∧ y ∈ A ∧ G.Adj x y := by
      rcases mem_insert.mp e.1.2.1 with rfl|a <;> rcases mem_insert.mp e.1.2.2 with rfl|b
      · exact (e.1.ne rfl).elim
      · exact .inl ⟨rfl,b,e.1.1⟩
      · exact .inr ⟨rfl,a,e.1.1.symm⟩
      exact (e.2 ⟨e.1.1,a,b⟩).elim
    apply cap_unique
    intro y z t e f
    rw [nbr_card] at leaf
    rcases unique y z e with ⟨g,a,b⟩|⟨g,a,b⟩ <;>
      rcases unique y t f with ⟨j,c,d⟩|⟨j,c,d⟩
    · exact card_le_one.mp leaf.le z (mem_filter.mpr ⟨a,b⟩) t (mem_filter.mpr ⟨c,d⟩)
    · exact (d.ne g.symm).elim
    · exact (b.ne j.symm).elim
    exact g.trans j.symm
  intro p q h l
  exact (vertex_test H _ hs (a := 2) (b := 1) (p := q) (q := p)
    (by decide) le_rfl (by omega)).swap

lemma two_at {x a b c : V} (hd : G.degree x = 2)
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c) (ne : a ≠ b) :
    c = a ∨ c = b := by
  by_contra! h
  have sub : ({c,a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_neighborFinset]
    rcases hi with rfl|rfl|rfl <;> assumption
  have hh := card_le_card sub
  rw [card_neighborFinset_eq_degree,hd] at hh
  simp [h.1,h.2,ne] at hh

def Port3 (G : SimpleGraph V) (S : Set V) (A : Finset V) (x : V) :=
  x ∈ S ∧ nbr G A x = 1 ∧ ∀ y ∈ A, ∀ z, G.Adj y z → z ∉ A → z = x

lemma Barrier.port (b : Barrier G S u B) (hd : D G = 3) {i : ι}
    (hi : i ∈ pieces G u B) : ∃ x, Port3 G S (B i).toFinset x := by
  let A := (B i).toFinset
  have hu := (mem_filter.mp hi).1
  have e : (∑ x ∈ S.toFinset, nbr G A x) = 1 := by
    rw [← (b.single hd hi).1]
    symm
    apply exits_comm
    · exact Finset.disjoint_left.mpr fun x hx hy ↦
        b.away i hu x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
    exact fun x hx y h hn ↦ Set.mem_toFinset.mpr
      (b.closed i hu x (Set.mem_toFinset.mp hx) y h (fun e ↦ hn (Set.mem_toFinset.mpr e)))
  obtain ⟨x,hx,p⟩ : ∃ x ∈ S.toFinset, 0 < nbr G A x := by
    by_contra! h
    rw [sum_eq_zero (fun y hy ↦ Nat.eq_zero_of_le_zero (h y hy))] at e
    contradiction
  have v := sum_erase_add S.toFinset (fun y ↦ nbr G A y) hx
  refine ⟨x,Set.mem_toFinset.mp hx,show nbr G A x = 1 by omega,?_⟩
  intro y hy z g hn
  have zs : z ∈ S.toFinset := Set.mem_toFinset.mpr (by_contra fun h ↦
    hn (Set.mem_toFinset.mpr (b.closed i hu y (Set.mem_toFinset.mp hy) z g h)))
  by_contra ne
  have le := single_le_sum (f := fun y ↦ nbr G A y) (fun _ _ ↦ Nat.zero_le _)
    (mem_erase.mpr ⟨ne,zs⟩)
  have l : 0 < nbr G A z := by
    rw [nbr_card]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,g.symm⟩⟩
  omega

omit [Fintype V] in
lemma Port3.hit {A : Finset V} {x : V} (p : Port3 G S A x) : ∃ y ∈ A, G.Adj x y := by
  have h := p.2.1
  rw [nbr_card] at h
  obtain ⟨y,e⟩ := card_pos.mp (by omega : 0 < #(A.filter (G.Adj x)))
  exact ⟨y,mem_filter.mp e⟩

def Thin3 (G : SimpleGraph V) (S : Set V) (u : Finset ι) (B : ι → Set V) :=
  ∀ i ∈ u, ∀ A : Set V, A ⊆ B i → Odd A.ncard →
    (∀ x ∈ A, ∀ y, G.Adj x y → y ∉ S → y ∈ A) → (B i).ncard ≤ A.ncard

lemma Barrier.thin (b : Barrier G S u B) :
    ∃ C, Barrier G S u C ∧ Thin3 G S u C := by
  let R := fun i (A : Set V) ↦ A ⊆ B i ∧ Odd A.ncard ∧
    ∀ x ∈ A, ∀ y, G.Adj x y → y ∉ S → y ∈ A
  have ex (i) (h : i ∈ u) : ∃ A, R i A ∧ ∀ L, R i L → A.ncard ≤ L.ncard := by
    have e : ∃ n, ∃ A, R i A ∧ A.ncard = n :=
      ⟨_,B i,⟨Set.Subset.rfl,b.odd i h,b.closed i h⟩,rfl⟩
    obtain ⟨A,a,eq⟩ := Nat.find_spec e
    exact ⟨A,a,fun L hl ↦ eq.le.trans (Nat.find_min' e ⟨L,hl,rfl⟩)⟩
  choose! C c using ex
  refine ⟨C,⟨⟨fun i hi ↦ (c i hi).1.2.1,fun i hi x hx ↦ b.away _ hi _ ((c i hi).1.1 hx),
    fun i hi ↦ (c i hi).1.2.2,fun i hi j hj x hx hy ↦
      b.unique i hi j hj x ((c i hi).1.1 hx) ((c j hj).1.1 hy)⟩,
    fun i hi x hx ↦ b.full i hi x ((c i hi).1.1 hx),b.tight,b.least⟩,?_⟩
  exact fun i hi A sub odd cl ↦ (c i hi).2 A ⟨sub.trans (c i hi).1.1,odd,cl⟩

lemma forced_neighbor (hd : D G = 3) {x y a c : V} (ha : a ∈ S) (hc : c ∈ S)
    (na : a ≠ c) (ny : y ∉ S) (e : G.Adj x y) (f : G.Adj x a) (g : G.Adj x c)
    {z : V} (hz : z ∉ S) (h : G.Adj x z) : z = y := by
  by_contra ne
  have sub : ({z,y,a,c} : Finset V) ⊆ G.neighborFinset x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_neighborFinset]
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have hh := (card_le_card sub).trans ((card_neighborFinset_eq_degree G x).le.trans
    ((G.degree_le_maxDegree x).trans hd.le))
  have za : z ≠ a := fun e ↦ hz (e.symm ▸ ha)
  have zc : z ≠ c := fun e ↦ hz (e.symm ▸ hc)
  have ya : y ≠ a := fun e ↦ ny (e.symm ▸ ha)
  have yc : y ≠ c := fun e ↦ ny (e.symm ▸ hc)
  simp [ne,za,zc,ya,yc,na] at hh

lemma Thin3.no_pair (t : Thin3 G S u B) (b : Barrier G S u B)
    {i : ι} (hi : i ∈ u) {x y : V} (hx : x ∈ B i) (e : G.Adj x y) (hy : y ∉ S)
    (fx : ∀ z, z ∉ S → G.Adj x z → z = y)
    (fy : ∀ z, z ∉ S → G.Adj y z → z = x) : False := by
  have mem := b.closed i hi x hx y e hy
  have sub : ({x,y} : Set V) ⊆ B i := Set.insert_subset hx (Set.singleton_subset_iff.mpr mem)
  have n := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [Set.ncard_pair e.ne] at n
  have odd := b.odd i hi
  rw [Nat.odd_iff] at odd
  have h := t i hi (B i \ {x,y}) Set.sdiff_subset (Nat.odd_iff.mpr (by omega)) (by
    intro z hz w g hn
    refine ⟨b.closed i hi z hz.1 w g hn,?_⟩
    rintro (rfl|hw)
    · exact hz.2 (Or.inr (fx z (b.away i hi z hz.1) g.symm))
    have eq : w = y := hw
    subst w
    exact hz.2 (Or.inl (fy z (b.away i hi z hz.1) g.symm)))
  omega

lemma Barrier.dis (b : Barrier G S u B) {i j : ι} (hi : i ∈ u) (hj : j ∈ u) (ne : i ≠ j) :
    Disjoint (B i).toFinset (B j).toFinset := Finset.disjoint_left.mpr fun x hx hy ↦
  ne (b.unique i hi j hj x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))

lemma Barrier.off (b : Barrier G S u B) {i : ι} (hi : i ∈ u) {x : V}
    (hx : x ∈ S) : x ∉ (B i).toFinset := fun h ↦ b.away i hi x (Set.mem_toFinset.mp h) hx

lemma Barrier.link (b : Barrier G S u B) {i : ι} {x : V} (hx : x ∈ S) :
    ∃ j ∈ u, j ≠ i ∧ ∃ y ∈ (B j).toFinset, G.Adj x y := by
  have h := b.two hx
  let w := u.filter fun j ↦ ∃ y ∈ B j, G.Adj x y
  change 2 ≤ #w at h
  have hn : (w.erase i).Nonempty := by
    by_contra n
    have sub : w ⊆ {i} := fun j hj ↦ mem_singleton.mpr (by_contra fun ne ↦
      n ⟨j,mem_erase.mpr ⟨ne,hj⟩⟩)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨j,hj⟩ := hn
  obtain ⟨ne,a⟩ := mem_erase.mp hj
  obtain ⟨hu,y,hy,g⟩ := mem_filter.mp a
  exact ⟨j,hu,ne,y,Set.mem_toFinset.mpr hy,g⟩

set_option maxHeartbeats 1200000 in
lemma Barrier.select3 (b : Barrier G S u B) (hd : D G = 3)
    (w : Finset ι) (T L : Finset V) (port : ι → V)
    (sub : w ⊆ pieces G u B) (many : deficiency G ≤ #w) (pos : 1 ≤ #T)
    (ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) (deg : ∀ x ∈ T, G.degree x = 3)
    (pp : ∀ i ∈ w, Port3 G S (B i).toFinset (port i))
    (keep : ∀ i ∈ w, Disjoint (B i).toFinset T)
    (kill : ∀ i ∈ w, port i ∉ T → ∀ y, G.Adj (port i) y → y ∉ (B i).toFinset → y ∈ T)
    (res : ∀ i ∈ w, Disjoint (B i).toFinset L) (off : ∀ x ∈ S, x ∉ L)
    (size : ∀ i ∈ w, (B i).ncard/2 ≤ M)
    (big : 2 ≤ M) (rich : #L + 2*(M/2) ≤ E (inside (dropSet G T) L) + 1)
    (en : 3*M ≤ 3*#T + E (inside (dropSet G T) L) + 2) : Sharp G := by
  let A := fun i ↦ (B i).toFinset
  let F := fun i ↦ if port i ∈ T then A i else insert (port i) (A i)
  let H := dropSet G T
  have hu (i) (hi : i ∈ w) := (mem_filter.mp (sub hi)).1
  have dh : D H ≤ 3 := D_le _ _ fun x ↦
    (degree_mono (inside_le _ _) x).trans ((G.degree_le_maxDegree x).trans hd.le)
  have mem (i) (hi : i ∈ w) (x) (hx : x ∈ F i) :
      x ∈ A i ∨ x = port i ∧ port i ∉ T := by
    unfold F at hx
    split at hx
    · exact .inl hx
    next e => exact (mem_insert.mp hx).symm.imp_right fun h ↦ ⟨h,e⟩
  have incl (i) : A i ⊆ F i := by unfold F; split <;> simp
  refine Paid.sharp hd (M := M) ?_ many
  apply Paid.drop T ind deg
  refine fund_family H w F L dh (z := M/2) (by omega) (by omega) rich en ?_ ?_ ?_ ?_
  · intro i hi j hj ne
    have dis := Finset.disjoint_left.mp (b.dis (hu i hi) (hu j hj) ne)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem i hi x hx with a|⟨rfl,n⟩ <;> rcases mem j hj _ hy with c|⟨d,m⟩
    · exact dis a c
    · exact b.off (hu i hi) (pp j hj).1 (d ▸ a)
    · exact b.off (hu j hj) (pp i hi).1 c
    obtain ⟨y,a,g⟩ := (pp j hj).hit
    have e := kill i hi n y (d.symm ▸ g) (fun h ↦ dis h a)
    exact Finset.disjoint_left.mp (keep j hj) a e
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem i hi x hx with a|⟨rfl,_⟩
    · exact Finset.disjoint_left.mp (res i hi) a hy
    exact off _ (pp i hi).1 hy
  · intro i hi x hx y e
    obtain ⟨g,n,m⟩ := drop_adj.mp e
    by_cases a : y ∈ A i
    · exact incl i a
    rcases mem i hi x hx with c|⟨rfl,t⟩
    · have eq := (pp i hi).2.2 x c y g a
      subst y
      simp [F,m]
    exact (m (kill i hi t y g a)).elim
  intro i hi
  have p := pp i hi
  have eq : inside H (A i) = inside G (A i) := inside_drop G (keep i hi).symm
  have e : E (inside H (A i)) = 3*(#(A i)/2)+1 := by
    rw [eq,(b.single hd (sub hi)).2,Set.ncard_eq_toFinset_card']
  have s : #(A i)/2 ≤ M := by simpa [A,Set.ncard_eq_toFinset_card'] using size i hi
  unfold F
  split
  · let J := inside H (A i)
    have hs : ∀ x y, J.Adj x y → x ∈ A i := fun _ _ h ↦ h.2.1
    have dj : D J ≤ 3 := D_le _ _ fun x ↦
      (degree_mono (inside_le _ _) x).trans ((H.degree_le_maxDegree x).trans dh)
    have c := cap_half J (a := 1) le_rfl (↑(A i)) hs
    rw [Set.ncard_coe_finset] at c
    have f := budget_P J 2 1 2 ⟨le_rfl,by decide,rfl⟩
    have t := cut_budget J _ hs dj 2 le_rfl
    have g := cut_budget J _ hs dj 3 (by decide)
    refine ⟨_,_,s.trans (Nat.le_succ _),s,c,?_,f _ _ (by omega),fun _ _ h _ ↦ f _ _ (t.trans h)⟩
    change #(A i)/2 + #(A i)/2 + P J 3 + 1 ≤ E J
    change E J = _ at e
    omega
  next hn =>
    refine charge_leaf H (A i) _ (b.off (hu i hi) p.1) dh ?_ ?_ s e
    · rw [← p.2.1,nbr_card,nbr_card]
      congr 1
      ext y
      simp only [mem_filter,H,drop_adj]
      exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,hn,Finset.disjoint_left.mp (keep i hi) h.1⟩⟩
    simpa [A,Set.ncard_eq_toFinset_card'] using b.odd i (hu i hi)

set_option maxHeartbeats 1800000 in
lemma Barrier.normal3 (b : Barrier G S u B) (thin : Thin3 G S u B)
    (hd : D G = 3) (bad : 0 < deficiency G)
    (port : ι → V) (pp : ∀ i ∈ pieces G u B, Port3 G S (B i).toFinset (port i))
    (single : ∀ i ∈ pieces G u B, ∀ j ∈ pieces G u B,
      G.degree (port i) = 2 → port i = port j → i = j) : Sharp G := by
  let W := pieces G u B
  let A := fun i ↦ (B i).toFinset
  have sub : W ⊆ u := filter_subset _ _
  obtain ⟨o,ho,mx⟩ := exists_max_image W (fun j ↦ (B j).ncard) (b.nonempty bad (by omega))
  let w := W.erase o
  have er : w ⊆ W := erase_subset _ _
  let C := S.toFinset.filter fun x ↦ G.degree x = 3
  let X := univ.filter fun x ↦ (∃ j ∈ u, j ∉ W ∧ x ∈ A j) ∧
    ∃ a ∈ S, G.degree a = 2 ∧ G.Adj x a
  have xc (x) (hx : x ∈ X) := (mem_filter.mp hx).2
  have cc (x) (hx : x ∈ C) : x ∈ S ∧ G.degree x = 3 := by simpa [C] using hx
  have out (x) (hx : x ∈ X) : x ∉ S := by
    obtain ⟨j,hj,_,a⟩ := (xc x hx).1
    exact b.away j hj x (Set.mem_toFinset.mp a)
  have off (i) (hi : i ∈ W) : Disjoint (A i) (C ∪ X) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hy with c|c
    · exact b.off (sub hi) (cc x c).1 hx
    obtain ⟨j,hj,n,a⟩ := (xc x c).1
    exact n ((b.unique i (sub hi) j hj x (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp a)) ▸ hi)
  have dg (x) (hx : x ∈ C ∪ X) : G.degree x = 3 := by
    rcases mem_union.mp hx with h|h
    · exact (cc x h).2
    obtain ⟨j,hj,_,a⟩ := (xc x h).1
    exact (b.full j hj x (Set.mem_toFinset.mp a)).trans hd
  have low (x) (hx : x ∈ X) : nbr G X x ≤ 2 := by
    obtain ⟨a,ha,_,g⟩ := (xc x hx).2
    have p : 0 < nbr G Xᶜ x := by
      rw [nbr_card]
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_compl.mpr fun h ↦ out a h ha,g⟩⟩
    have := nbr_add G X x
    have := (G.degree_le_maxDegree x).trans hd.le
    omega
  have force (x) (hx : x ∈ X) (y) (hy : y ∈ X) (e : G.Adj x y)
      (h : ∃ z ∈ C, G.Adj x z) : ∀ z, z ∉ S → G.Adj x z → z = y := by
    obtain ⟨a,ha,d,g⟩ := (xc x hx).2
    obtain ⟨c,hc,f⟩ := h
    obtain ⟨sc,l⟩ := cc c hc
    have ne : a ≠ c := fun h ↦ by subst c; omega
    exact fun _ hz k ↦ forced_neighbor hd ha sc ne (out y hy) e g f hz k
  have ix (x) (hx : x ∈ X) (y) (hy : y ∈ X) (e : G.Adj x y)
      (h : ∃ z ∈ C, G.Adj x z) (g : ∃ z ∈ C, G.Adj y z) : False := by
    obtain ⟨j,hj,_,a⟩ := (xc x hx).1
    exact thin.no_pair b hj (Set.mem_toFinset.mp a) e (out y hy)
      (force x hx y hy e h) (force y hy x hx e.symm g)
  have : Nonempty V := ⟨port o⟩
  have ex (i) (h : i ∈ w) : ∃ x, x ∈ C ∪ X ∧ (port i = x ∨
      G.degree (port i) = 2 ∧ ∀ y, G.Adj (port i) y → y ∉ A i → y = x) := by
    have p := pp i (er h)
    by_cases d : G.degree (port i) = 3
    · exact ⟨port i,⟨mem_union_left _ (mem_filter.mpr
        ⟨Set.mem_toFinset.mpr p.1,d⟩),.inl rfl⟩⟩
    have := b.degree_two p.1
    have := (G.degree_le_maxDegree (port i)).trans hd.le
    have two : G.degree (port i) = 2 := by omega
    obtain ⟨j,hj,ne,x,a,e⟩ := b.link (i := i) p.1
    have n : j ∉ W := by
      intro l
      have eq := (pp j l).2.2 x a _ e.symm (b.off hj p.1)
      exact ne (single i (er h) j l two eq).symm
    obtain ⟨t,ht,g⟩ := p.hit
    have nt : x ≠ t := fun eq ↦ Finset.disjoint_left.mp (b.dis hj (sub (er h)) ne) a (eq.symm ▸ ht)
    exact ⟨x,⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      ⟨j,hj,n,a⟩,port i,p.1,two,e.symm⟩),.inr ⟨two,fun y f l ↦
        (two_at two e g f nt).resolve_right (fun eq ↦ l (eq.symm ▸ ht))⟩⟩⟩
  choose! mark mk using ex
  obtain ⟨T,ts,ind,cnt⟩ := mark_choice G C X
    (fun x hx y hy ↦ b.independent hd x (cc x hx).1 y (cc y hy).1)
    low ix w mark (fun i hi ↦ (mk i hi).1)
  let v := w.filter fun i ↦ mark i ∈ T
  have sv : v ⊆ w := filter_subset _ _
  have many : deficiency G ≤ #v := by
    let Z := S.toFinset.filter fun x ↦ G.degree x = 2
    have l : #(w.filter fun i ↦ mark i ∉ C) ≤ #Z := by
      have d (i) (hi : i ∈ w) (n : mark i ∉ C) : G.degree (port i) = 2 := by
        rcases (mk i hi).2 with e|e
        · have p := (pp i (er hi)).1
          have := b.degree_two p
          have := (G.degree_le_maxDegree (port i)).trans hd.le
          by_contra hn
          exact n (e ▸ (show port i ∈ C from mem_filter.mpr ⟨Set.mem_toFinset.mpr p,by omega⟩))
        exact e.1
      apply card_le_card_of_injOn port
      · intro i hi
        obtain ⟨a,n⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨Set.mem_toFinset.mpr (pp i (er a)).1,d i a n⟩
      intro i hi j hj eq
      obtain ⟨a,n⟩ := mem_filter.mp hi
      exact single i (er a) j (er (mem_filter.mp hj).1) (d i a n) eq
    have z : (∑ x ∈ S.toFinset, G.degree x) + #Z ≤ 3*S.ncard := by
      rw [show #Z = ∑ x ∈ S.toFinset, if G.degree x = 2 then 1 else 0 by simp [Z],
        ← sum_add_distrib,Set.ncard_eq_toFinset_card',mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x _
      have := (G.degree_le_maxDegree x).trans hd.le
      split <;> omega
    have g := b.cubic_count hd
    have eq : #w = #(pieces G u B)-1 := card_erase_of_mem ho
    have := card_filter_add_card_filter_not (s := w) (fun i ↦ mark i ∈ C)
    change _ ≤ 3 * #v at cnt
    omega
  have pos : 1 ≤ #T := by
    obtain ⟨i,hi⟩ := card_pos.mp (bad.trans_le many)
    exact card_pos.mpr ⟨_,(mem_filter.mp hi).2⟩
  have eq := inside_drop G (off o ho |>.symm.mono_left ts)
  have e : E (inside (dropSet G T) (A o)) = 3*((B o).ncard/2)+1 := by
    rw [eq,(b.single hd ho).2]
  have n := b.order ho
  have sz : #(A o) = (B o).ncard := by rw [Set.ncard_eq_toFinset_card']
  refine b.select3 hd v T (A o) port (sv.trans er) many pos ind (fun x hx ↦ dg x (ts hx))
    (fun i hi ↦ pp i (er (sv hi))) (fun i hi ↦ (off i (er (sv hi))).mono_right ts)
    ?_ (fun i hi ↦ b.dis (sub (er (sv hi))) (sub ho) (mem_erase.mp (sv hi)).1)
    (fun _ h ↦ b.off (sub ho) h) (M := (B o).ncard/2)
    (fun i hi ↦ Nat.div_le_div_right (mx i (er (sv hi)))) (by omega) (by omega) (by omega)
  intro i hi hn y g a
  have m := (mem_filter.mp hi).2
  rcases (mk i (sv hi)).2 with h|h
  · exact (hn (h.symm ▸ m)).elim
  exact (h.2 y g a).symm ▸ m

lemma Barrier.part3 (b : Barrier G S u B) (hd : D G = 3)
    (w : Finset ι) (T : Set V) (L : Finset V) (sub : w ⊆ u) (st : T ⊆ S)
    (many : T.ncard < #w) (incl : ∀ i ∈ w, (B i).toFinset ⊆ L)
    (cl : ∀ x ∈ L, ∀ y, G.Adj x y → y ∈ L)
    (cov : ∀ x ∈ S, x ∈ L → x ∈ T) :
    0 < E (inside G L) ∧ D (inside G L) = 3 ∧ 0 < deficiency (inside G L) := by
  let H := inside G L
  have full (i) (hi : i ∈ w) (x) (hx : x ∈ B i) : H.degree x = 3 := by
    have a := incl i hi (Set.mem_toFinset.mpr hx)
    have eq : H.neighborFinset x = G.neighborFinset x := by
      ext y
      rw [mem_neighborFinset,mem_neighborFinset]
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,a,cl x a y h⟩⟩
    rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree,b.full i (sub hi) x hx,hd]
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (b.odd i (sub hi)).pos.ne'
  have l := full i hi x hx
  have d : D H = 3 := le_antisymm (D_le _ _ fun y ↦
    (degree_mono (inside_le G L) y).trans ((G.degree_le_maxDegree y).trans hd.le))
    (l.ge.trans (H.degree_le_maxDegree x))
  have e := E_del H x
  have blk : Blocks H T w B := by
    refine ⟨fun j hj ↦ b.odd j (sub hj),fun j hj y hy h ↦ b.away j (sub hj) y hy (st h),
      ?_,fun j hj k hk ↦ b.unique j (sub hj) k (sub hk)⟩
    exact fun j hj y hy z g hn ↦ b.closed j (sub hj) y hy z g.1 (fun h ↦ hn (cov z h g.2.2))
  have := def_bound H T w B blk (fun j hj y hy ↦ (full j hj y hy).trans d.symm)
  change 0 < E H ∧ D H = 3 ∧ 0 < deficiency H
  omega

set_option maxHeartbeats 1400000 in
lemma Barrier.paired3 (b : Barrier G S u B) (hd : D G = 3) (ih : Smaller (E G))
    {i j : ι} (hi : i ∈ pieces G u B) (hj : j ∈ pieces G u B) (ne : i ≠ j)
    (ord : (B i).ncard ≤ (B j).ncard) {x : V} (d : G.degree x = 2)
    (p : Port3 G S (B i).toFinset x) (q : Port3 G S (B j).toFinset x) : Sharp G := by
  let A := (B i).toFinset
  let L := (B j).toFinset
  have ui := (mem_filter.mp hi).1
  have uj := (mem_filter.mp hj).1
  have dis := b.dis ui uj ne
  obtain ⟨a,ha,g⟩ := p.hit
  obtain ⟨y,hy,h⟩ := q.hit
  have ay : a ≠ y := fun e ↦ Finset.disjoint_left.mp dis ha (e.symm ▸ hy)
  have two (z) (e : G.Adj x z) := two_at d g h e ay
  have dy := (b.full j uj y (Set.mem_toFinset.mp hy)).trans hd
  by_cases one : deficiency G ≤ 1
  · let T : Finset V := {y}
    have eq : inside (dropSet G T) (L.erase y) = inside G (L.erase y) :=
      inside_drop _ (by simp [T])
    have e := (b.single hd hj).2
    have t := inside_insert G (notMem_erase y L)
    rw [insert_erase (show y ∈ L from hy)] at t
    have n := nbr_add G (L.erase y) y
    have u : 1 ≤ nbr G (L.erase y)ᶜ y := by
      rw [nbr_card]
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_compl.mpr (fun m ↦
        b.off uj p.1 (mem_erase.mp m).2),h.symm⟩⟩
    have sz : #L = (B j).ncard := by rw [Set.ncard_eq_toFinset_card']
    have k := card_erase_of_mem (show y ∈ L from hy)
    have bo := b.order hj
    have odd := b.odd j uj
    rw [Nat.odd_iff] at odd
    have ct : #T = 1 := card_singleton _
    change E (inside G L) = _ at e
    refine b.select3 hd {i} T (L.erase y) (fun _ ↦ x) (by simpa using hi)
      (by simpa using one) ct.ge ?_ ?_ ?_ ?_ ?_ ?_ ?_ (M := (B j).ncard/2)
      ?_ (by omega) (by rw [eq]; omega) (by rw [eq]; omega)
    · simp [T]
    · simpa [T] using dy
    · simpa using p
    · simpa [T,A] using (show y ∉ A from fun m ↦ Finset.disjoint_left.mp dis m hy)
    · intro l hl _ z ez nz
      obtain rfl := mem_singleton.mp hl
      exact mem_singleton.mpr ((two z ez).resolve_left (fun e ↦ nz (e.symm ▸ ha)))
    · intro l hl
      obtain rfl := mem_singleton.mp hl
      exact dis.mono_right (erase_subset _ _)
    · exact fun _ m e ↦ b.off uj m (mem_erase.mp e).2
    intro l hl
    obtain rfl := mem_singleton.mp hl
    exact Nat.div_le_div_right ord
  let U := insert x (A ∪ L)
  have cl (v) (hv : v ∈ U) (z) (e : G.Adj v z) : z ∈ U := by
    rcases mem_insert.mp hv with rfl|m
    · rcases two z e with rfl|rfl <;> simp [U,A,L,ha,hy]
    by_cases k : z ∈ A ∪ L
    · exact mem_insert_of_mem k
    apply mem_insert.mpr
    left
    rcases mem_union.mp m with a|a
    · exact p.2.2 v a z e (fun l ↦ k (mem_union_left _ l))
    exact q.2.2 v a z e (fun l ↦ k (mem_union_right _ l))
  have xp : x ∈ U := mem_insert_self _ _
  have cj : #({i,j} : Finset ι) = 2 := by simp [ne]
  obtain ⟨e₁,d₁,r₁⟩ := b.part3 hd {i,j} {x} U (by intro k hk; rcases mem_insert.mp hk with rfl|e; exact ui; exact (mem_singleton.mp e).symm ▸ uj)
    (Set.singleton_subset_iff.mpr p.1) (by simp [ne]) (by
      intro l hl z hz
      rcases mem_insert.mp hl with rfl|a
      · exact mem_insert_of_mem (mem_union_left _ hz)
      obtain rfl := mem_singleton.mp a
      exact mem_insert_of_mem (mem_union_right _ hz)) cl (by
        intro z hz h
        rcases mem_insert.mp h with a|a
        · exact a
        exact ((mem_union.mp a).elim (b.off ui hz) (b.off uj hz)).elim)
  have sz := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr p.1)
  rw [Set.ncard_singleton] at sz
  have le : ({i,j} : Finset ι) ⊆ u := by intro k hk; rcases mem_insert.mp hk with rfl|e; exact ui; exact (mem_singleton.mp e).symm ▸ uj
  obtain ⟨e₂,d₂,r₂⟩ := b.part3 hd (u \ {i,j}) (S \ {x}) Uᶜ sdiff_subset Set.sdiff_subset
    (by rw [card_sdiff_of_subset le,cj,b.tight]; omega) (by
      intro l hl z hz
      obtain ⟨hl,n⟩ := mem_sdiff.mp hl
      simp only [mem_insert,mem_singleton,not_or] at n
      apply mem_compl.mpr
      intro a
      rcases mem_insert.mp a with rfl|a
      · exact b.off hl p.1 hz
      exact (mem_union.mp a).elim (Finset.disjoint_left.mp (b.dis hl ui n.1) hz)
        (Finset.disjoint_left.mp (b.dis hl uj n.2) hz))
    (fun v hv z e ↦ mem_compl.mpr fun h ↦ mem_compl.mp hv (cl z h v e.symm))
    (fun v hv hn ↦ ⟨hv,fun eq ↦ mem_compl.mp hn ((show v = x from eq).symm ▸ xp)⟩)
  obtain ⟨eq,sep⟩ := split_inside G U cl
  have e := E_join sep
  rw [eq] at e
  change 0 < E (dropSet G U) at e₂
  have a₁ := (ih (inside G U) (by omega)).two d₁.ge r₁
  have a₂ := (ih (dropSet G U) (by omega)).two d₂.ge r₂
  intro N
  have v : Cost (dropSet G U ⊔ inside G U) N ≤ Cost (dropSet G U) N + Cost (inside G U) N := by
    unfold Cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ P_join sep _
  rw [eq] at v
  exact v.trans ((Nat.add_le_add (a₂ N) (a₁ N)).trans e.ge)

lemma cubic_links (b : Barrier G S u B) (h : D G = 3) (bad : 0 < deficiency G)
    (links : ∃ x ∈ S, G.degree x = 2) (ih : Smaller (E G)) : Sharp G := by
  obtain ⟨B,b,thin⟩ := b.thin
  obtain ⟨x,hx,_⟩ := links
  have : Nonempty V := ⟨x⟩
  have ex (i) (a : i ∈ pieces G u B) : ∃ y, Port3 G S (B i).toFinset y := b.port h a
  choose! port pp using ex
  by_cases single : ∀ i ∈ pieces G u B, ∀ j ∈ pieces G u B,
      G.degree (port i) = 2 → port i = port j → i = j
  · exact b.normal3 thin h bad port pp single
  push Not at single
  obtain ⟨i,hi,j,hj,d,e,ne⟩ := single
  have q : Port3 G S (B j).toFinset (port i) := e.symm ▸ pp j hj
  rcases le_total (B i).ncard (B j).ncard with a|a
  · exact b.paired3 h ih hi hj ne a d (pp i hi) q
  exact b.paired3 h ih hj hi ne.symm a d q (pp i hi)

theorem cubic (G : SimpleGraph V) (h : D G = 3) (bad : 0 < deficiency G)
    (ih : Smaller (E G)) : Sharp G := by
  obtain ⟨ι,S,u,B,b⟩ := barrier_exists bad
  by_cases links : ∃ x ∈ S, G.degree x = 2
  · exact cubic_links b h bad links ih
  apply b.cubic_full h bad
  intro x hx
  have := b.degree_two hx
  have := (G.degree_le_maxDegree x).trans h.le
  have ne : G.degree x ≠ 2 := fun e ↦ links ⟨x,hx,e⟩
  omega

/- Sections 6–12: higher maximum degree. -/
/- Section 6. Keep a flexible budget at every low threshold while adjoining
smaller pieces. The reserve also absorbs the remainder's two dummy units. -/
def Schedule (G : SimpleGraph V) (D M c : ℕ) :=
  ∃ f : ℕ → ℕ, (∑ i ∈ range D, f i) ≤ c ∧
    ∀ i < D, Budget G (i+1) (f i) ∧ (2*(i+1) ≤ D → M ≤ f i)

def Coupon (G : SimpleGraph V) (D M c : ℕ) :=
  ∃ f : ℕ → ℕ, (∑ i ∈ range D, f i) ≤ c ∧
    ∀ i < D, Budget G (i+1) (f i) ∨
      2*(i+1) ≤ D ∧ f i ≤ M ∧ ∀ a, 1 ≤ a → Cap G a (f i)

omit [Fintype V] in
lemma Schedule.cost (s : Schedule G d M k) : Cost G d ≤ k := by
  obtain ⟨f,c,h⟩ := s
  exact (sum_le_sum fun i hi ↦ (h i (mem_range.mp hi)).1.le).trans c

omit [Fintype V] in
lemma Schedule.add (s : Schedule G d M k) (u : Coupon H d M h)
    (sep : Separated G H) : Schedule (G ⊔ H) d M (k+h) := by
  obtain ⟨f,c,b⟩ := s
  obtain ⟨g,e,a⟩ := u
  refine ⟨fun i ↦ f i + g i,by rw [sum_add_distrib]; exact Nat.add_le_add c e,?_⟩
  intro i hi
  obtain ⟨p,r⟩ := b i hi
  refine ⟨?_,fun l ↦ (r l).trans (Nat.le_add_right _ _)⟩
  intro x y split
  rcases a i hi with j|⟨l,m,v⟩
  · exact (p x y split).join (j x y split) split.1 split.2.1 (.inr sep)
  exact (p x y split).append (v x split.1) (v y split.2.1) split.1 split.2.1
    (.inr sep) ((m.trans (r l)).trans (Nat.le_succ _))

lemma Schedule.rest (s : Schedule G d M k) (u : Claims H)
    (sep : Separated G H) (hd : 4 ≤ d) (big : 2 ≤ M) :
    Schedule (G ⊔ H) d M (k+E H) := by
  obtain ⟨f,c,b⟩ := s
  let g := fun i : ℕ ↦ if i = 0 then starP H else P H (i+1)
  refine ⟨fun i ↦ f i + g i,by rw [sum_add_distrib]; exact Nat.add_le_add c (u.spare d),?_⟩
  intro i hi
  obtain ⟨p,r⟩ := b i hi
  refine ⟨?_,fun l ↦ (r l).trans (Nat.le_add_right _ _)⟩
  rintro x y ⟨a,v,e⟩
  change Flex _ _ _ (f i + g i)
  unfold g
  split
  next eq =>
    subst i
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    exact (p 1 1 ⟨a,v,e⟩).dummies (spare_starP H) (big.trans (r (by omega)))
  exact (p x y ⟨a,v,e⟩).join (budget_P H _ x y ⟨a,v,e⟩) a v (.inr sep)

lemma schedule_pack (G : SimpleGraph V) (w : Finset ι) (A : ι → Finset V)
    (L : Finset V) (hd : 4 ≤ d) (big : 2 ≤ M)
    (ih : Smaller h) (sm : E G ≤ h) (pos : 0 < E (inside G L))
    (j : ι → ℕ) (l : ℕ)
    (reserve : ∃ c, Schedule (inside G L) d M c ∧ c+1 ≤ E (inside G L)+l)
    (dis : (↑w : Set ι).PairwiseDisjoint A)
    (res : ∀ i ∈ w, Disjoint (A i) L)
    (cl : ∀ i ∈ w, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ A i)
    (clL : ∀ x ∈ L, ∀ y, G.Adj x y → y ∈ L)
    (cost : ∀ i ∈ w, ∃ c, Coupon (inside G (A i)) d M c ∧
      c+d ≤ E (inside G (A i)) + j i + (if j i = 0 then 1 else 0)) :
    ∃ c, Schedule G d M c ∧ c+d*#w+1 ≤ E G+l+(∑ i ∈ w, j i)+#(w.filter fun i ↦ j i = 0) := by
  induction w using Finset.induction_on generalizing G with
  | empty =>
    obtain ⟨eq,sep⟩ := split_inside G L clL
    have e := E_join sep
    rw [eq] at e
    obtain ⟨c,s,k⟩ := reserve
    have a := s.rest (ih (dropSet G L) (by omega)) (fun _ _ _ x y ↦ sep y x) hd big
    rw [sup_comm,eq] at a
    exact ⟨_,a,by simp; omega⟩
  | @insert i w hi step =>
    have a := mem_insert_self i w
    have sub := subset_insert i w
    have eq := inside_drop G (res i a)
    have di (j) (hj : j ∈ w) : Disjoint (A i) (A j) :=
      dis a (sub hj) (fun e ↦ hi (e.symm ▸ hj))
    obtain ⟨c,s,k⟩ := step (dropSet G (A i)) ((E_mono (inside_le _ _)).trans sm)
      (eq.symm ▸ pos) (by rw [eq]; exact reserve)
      (fun _ hj _ hl ↦ dis (sub hj) (sub hl)) (fun j hj ↦ res j (sub hj))
      (fun j hj x hx y h ↦ cl j (sub hj) x hx y (drop_adj.mp h).1)
      (fun x hx y h ↦ clL x hx y (drop_adj.mp h).1)
      (fun j hj ↦ by rw [inside_drop G (di j hj)]; exact cost j (sub hj))
    obtain ⟨v,t,g⟩ := cost i a
    obtain ⟨e,sep⟩ := split_inside G (A i) (cl i a)
    have en := E_join sep
    have u := s.add t sep
    rw [e] at en u
    refine ⟨_,u,?_⟩
    rw [card_insert_of_notMem hi,Nat.mul_succ,sum_insert hi,filter_insert]
    split
    next h =>
      rw [card_insert_of_notMem (fun k ↦ hi (mem_filter.mp k).1)]
      rw [if_pos h] at g
      omega
    next h =>
      rw [if_neg h] at g
      omega

/- The only local obligations left after common deletion. -/
def PieceRates (d : ℕ) :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (A : Finset W) (j : ℕ),
    (∀ x y, H.Adj x y → x ∈ A) → D H ≤ d → Odd #A → d < #A →
    j < d → 2*E H+j = d*#A →
    (∃ c, Schedule H d (#A/2) c ∧ c+1 ≤ E H+j) ∧
    (∃ c, Coupon H d (#A/2) c ∧ c+d ≤ E H+j+(if j = 0 then 1 else 0))

omit [Fintype V] in
lemma Coupon.weaken (c : Coupon G d k h) (l : k ≤ M) : Coupon G d M h := by
  obtain ⟨f,e,a⟩ := c
  exact ⟨f,e,fun i hi ↦ (a i hi).imp_right fun g ↦ ⟨g.1,g.2.1.trans l,g.2.2⟩⟩

set_option maxHeartbeats 900000 in
lemma Barrier.assemble (b : Barrier G S u B) (h : 4 ≤ D G) (bad : 0 < deficiency G)
    (ih : Smaller (E G)) (rates : PieceRates (D G)) :
    Cost (dropSet G S.toFinset) (D G) + D G * (#(pieces G u B) - 1) + 1 ≤
      E (dropSet G S.toFinset) + (∑ i ∈ pieces G u B, exits G (B i).toFinset) +
        (deficiency G - 1) * (D G - 1) := by
  let W := pieces G u B
  let H := dropSet G S.toFinset
  let A := fun i ↦ (B i).toFinset
  let j := fun i ↦ exits G (A i)
  have sub : W ⊆ u := filter_subset _ _
  obtain ⟨o,ho,mx⟩ := exists_max_image W (fun i ↦ #(A i)) (b.nonempty bad (by omega))
  let w := W.erase o
  have er : w ⊆ W := erase_subset _ _
  have vol (i) (hi : i ∈ W) : 2*E (inside H (A i)) + j i = D G * #(A i) := by
    unfold H A j
    rw [b.clean (sub hi),b.volume (sub hi),Set.ncard_eq_toFinset_card']
  have sz (i) (hi : i ∈ W) : D G < #(A i) := by
    simpa [A,Set.ncard_eq_toFinset_card'] using b.order hi
  have deg (i) : D (inside H (A i)) ≤ D G := D_le _ _ fun x ↦
    (degree_mono ((inside_le H (A i)).trans (inside_le G _)) x).trans (G.degree_le_maxDegree x)
  have rate (i) (hi : i ∈ W) := rates (inside H (A i)) (A i) (j i)
    (fun _ _ g ↦ g.2.1) (deg i) (by simpa [A,Set.ncard_eq_toFinset_card'] using b.odd i (sub hi))
    (sz i hi) (mem_filter.mp hi).2 (vol i hi)
  have cl (i) (hi : i ∈ W) (x) (hx : x ∈ A i) (y) (e : H.Adj x y) : y ∈ A i := by
    obtain ⟨g,_,n⟩ := drop_adj.mp e
    exact Set.mem_toFinset.mpr (b.closed _ (sub hi) x (Set.mem_toFinset.mp hx) y g
      (fun a ↦ n (Set.mem_toFinset.mpr a)))
  have so := sz o ho
  have pos : 0 < E (inside H (A o)) := by
    have := vol o ho
    have : j o < D G := (mem_filter.mp ho).2
    have := Nat.mul_le_mul_left (D G) (show 1 ≤ #(A o) by omega)
    omega
  obtain ⟨c,s,k⟩ := schedule_pack H w A (A o) h (M := #(A o)/2) (by omega)
    ih (E_mono (inside_le _ _)) pos j (j o) (rate o ho).1
    (fun _ hi _ hk ↦ b.dis (sub (er hi)) (sub (er hk)))
    (fun i hi ↦ b.dis (sub (er hi)) (sub ho) (mem_erase.mp hi).1)
    (fun i hi ↦ cl i (er hi)) (cl o ho) (by
      intro i hi
      obtain ⟨c,t,r⟩ := (rate i (er hi)).2
      exact ⟨c,t.weaken (Nat.div_le_div_right (mx i (er hi))),r⟩)
  have z : #(w.filter fun i ↦ j i = 0) < deficiency G := b.zero_count ho
  have e : #w = #W-1 := card_erase_of_mem ho
  have a : j o + ∑ i ∈ w, j i = ∑ i ∈ W, j i := by rw [add_comm]; exact sum_erase_add W j ho
  have l := Nat.mul_le_mul_left (deficiency G - 1) (show 1 ≤ D G-1 by omega)
  have := s.cost
  change Cost H (D G) + D G * (#W-1) + 1 ≤ E H + (∑ i ∈ W, j i) + _
  rw [e,add_assoc (E H),a] at k
  omega

/- Section 7. Exact Bernoulli sampling. The binomial functional acts on the
number of successes. No independence axioms or floating point inputs are used. -/
def binMean (t : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n+1, f => (1-t)*binMean t n f + t*binMean t n (fun i ↦ f (i+1))

def draw (t : ℚ) (A : Finset V) (f : Finset V → ℚ) :=
  ∑ U ∈ A.powerset, t^#U * (1-t)^(#A-#U) * f U

omit [Fintype V] in
lemma draw_insert (t : ℚ) (A : Finset V) (f : Finset V → ℚ) {x : V} (hx : x ∉ A) :
    draw t (insert x A) f = (1-t)*draw t A f + t*draw t A (fun U ↦ f (insert x U)) := by
  unfold draw
  rw [sum_powerset_insert hx,card_insert_of_notMem hx,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro U hu
    have := card_le_card (mem_powerset.mp hu)
    rw [show #A+1-#U = #A-#U+1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro U hu
  rw [card_insert_of_notMem (fun h ↦ hx (mem_powerset.mp hu h)),Nat.add_sub_add_right,pow_succ]
  ring

omit [Fintype V] in
lemma draw_const (t : ℚ) (A : Finset V) (r : ℚ) : draw t A (fun _ ↦ r) = r := by
  induction A using Finset.induction_on with
  | empty => simp [draw]
  | @insert x A hx ih => rw [draw_insert _ _ _ hx,ih]; ring

omit [Fintype V] in
lemma draw_card (t : ℚ) (A : Finset V) (f : ℕ → ℚ) :
    draw t A (fun U ↦ f #U) = binMean t #A f := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [draw,binMean]
  | @insert x A hx ih =>
    rw [draw_insert _ _ _ hx,card_insert_of_notMem hx,binMean,ih,← ih (fun i ↦ f (i+1))]
    congr 2
    unfold draw
    apply sum_congr rfl
    intro U hu
    simp only [card_insert_of_notMem (fun h ↦ hx (mem_powerset.mp hu h))]

omit [Fintype V] in
lemma draw_local (t : ℚ) (A B : Finset V) (h : B ⊆ A) (f : Finset V → ℚ)
    (loc : ∀ x ∉ B, ∀ U, f (insert x U) = f U) : draw t A f = draw t B f := by
  suffices ∀ R : Finset V, Disjoint R B → draw t (R ∪ B) f = draw t B f by
    simpa [sdiff_union_of_subset h] using this (A \ B) sdiff_disjoint
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R hx ih =>
    rw [disjoint_insert_left]
    rintro ⟨n,d⟩
    rw [insert_union,draw_insert _ _ _ (by simp [hx,n]),show (fun U ↦ f (insert x U)) = f
      from funext (loc x n),ih d]
    ring

def cdf (t : ℚ) (n d : ℕ) := binMean t n (fun i ↦ if i < d then 1 else 0)

omit [Fintype V] in
lemma draw_hit (t : ℚ) (A B : Finset V) {x : V} (hx : x ∈ A) (n : x ∉ B)
    (h : B ⊆ A) (d : ℕ) :
    draw t A (fun U ↦ if x ∈ U ∧ #(B ∩ U) < d then 1 else 0) = t*cdf t #B d := by
  let f := fun U : Finset V ↦ if x ∈ U ∧ #(B ∩ U) < d then (1:ℚ) else 0
  have loc (y) (hy : y ∉ insert x B) (U) : f (insert y U) = f U := by
    simp only [mem_insert,not_or] at hy
    have eq : B ∩ insert y U = B ∩ U := by
      ext z
      simp only [mem_inter,mem_insert]
      exact ⟨fun a ↦ ⟨a.1,a.2.resolve_left fun e ↦ hy.2 (e ▸ a.1)⟩,fun a ↦ ⟨a.1,.inr a.2⟩⟩
    simp [f,eq,Ne.symm hy.1]
  change draw t A f = _
  rw [draw_local _ _ _ (insert_subset hx h) f loc,draw_insert _ _ _ n]
  have zero : draw t B f = 0 := by
    apply sum_eq_zero
    intro U hu
    have m : x ∉ U := fun e ↦ n (mem_powerset.mp hu e)
    simp [f,m]
  rw [zero,mul_zero,zero_add,cdf,← draw_card t B]
  congr 1
  unfold draw
  apply sum_congr rfl
  intro U hu
  have eq : B ∩ insert x U = U := by
    ext z
    simp only [mem_inter,mem_insert]
    exact ⟨fun a ↦ a.2.resolve_left fun e ↦ n (e ▸ a.1),
      fun a ↦ ⟨mem_powerset.mp hu a,.inr a⟩⟩
  simp [f,eq]

omit [Fintype V] in
lemma draw_large (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) (A : Finset V) (f : Finset V → ℚ) :
    ∃ U ⊆ A, draw t A f ≤ f U := by
  obtain ⟨U,h,mx⟩ := exists_max_image A.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨U,mem_powerset.mp h,?_⟩
  conv_rhs => rw [← draw_const t A (f U)]
  apply sum_le_sum
  intro W hw
  exact mul_le_mul_of_nonneg_left (mx W hw)
    (mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr ht') _))

lemma sampling (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (d : ℕ) (pos : 0 < d)
    (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ T : Finset V, (#T : ℚ) ≤ #A*(1-t*cdf t k d) ∧ D (dropSet G T) < d := by
  have ex (x : V) (hx : x ∈ A) : ∃ B : Finset V, #B = k ∧ x ∉ B ∧ B ⊆ A ∧ G.neighborFinset x ⊆ B := by
    have sub : G.neighborFinset x ⊆ A.erase x := by
      intro y hy
      have h := (mem_neighborFinset _ _ _).mp hy
      exact mem_erase.mpr ⟨h.ne.symm,hs _ _ h.symm⟩
    have n := (G.degree_le_maxDegree x).trans hd
    rw [← card_neighborFinset_eq_degree] at n
    obtain ⟨B,l,r,e⟩ := exists_subsuperset_card_eq sub n (by rw [card_erase_of_mem hx]; omega)
    exact ⟨B,⟨e,fun h ↦ (mem_erase.mp (r h)).1 rfl,r.trans (erase_subset _ _),l⟩⟩
  choose! B hb using ex
  let R := fun U : Finset V ↦ A.filter fun x ↦ x ∈ U ∧ #(B x ∩ U) < d
  have avg : draw t A (fun U ↦ (#(R U) : ℚ)) = #A*(t*cdf t k d) := by
    have eq (U) : (#(R U) : ℚ) = ∑ x ∈ A, if x ∈ U ∧ #(B x ∩ U) < d then (1:ℚ) else 0 := by
      simp [R]
    simp_rw [draw,eq,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ A, t*cdf t k d := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨e,n,l,_⟩ := hb x hx
        exact (draw_hit t A (B x) hx n l d).trans (by rw [e])
      _ = _ := by simp
  obtain ⟨U,_,le⟩ := draw_large t ht ht' A (fun U ↦ (#(R U) : ℚ))
  rw [avg] at le
  let T := A \ R U
  refine ⟨T,?_,?_⟩
  · have e : #T + #(R U) = #A := card_sdiff_add_card_eq_card (filter_subset _ _)
    have g : (#T : ℚ) + #(R U) = #A := by exact_mod_cast e
    linarith
  have keep (x y) (h : (dropSet G T).Adj x y) : x ∈ R U := by
    obtain ⟨g,n,_⟩ := drop_adj.mp h
    exact by_contra fun e ↦ n (mem_sdiff.mpr ⟨hs _ _ g,e⟩)
  suffices D (dropSet G T) ≤ d-1 by omega
  apply D_le
  intro x
  by_cases hx : x ∈ R U
  · obtain ⟨a,_,c⟩ := mem_filter.mp hx
    rw [← card_neighborFinset_eq_degree]
    apply le_trans _ (Nat.le_sub_one_of_lt c)
    apply card_le_card
    intro y hy
    have e := (mem_neighborFinset _ _ _).mp hy
    exact mem_inter.mpr ⟨(hb x a).2.2.2 ((mem_neighborFinset _ _ _).mpr (drop_adj.mp e).1),
      (mem_filter.mp (keep y x e.symm)).2.1⟩
  by_contra! h
  obtain ⟨y,e⟩ := degree_adj (lt_of_le_of_lt (Nat.zero_le _) h)
  exact hx (keep x y e)

lemma bin_mono {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 1) {f g : ℕ → ℚ}
    (le : ∀ i, f i ≤ g i) (n : ℕ) : binMean t n f ≤ binMean t n g := by
  induction n generalizing f g with
  | zero => exact le 0
  | succ n ih =>
    rw [binMean,binMean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih le) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (ih (fun i ↦ le (i+1))) lo)

lemma bin_sum (t : ℚ) (n : ℕ) (w : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    binMean t n (fun j ↦ ∑ i ∈ w, f i j) = ∑ i ∈ w, binMean t n (f i) := by
  induction n generalizing f with
  | zero => simp [binMean]
  | succ n ih =>
    rw [binMean,ih,ih (fun i j ↦ f i (j+1)),mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ rfl

lemma bin_sub (t : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    binMean t n (fun i ↦ 1 - f i) = 1 - binMean t n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [binMean,binMean,ih,ih (fun i ↦ f (i+1))]
    ring

lemma bin_square (n : ℕ) (c : ℚ) :
    binMean (2/3) n (fun i ↦ ((i:ℚ)-c)^2) = 2*n/9 + (2*n/3-c)^2 := by
  induction n generalizing c with
  | zero => simp [binMean]
  | succ n ih =>
    have eq : (fun i : ℕ ↦ ((↑(i+1):ℚ)-c)^2) = fun i : ℕ ↦ ((i:ℚ)-(c-1))^2 := by
      funext i
      push_cast
      ring
    rw [binMean,ih,eq,ih]
    push_cast
    ring

lemma bin_scale (t : ℚ) (n : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    binMean t n (fun i ↦ f i / c) = binMean t n f / c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [binMean,binMean,ih,ih (fun i ↦ f (i+1))]
    ring

lemma tail_sum (n k r : ℕ) (hn : 120 ≤ n) (hk : 2*n+3 ≤ 3*k) :
    (∑ i ∈ range r, (1 - cdf (2/3) n (k+i))) ≤ (n:ℚ)/40 := by
  let f := fun i j : ℕ ↦ 1 - (if j < k+i then (1:ℚ) else 0)
  have hn' : (120:ℚ) ≤ n := by exact_mod_cast hn
  have hk' : (2:ℚ)*n+3 ≤ 3*k := by exact_mod_cast hk
  let c : ℚ := 2*n/3-n/20
  calc
    _ = binMean (2/3) n (fun j ↦ ∑ i ∈ range r, f i j) := by
      rw [bin_sum]
      apply sum_congr rfl
      intro i _
      exact (bin_sub (2/3) n (fun j ↦ if j < k+i then 1 else 0)).symm
    _ ≤ binMean (2/3) n (fun j ↦ ((j:ℚ)-c)^2 / (n/5)) := by
      apply bin_mono (by norm_num) (by norm_num)
      intro j
      have eq : (∑ i ∈ range r, f i j) =
          ((#((range r).filter fun i ↦ k+i ≤ j) : ℕ) : ℚ) := by
        have e (i) : f i j = if k+i ≤ j then 1 else 0 := by
          unfold f
          by_cases h : j < k+i
          · rw [if_pos h,if_neg (not_le.mpr h)]; norm_num
          rw [if_neg h,if_pos (le_of_not_gt h)]; norm_num
        simp [e]
      rw [eq,le_div_iff₀ (by linarith : (0:ℚ) < n/5)]
      by_cases a : j < k
      · have e : ((range r).filter fun i ↦ k+i ≤ j) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := (mem_filter.mp hi).2; omega
        rw [e,card_empty,Nat.cast_zero,zero_mul]
        exact sq_nonneg _
      have b : #((range r).filter fun i ↦ k+i ≤ j) ≤ j+1-k := by
        rw [← card_range (j+1-k)]
        exact card_le_card fun i hi ↦ mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
      have e : (#((range r).filter fun i ↦ k+i ≤ j) : ℚ) + k ≤ j+1 := by
        exact_mod_cast (show #((range r).filter fun i ↦ k+i ≤ j) + k ≤ j+1 by omega)
      have m := mul_le_mul_of_nonneg_right
        (show (#((range r).filter fun i ↦ k+i ≤ j) : ℚ) ≤ j-2*(n:ℚ)/3 by linarith)
        (show 0 ≤ (n:ℚ)/5 by positivity)
      unfold c
      nlinarith [sq_nonneg ((j:ℚ)-2*n/3-n/20)]
    _ ≤ _ := by
      rw [bin_scale,bin_square,div_le_iff₀ (by linarith : (0:ℚ) < n/5)]
      unfold c
      nlinarith

def excess (i : ℕ) : ℚ := 1 / (4*(i+1:ℚ)+2)

lemma excess_le (k n : ℕ) (lo : 16 ≤ k) (hi : k ≤ n) :
    (∑ i ∈ range k, excess i) ≤ 1 + (n:ℚ)/64 := by
  rw [show k = 16+(k-16) by omega,sum_range_add]
  have e : (∑ i ∈ range 16, excess i) ≤ 1 := by norm_num [sum_range_succ,excess]
  apply add_le_add e
  calc
    _ ≤ ∑ _i ∈ range (k-16), (1:ℚ)/64 := by
      apply sum_le_sum
      intro i _
      unfold excess
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℚ) i])
    _ ≤ _ := by
      have h : ((k-16:ℕ):ℚ) ≤ n := by exact_mod_cast (show k-16 ≤ n by omega)
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith

lemma vertex_slope (i n : ℕ) :
    ((((i+1+1)*n-(i+1))/(2*(i+1)+1) : ℕ) : ℚ) ≤ (n:ℚ)*(1/2+excess i) := by
  let a := ((i+1+1)*n-(i+1))/(2*(i+1)+1)
  have e : a*(2*(i+1)+1) ≤ (i+1+1)*n :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have h : (a:ℚ)*(2*(i+1)+1) ≤ (i+1+1:ℚ)*n := by exact_mod_cast e
  change (a:ℚ) ≤ _
  unfold excess
  field_simp
  linarith

lemma low_cost (n k d : ℕ) (lo : 16 ≤ k) (hi : k ≤ d) :
    (∑ i ∈ range k, ((max (n/2) (((i+1+1)*n-(i+1))/(2*(i+1)+1)) : ℕ) : ℚ)) ≤
      (n:ℚ)*(k/2 + 1 + (d:ℚ)/64) := by
  calc
    _ ≤ ∑ i ∈ range k, (n:ℚ)*(1/2+excess i) := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_max]
      apply max_le _ (vertex_slope i n)
      have h : ((n/2:ℕ):ℚ)*2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
      have : 0 ≤ (n:ℚ)*excess i := by unfold excess; positivity
      linarith
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [excess_le k d lo hi]) (by positivity)

lemma high_cost (n k d : ℕ) (lo : 120 ≤ d) (hk : 2*d+3 ≤ 3*k) :
    (∑ i ∈ range (d-k), (n:ℚ)*(1-2/3*cdf (2/3) d (k+i))) ≤
      (n:ℚ)*(((d-k:ℕ):ℚ)/3 + (d:ℚ)/60) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := tail_sum d k (d-k) lo hk
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at t
  linarith

lemma asymptotic (d : ℕ) (large : 120 ≤ d) : PieceRates d := by
  intro W inst H A j hs hd odd sz hj vol
  let k := (2*d+5)/3
  have lo : 16 ≤ k := by unfold k; omega
  have hi : k ≤ d := by unfold k; omega
  have hk : 2*d+3 ≤ 3*k := by unfold k; omega
  let g := fun i : ℕ ↦ max (#A/2) (((i+1+1)*#A-(i+1))/(2*(i+1)+1))
  let f := fun i ↦ if i < k then g i else P H (i+1)
  have flex (i) : Budget H (i+1) (f i) := by
    have e : P H (i+1) ≤ f i := by
      unfold f
      split
      · exact (vertex_bound H A hs _).trans (le_max_right _ _)
      exact le_rfl
    exact fun a b s p q h ↦ budget_P H _ a b s p q (e.trans h)
  have top (i) : (f (k+i) : ℚ) ≤ #A*(1-2/3*cdf (2/3) d (k+i)) := by
    obtain ⟨T,l,v⟩ := sampling H A hs hd sz (k+i) (by omega) (2/3) (by norm_num) (by norm_num)
    have law := split_of_factor (regularFactor (W ⊕ W))
    have p := drop_P H T (k+i+1)
    rw [P_above (G := dropSet H T) law (by omega),zero_add] at p
    rw [show f (k+i) = P H (k+i+1) by simp [f]]
    exact (Nat.cast_le.mpr p).trans l
  let c := ∑ i ∈ range d, f i
  have ck : (c:ℚ) ≤ #A*((d:ℚ)/2-1) := by
    have first : (∑ i ∈ range k, (f i:ℚ)) ≤ #A*((k:ℚ)/2+1+(d:ℚ)/64) := by
      rw [sum_congr rfl (g := fun i ↦ (g i : ℚ)) (fun i hi ↦ by
        simp only [f,if_pos (mem_range.mp hi)])]
      exact low_cost _ _ _ lo hi
    have last := (sum_le_sum (s := range (d-k)) (fun i _ ↦ top i)).trans (high_cost #A k d large hk)
    unfold c
    rw [Nat.cast_sum]
    conv_lhs => arg 1; rw [show d = k+(d-k) by omega]
    rw [sum_range_add]
    apply (add_le_add first last).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have upper : (3:ℚ)*k ≤ 2*d+5 := by
      exact_mod_cast (show 3*k ≤ 2*d+5 by unfold k; omega)
    have lb : (120:ℚ) ≤ d := by exact_mod_cast large
    rw [Nat.cast_sub hi]
    linarith
  have cc : 2*c+2*#A ≤ d*#A := by
    have a : (2:ℚ)*c+2*#A ≤ (d:ℚ)*#A := by linarith
    exact_mod_cast a
  refine ⟨⟨c,⟨f,le_rfl,?_⟩,by omega⟩,c,⟨f,le_rfl,fun i _ ↦ .inl (flex i)⟩,by omega⟩
  intro i _
  refine ⟨flex i,fun h ↦ ?_⟩
  rw [show f i = g i by exact if_pos (by omega : i < k)]
  exact le_max_left _ _

/- For finite certificates, Q d is an integer deletion budget. A witness can
use a different rational sampling parameter at every threshold. -/
def Deletes (H : SimpleGraph V) (d q : ℕ) :=
  ∃ T : Finset V, #T ≤ q ∧ D (dropSet H T) < d

lemma deletes_sample (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (pos : 0 < d) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (bound : (#A:ℚ)*(1-t*cdf t k d) < q+1) : Deletes G d q := by
  obtain ⟨T,l,v⟩ := sampling G A hs hd sz d pos t ht ht'
  have e : #T < q+1 := by exact_mod_cast l.trans_lt bound
  exact ⟨T,by omega,v⟩

lemma deletes_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G < 2*d) : Deletes G d (#A/2) := by
  obtain ⟨T,_,l,v⟩ := degree_after_cut G A hs
  exact ⟨T,l,by omega⟩

def rowCost (n d : ℕ) (Q : ℕ → ℕ) :=
  max (min (Q d) (((d+1)*n-d)/(2*d+1)))
    (if 3 ≤ d then min (Q (d-1)) (((d+1)*n-(2*d-2))/(3*d-1)) else 0)

lemma row_budget (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (Q : ℕ → ℕ) (cut : Deletes G d (Q d))
    (prev : 3 ≤ d → Deletes G (d-1) (Q (d-1))) :
    Budget G d (rowCost #A d Q) := by
  rintro a b ⟨ha,hb,e⟩
  intro p q hp
  unfold rowCost at hp
  by_cases mid : 2 ≤ a ∧ 2 ≤ b
  · have l : 3 ≤ d := by omega
    have prod : 2*d-2 ≤ a*b := by
      obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le mid.1
      obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le mid.2
      have : 2*d-2+2 = 2*d := by omega
      nlinarith [Nat.zero_le (a'*b')]
    have v := vertex_row G A hs ha hb prod
    rw [show 2*d-2+a+b = 3*d-1 by omega,e] at v
    rw [if_pos l] at hp
    rcases min_le_iff.mp ((le_max_right _ _).trans hp) with c|c
    · obtain ⟨T,u,g⟩ := prev l
      have law := split_of_factor (regularFactor (V ⊕ V))
      have z := budget_P (dropSet G T) d a b ⟨ha,hb,e⟩
      rw [P_above law (by omega)] at z
      exact flex_drop G T z p q (u.trans c)
    exact v p q c
  rcases min_le_iff.mp ((le_max_left _ _).trans hp) with c|c
  · obtain ⟨T,u,g⟩ := cut
    have f : Flex (dropSet G T) a b 0 := by
      intro i j _
      by_cases t : D (dropSet G T) < a
      · exact (red (cap_zero t) hb).mono (Nat.zero_le _) (Nat.zero_le _)
      exact (blue (cap_zero (G := dropSet G T) (a := b) (by omega)) ha).mono
        (Nat.zero_le _) (Nat.zero_le _)
    exact flex_drop G T f p q (u.trans c)
  exact budget_P G d a b ⟨ha,hb,e⟩ p q ((vertex_bound G A hs d).trans c)

lemma rates_from_rows (k : ℕ) (hk : 4 ≤ k)
    (cert : ∀ n : ℕ, Odd n → k < n → ∃ Q : ℕ → ℕ,
      (∀ d, 0 < d → d ≤ k → (k < 2*d ∧ Q d = n/2) ∨
        ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ (n:ℚ)*(1-t*cdf t k d) < Q d+1) ∧
      (∀ d, 0 < d → 2*d ≤ k → n/2 ≤ rowCost n d Q) ∧
      2*(∑ i ∈ range k, rowCost n (i+1) Q)+2*k ≤ k*n) : PieceRates k := by
  intro W inst H A j hs hd odd sz hj vol
  obtain ⟨Q,w,l,c⟩ := cert #A odd sz
  have cut (d) (p : 0 < d) (u : d ≤ k) : Deletes H d (Q d) := by
    rcases w d p u with ⟨h,e⟩|⟨t,a,b,f⟩
    · rw [e]; exact deletes_cut H A hs (by omega)
    exact deletes_sample H A hs hd sz p t a b f
  let f := fun i ↦ rowCost #A (i+1) Q
  have v (i) (hi : i < k) : Budget H (i+1) (f i) :=
    row_budget H A hs Q (cut _ (by omega) (by omega)) (fun _ ↦ cut _ (by omega) (by omega))
  let y := ∑ i ∈ range k, f i
  change 2*y+2*k ≤ k*#A at c
  exact ⟨⟨y,⟨f,le_rfl,fun i hi ↦ ⟨v i hi,l _ (by omega)⟩⟩,by omega⟩,
    y,⟨f,le_rfl,fun i hi ↦ .inl (v i hi)⟩,by omega⟩

/- Integer evaluation of the binomial mean and fixed-point certificates.
The two decimal digits at position k-d encode the sampling percentage.
Zero selects the half cut above the midpoint. -/
namespace Rates

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally f i + f i

lemma tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ i ih => rw [tally,ih,sum_range_succ]

/-- The certificates use only the last few cutoffs. Compute the short
upper tail and subtract it from the full binomial expansion. -/
def mass (t k d : ℕ) := 100^k - tally (fun j ↦
  t^(k-j) * (100-t)^j * (k.descFactorial j / j.factorial)) (k+1-d)

lemma mass_sum (t k d : ℕ) (ht : t ≤ 100) (hd : d ≤ k) :
    mass t k d = ∑ i ∈ range d, t^i * (100-t)^(k-i) * k.choose i := by
  let g := fun i ↦ t^i * (100-t)^(k-i) * k.choose i
  have h : 100^k = ∑ i ∈ range (k+1), g i := by
    simpa only [Nat.add_sub_of_le ht, g, Nat.cast_id] using add_pow t (100-t) k
  have split := sum_range_add g d (k+1-d)
  rw [Nat.add_sub_of_le (show d ≤ k+1 by omega)] at split
  rw [mass,tally_eq,h,split,← sum_range_reflect (fun j ↦ g (d+j)) (k+1-d)]
  suffices e : (∑ j ∈ range (k+1-d), g (d+(k+1-d-1-j))) =
      ∑ j ∈ range (k+1-d), t^(k-j) * (100-t)^j * (k.descFactorial j / j.factorial) by
    rw [e,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  unfold g
  rw [show d+(k+1-d-1-j) = k-j by omega, show k-(k-j) = j by omega,
    Nat.choose_symm (show j ≤ k by omega), Nat.choose_eq_descFactorial_div_factorial]

lemma mass_eq (t k d : ℕ) (ht : t ≤ 100) (hd : d ≤ k) :
    cdf ((t:ℚ)/100) k d = (mass t k d : ℚ) / 100^k := by
  let f := fun i : ℕ ↦ if i < d then (1 : ℚ) else 0
  let x := (t:ℚ)/100
  have eq := draw_card x (range k) f
  rw [card_range] at eq
  change binMean x k f = _
  rw [← eq, draw, sum_powerset_apply_card
    (fun i ↦ x^i * (1-x)^(#(range k)-i) * f i), card_range]
  rw [← sum_subset (s₁ := range d) (range_mono (show d ≤ k+1 by omega)) (by
    intro i _ h
    simp [f,show ¬i < d by simpa using h])]
  rw [mass_sum t k d ht hd,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have l : i ≤ k := by omega
  rw [nsmul_eq_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ht,f,if_pos h,mul_one,x]
  rw [show 1-(t:ℚ)/100 = (100-t)/100 by ring,div_pow,div_pow,
    ← mul_div_mul_comm,← pow_add,Nat.add_sub_of_le l]
  ring

def pct (w d : ℕ) := w / 100^d % 100

def rate (k w d : ℕ) :=
  if 2*d ≤ k then 100000 else
  if pct w (k-d) = 0 then 50000 else
  100000 - 100000 * pct w (k-d) * mass (pct w (k-d)) k d / 100^(k+1)

def high (k w d : ℕ) :=
  max (rate k w d) (min (rate k w (d-1)) (((d+1)*100000+(3*d-2))/(3*d-1)))

def low (k d : ℕ) :=
  if k = 15 ∧ d ≤ 3 then
    if d = 1 then 65218 else if d = 2 then 58958 else 56348
  else ((d+1)*100000+2*d)/(2*d+1)

def res (k w i : ℕ) :=
  if 2*(i+1) ≤ k then low k (i+1) else high k w (i+1)

def oth (k w i : ℕ) :=
  if 2*(i+1) ≤ k then 50000 else high k w (i+1)

def test (k w n : ℕ) :=
  decide (2*tally (fun i ↦ oth k w i * n / 100000) k + 2*k ≤ k*n)

def tests (k w : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (if k < n ∧ n % 2 = 1 then test k w n else true) && tests k w n

def error15 (d : ℕ) := if d = 1 then 31000 else if d = 2 then 18000 else 13000
def credit (k i : ℕ) := if 4 ≤ i+1 ∧ 2*(i+1) ≤ k then 44000 else 0
def debit (i : ℕ) := if i+1 ≤ 3 then error15 (i+1) else 0

def ok (k w : ℕ) :=
  let N := if k < 23 then 32 else k+1
  decide (tally debit k + 100000 ≤ tally (credit k) k) &&
  decide (2*tally (res k w) k ≤ 100000*k) &&
  decide (2*tally (oth k w) k * N + 200000*k ≤ 100000*k*N) && tests k w N

/- Paying the neighbors of a vertex removes the vertex itself from the
support as well. Iteration saves one vertex per k units of the second budget. -/
lemma restoreSet (G : SimpleGraph V) (T : Finset V)
    (g : Ach (dropSet G T) a b p q) : Ach G a b p (q+#T) := by
  induction T using Finset.induction_on generalizing G with
  | empty => simpa [drop_empty] using g
  | @insert x T hx ih =>
    have eq : dropSet G (insert x T) = dropSet (G.deleteIncidenceSet x) T := by
      ext; simp only [drop_adj,deleteIncidenceSet_adj,mem_insert]; tauto
    rw [eq] at g
    rw [card_insert_of_notMem hx,← add_assoc]
    exact (ih _ g).restore x

lemma bonus (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℕ) (pay : k*z ≤ q)
    (lt : #A < (a+1)*(p+1)+q+z) : Ach G a b p q := by
  induction z generalizing G A q with
  | zero => exact vertex_test G A hs ha hb lt
  | succ z ih =>
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      let T := G.neighborFinset x
      have tc : #T ≤ k := by
        unfold T
        rw [card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree x).trans hd
      have sub : insert x T ⊆ A := insert_subset hx fun y hy ↦
        hs _ _ ((mem_neighborFinset _ _ _).mp hy).symm
      have nx : x ∉ T := fun e ↦ ((mem_neighborFinset _ _ _).mp e).ne rfl
      have supp : ∀ u v, (dropSet G T).Adj u v → u ∈ A \ insert x T := by
        intro u v uv
        obtain ⟨uv,hu,hv⟩ := drop_adj.mp uv
        exact mem_sdiff.mpr ⟨hs _ _ uv,fun h ↦ (mem_insert.mp h).elim
          (fun e ↦ hv ((mem_neighborFinset _ _ _).mpr (e ▸ uv))) hu⟩
      have deg : D (dropSet G T) ≤ k := D_le _ _ fun y ↦
        (degree_mono (inside_le G _) y).trans ((G.degree_le_maxDegree y).trans hd)
      rw [Nat.mul_succ] at pay
      have g := ih _ _ supp deg (q := q-#T) (by omega) (by
        rw [card_sdiff_of_subset sub,card_insert_of_notMem nx]
        have := card_le_card sub
        rw [card_insert_of_notMem nx] at this
        omega)
      exact (restoreSet G T g).mono le_rfl (by omega)
    exact vertex_test G A hs ha hb (by
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      have := Nat.mul_pos (show 0 < a+1 by omega) (show 0 < p+1 by omega)
      omega)

lemma bonus_rank (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (fail : ¬Ach G a b p q) :
    (a+1)*(p+1)+q+q/k ≤ #A :=
  le_of_not_gt fun h ↦ fail (bonus G A hs hd ha hb _ (by rw [mul_comm]; exact Nat.div_mul_le_self _ _) h)

set_option maxHeartbeats 900000 in
lemma sharp15 (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ 15) (h : 1 ≤ d) (l : d ≤ 3) :
    100000 * P G d ≤ low 15 d * #A + error15 d := by
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 100000)]
  apply Budget.le
  rintro a b ⟨ha,hb,e⟩ p q hp
  by_contra fail
  have u := bonus_rank G A hs hd ha hb fail
  have v := bonus_rank G A hs hd hb ha (fun g ↦ fail g.swap) (p := q) (q := p)
  have ma : a ≤ 3 := by omega
  have mb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  all_goals
    rw [show d = _ - 1 from (Nat.eq_sub_of_add_eq e.symm)] at hp
    norm_num [low,error15] at hp
    omega

lemma ceil_mul (a b : ℕ) (p : 0 < b) : a ≤ ((a+b-1)/b)*b := by
  have := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self ((a+b-1)/b))
  rw [Nat.succ_mul] at this
  omega

lemma div_upper (a b c n r : ℕ) (p : 0 < b) (l : c ≤ a*n)
    (z : r*b ≤ 100000*c) :
    100000*((a*n-c)/b)+r ≤ ((a*100000+b-1)/b)*n := by
  apply le_of_mul_le_mul_right _ p
  have h := Nat.div_mul_le_self (a*n-c) b
  have e := Nat.sub_add_cancel l
  have u := Nat.mul_le_mul_right n (ceil_mul (a*100000) b p)
  nlinarith only [u,z,Nat.mul_le_mul_left 100000 (show (a*n-c)/b*b+c ≤ a*n by omega)]

lemma low_bound (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (i : ℕ) (h : 2*(i+1) ≤ k) :
    100000 * max (P G (i+1)) (#A/2) + credit k i ≤ low k (i+1)*#A + debit i := by
  by_cases sp : k = 15 ∧ i+1 ≤ 3
  · obtain ⟨rfl,u⟩ := sp
    rw [credit,if_neg (by omega),debit,if_pos u,add_zero,mul_max_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le (sharp15 G A hs hd (by omega) u)
    have m : 50000 ≤ low 15 (i+1) := by
      have : i ≤ 2 := by omega
      interval_cases i <;> decide
    have := Nat.mul_le_mul_right #A m
    omega
  have ge : #A/2 ≤ ((i+1+1)*#A-(i+1))/(2*(i+1)+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have x := Nat.div_mul_le_self #A 2
    have y := Nat.mul_le_mul_right (i+1) x
    have z : #A/2 + (i+1) ≤ #A := by omega
    have : #A/2 * (2*(i+1)+1) + (i+1) ≤ (i+1+1)*#A := by nlinarith only [y,z]
    omega
  have t := max_le (vertex_bound G A hs (i+1)) ge
  have v := div_upper (i+1+1) (2*(i+1)+1) (i+1) #A (credit k i) (by omega)
    (by have := Nat.mul_le_mul_left (i+1+1) (show 1 ≤ #A by omega); omega) (by unfold credit; split <;> omega)
  rw [show (i+1+1)*100000+(2*(i+1)+1)-1 = (i+1+1)*100000+2*(i+1) by omega] at v
  rw [low,if_neg sp]
  omega

lemma rate_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (w : ℕ) (pos : 0 < d) (l : d ≤ k) :
    Deletes G d (rate k w d * #A / 100000) := by
  rw [rate]
  split
  · rw [show 100000 * #A / 100000 = #A by omega]
    apply deletes_sample G A hs hd sz pos 0 (by norm_num) (by norm_num)
    simp
  next h =>
    split
    · rw [show 50000 * #A / 100000 = #A / 2 by omega]
      exact deletes_cut G A hs (by omega)
    let t := pct w (k-d)
    have ht : t ≤ 100 := (Nat.mod_lt (w / 100^(k-d)) (by decide : 0 < 100)).le
    let u := 100000*t*mass t k d / 100^(k+1)
    have h₁ : (u:ℚ) * 100^(k+1) ≤ 100000*(t:ℚ)*mass t k d := by
      exact_mod_cast Nat.div_mul_le_self (100000*t*mass t k d) (100^(k+1))
    have h₂ : (u:ℚ) ≤ 100000*((t:ℚ)/100*cdf ((t:ℚ)/100) k d) := by
      rw [mass_eq t k d ht l,div_mul_div_comm,← mul_div_assoc,le_div_iff₀ (by positivity)]
      rw [pow_succ] at h₁
      linarith
    let r := 100000-u
    have h₃ : (100000:ℚ) ≤ (r:ℚ)+u := by exact_mod_cast (show 100000 ≤ r+u by unfold r; omega)
    have h₄ : (r:ℚ)*#A < (↑(r*#A/100000 : ℕ)+1:ℚ)*100000 := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 100000)).mp
        (Nat.lt_succ_self (r*#A/100000))
    apply deletes_sample G A hs hd sz pos ((t:ℚ)/100) (by positivity)
      (by rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast ht)
    change (#A:ℚ)*(1-(t:ℚ)/100*cdf ((t:ℚ)/100) k d) < (↑(r*#A/100000 : ℕ)+1:ℚ)
    nlinarith only [h₄,mul_le_mul_of_nonneg_right (show
      (100000:ℚ)*(1-t/100*cdf ((t:ℚ)/100) k d) ≤ r by linarith) (Nat.cast_nonneg (α := ℚ) #A)]

lemma high_bound (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (lo : 4 ≤ k) (w : ℕ) (h : k < 2*d) (l : d ≤ k) :
    100000 * P G d ≤ high k w d * #A := by
  let Q := fun i ↦ rate k w i * #A / 100000
  have b := (row_budget G A hs Q (rate_cut G A hs hd sz w (by omega) l)
    (fun _ ↦ rate_cut G A hs hd sz w (by omega) (by omega))).le
  rw [rowCost,if_pos (by omega : 3 ≤ d)] at b
  have f (i) : 100000 * Q i ≤ rate k w i * #A := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have z : 2*d-2 ≤ (d+1)*#A := by
    have := Nat.mul_le_mul_left (d+1) (show 2 ≤ #A by omega)
    omega
  have v := div_upper (d+1) (3*d-1) (2*d-2) #A 0 (by omega) z (by simp)
  rw [show (d+1)*100000+(3*d-1)-1 = (d+1)*100000+(3*d-2) by omega] at v
  rw [high,max_mul_of_nonneg _ _ (Nat.zero_le _),min_mul_of_nonneg _ _ (Nat.zero_le _)]
  have x := f d
  have y := f (d-1)
  omega

lemma tests_le (k w N n : ℕ) (hs : tests k w N = true)
    (l : k < n) (h : n < N) (o : Odd n) :
    2*tally (fun i ↦ oth k w i * n / 100000) k + 2*k ≤ k*n := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [tests,Bool.and_eq_true] at hs
    by_cases e : n = N
    · subst N
      obtain ⟨m,hm⟩ := o
      simpa [l,show n % 2 = 1 by omega,test] using hs.1
    exact ih hs.2 (by omega)

lemma other_le (k w n : ℕ) (cert : ok k w = true) (l : k < n) (o : Odd n) :
    2*(∑ i ∈ range k, oth k w i * n / 100000) + 2*k ≤ k*n := by
  let N := if k < 23 then 32 else k+1
  have p : 0 < N := by unfold N; split <;> omega
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at cert
  by_cases h : n < N
  · rw [← tally_eq]
    exact tests_le k w N n cert.2 l h o
  have u : 2*tally (oth k w) k * N + 200000*k ≤ 100000*k*N := cert.1.2
  have a : 2*tally (oth k w) k * n + 200000*k ≤ 100000*k*n := by
    apply le_of_mul_le_mul_right _ p
    nlinarith only [Nat.mul_le_mul_right n u,Nat.mul_le_mul_left (200000*k) (le_of_not_gt h)]
  rw [tally_eq] at a
  have s := sum_le_sum (s := range k) (fun i _ ↦ Nat.div_mul_le_self (oth k w i*n) 100000)
  rw [← sum_mul,← sum_mul] at s
  nlinarith only [a,s]

lemma from_ok (k w : ℕ) (lo : 15 ≤ k) (cert : ok k w = true) : PieceRates k := by
  intro W inst G A j hs hd odd sz hj vol
  let f := fun i ↦ if 2*(i+1) ≤ k then max (P G (i+1)) (#A/2) else P G (i+1)
  have s : Schedule G k (#A/2) (∑ i ∈ range k, f i) := by
    refine ⟨f,le_rfl,fun i _ ↦ ⟨?_,?_⟩⟩
    · intro a b sp p q hp
      exact budget_P G _ a b sp p q ((show P G (i+1) ≤ f i by unfold f; split <;> omega).trans hp)
    intro h
    simp [f,h]
  have v (i) (hi : i ∈ range k) :
      100000 * f i + credit k i ≤ res k w i * #A + debit i := by
    have := mem_range.mp hi
    unfold f res
    split
    next h => exact low_bound G A hs hd sz i h
    next h =>
      rw [credit,if_neg (by omega),add_zero]
      exact (high_bound G A hs hd sz (by omega) w (by omega) (by omega)).trans (Nat.le_add_right _ _)
  have y := sum_le_sum v
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul] at y
  have c := cert
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,tally_eq] at c
  have e := Nat.mul_le_mul_right #A c.1.1.2
  rw [mul_assoc,mul_assoc] at e
  have r := c.1.1.1
  refine ⟨⟨_,s,by omega⟩,?_⟩
  let g := fun i ↦ oth k w i * #A / 100000
  have b : Coupon G k (#A/2) (∑ i ∈ range k, g i) := by
    refine ⟨g,le_rfl,fun i hi ↦ ?_⟩
    by_cases h : 2*(i+1) ≤ k
    · have eq : g i = #A/2 := by unfold g oth; rw [if_pos h]; omega
      refine Or.inr ⟨h,eq.le,fun a ha ↦ ?_⟩
      rw [eq]
      exact cap_vertices G A hs ha (by have := Nat.mul_le_mul_right (#A/2+1) (show 2 ≤ a+1 by omega); omega)
    left
    have bound : P G (i+1) ≤ g i := by
      unfold g oth
      rw [if_neg h,Nat.le_div_iff_mul_le (by decide),mul_comm]
      exact high_bound G A hs hd sz (by omega) w (by omega) (by omega)
    exact fun a b sp p q hp ↦ budget_P G _ a b sp p q (bound.trans hp)
  have u : 2*(∑ i ∈ range k, g i)+2*k ≤ k*#A := other_le k w #A cert sz odd
  exact ⟨_,b,by omega⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma certified (k : ℕ) (lo : 15 ≤ k) (hi : k < 120) : ∃ w, ok k w = true := by
  interval_cases k
  · exact ⟨61687583, by decide +kernel⟩
  · exact ⟨5763697684, by decide +kernel⟩
  · exact ⟨5964707784, by decide +kernel⟩
  · exact ⟨6066717885, by decide +kernel⟩
  · exact ⟨67727885, by decide +kernel⟩
  · exact ⟨68737986, by decide +kernel⟩
  · exact ⟨69748086, by decide +kernel⟩
  · exact ⟨70758087, by decide +kernel⟩
  · exact ⟨626771768187, by decide +kernel⟩
  · exact ⟨636872778287, by decide +kernel⟩
  · exact ⟨6973778288, by decide +kernel⟩
  · exact ⟨6974788388, by decide +kernel⟩
  · exact ⟨7074788388, by decide +kernel⟩
  · exact ⟨7175798389, by decide +kernel⟩
  · exact ⟨7276808489, by decide +kernel⟩
  · exact ⟨7276808489, by decide +kernel⟩
  · exact ⟨7377818589, by decide +kernel⟩
  · exact ⟨77818590, by decide +kernel⟩
  · exact ⟨78818590, by decide +kernel⟩
  · exact ⟨78828690, by decide +kernel⟩
  · exact ⟨79828690, by decide +kernel⟩
  · exact ⟨79838690, by decide +kernel⟩
  · exact ⟨80838691, by decide +kernel⟩
  · exact ⟨80838791, by decide +kernel⟩
  · exact ⟨80848791, by decide +kernel⟩
  · exact ⟨81848791, by decide +kernel⟩
  · exact ⟨81848791, by decide +kernel⟩
  · exact ⟨81848891, by decide +kernel⟩
  · exact ⟨82858892, by decide +kernel⟩
  · exact ⟨82858892, by decide +kernel⟩
  · exact ⟨82858892, by decide +kernel⟩
  · exact ⟨83858892, by decide +kernel⟩
  · exact ⟨83868992, by decide +kernel⟩
  · exact ⟨83868992, by decide +kernel⟩
  · exact ⟨84868992, by decide +kernel⟩
  · exact ⟨84868992, by decide +kernel⟩
  · exact ⟨84878993, by decide +kernel⟩
  · exact ⟨84878993, by decide +kernel⟩
  · exact ⟨85879093, by decide +kernel⟩
  · exact ⟨85879093, by decide +kernel⟩
  · exact ⟨85879093, by decide +kernel⟩
  · exact ⟨85889093, by decide +kernel⟩
  · exact ⟨85889093, by decide +kernel⟩
  · exact ⟨86889093, by decide +kernel⟩
  · exact ⟨86889093, by decide +kernel⟩
  · exact ⟨86889193, by decide +kernel⟩
  · exact ⟨86889193, by decide +kernel⟩
  · exact ⟨86889194, by decide +kernel⟩
  · exact ⟨86899194, by decide +kernel⟩
  · exact ⟨87899194, by decide +kernel⟩
  · exact ⟨87899194, by decide +kernel⟩
  · exact ⟨87899194, by decide +kernel⟩
  · exact ⟨87899194, by decide +kernel⟩
  · exact ⟨87899194, by decide +kernel⟩
  · exact ⟨87899294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨88909294, by decide +kernel⟩
  · exact ⟨89909295, by decide +kernel⟩
  · exact ⟨89909295, by decide +kernel⟩
  · exact ⟨89919295, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨89919395, by decide +kernel⟩
  · exact ⟨90919395, by decide +kernel⟩
  · exact ⟨90919395, by decide +kernel⟩
  · exact ⟨90919395, by decide +kernel⟩
  · exact ⟨90919395, by decide +kernel⟩
  · exact ⟨90919395, by decide +kernel⟩
  · exact ⟨90929395, by decide +kernel⟩
  · exact ⟨90929395, by decide +kernel⟩
  · exact ⟨90929395, by decide +kernel⟩
  · exact ⟨929395, by decide +kernel⟩
  · exact ⟨929395, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨929495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩
  · exact ⟨939495, by decide +kernel⟩

end Rates

lemma rates_finite (k : ℕ) (lo : 15 ≤ k) (hi : k < 120) : PieceRates k := by
  obtain ⟨w,h⟩ := Rates.certified k lo hi
  exact Rates.from_ok k w lo h

/- Complementary thresholds. Moving a vertex across a maximizer gives the
two simultaneous degree bounds needed for the extreme splits. -/
lemma paired_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (p : 0 < d) (l : d ≤ k) :
    ∃ z ≤ #A, Deletes G d (#A-z) ∧ Deletes G (k+1-d) z := by
  let F := fun B : Finset V ↦ (2*(d:ℤ)-1)*#B - 2*(E (inside G B) : ℤ)
  obtain ⟨B,hB,opt⟩ := exists_max_image A.powerset F ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have sub := mem_powerset.mp hB
  have left (x) (hx : x ∈ B) : nbr G B x < d := by
    have v := opt (B.erase x) (mem_powerset.mpr ((erase_subset _ _).trans sub))
    have e := inside_insert G (notMem_erase x B)
    have n := nbr_insert G (notMem_erase x B) x
    rw [insert_erase hx] at e n
    rw [show wt G x x = 0 by simp [wt],zero_add] at n
    have c := card_insert_of_notMem (notMem_erase x B)
    rw [insert_erase hx] at c
    unfold F at v
    rw [c,e,← n] at v
    push_cast at v
    by_contra! h
    have u : (d : ℤ) ≤ nbr G B x := by exact_mod_cast h
    linarith
  have right (x) (hx : x ∈ A) (hn : x ∉ B) : d ≤ nbr G B x := by
    have v := opt (insert x B) (mem_powerset.mpr (insert_subset hx sub))
    unfold F at v
    rw [card_insert_of_notMem hn,inside_insert G hn] at v
    push_cast at v
    by_contra! h
    have u : (nbr G B x : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  refine ⟨#B,card_le_card sub,⟨A \ B,(card_sdiff_of_subset sub).le,?_⟩,⟨B,le_rfl,?_⟩⟩
  · have r : dropSet G (A \ B) ≤ inside G B := by
      intro x y g
      obtain ⟨e,hx,hy⟩ := drop_adj.mp g
      exact ⟨e,Classical.byContradiction fun n ↦ hx (mem_sdiff.mpr ⟨hs _ _ e,n⟩),
        Classical.byContradiction fun n ↦ hy (mem_sdiff.mpr ⟨hs _ _ e.symm,n⟩)⟩
    suffices D (dropSet G (A \ B)) ≤ d-1 by omega
    apply D_le
    intro x
    apply (degree_mono r x).trans
    rw [degree_inside]
    split
    next h => have := left x h; omega
    exact Nat.zero_le _
  suffices D (dropSet G B) ≤ k-d by omega
  apply D_le
  intro x
  by_cases t : 0 < (dropSet G B).degree x
  · obtain ⟨y,hy⟩ := degree_adj t
    obtain ⟨e,hx,_⟩ := drop_adj.mp hy
    have := right x (hs _ _ e) hx
    have a := nbr_add G B x
    have b := (G.degree_le_maxDegree x).trans hd
    rw [dropSet,degree_inside,if_pos (mem_compl.mpr hx)]
    omega
  omega

lemma extreme_delete (g : Deletes G d z) (s : Split d a b) (ext : a = 1 ∨ b = 1) :
    Flex G a b z := by
  obtain ⟨T,u,h⟩ := g
  obtain ⟨ha,hb,e⟩ := s
  have f : Flex (dropSet G T) a b 0 := by
    intro p q _
    rcases ext with rfl|rfl
    · exact (blue (cap_zero (by omega : D (dropSet G T) < b)) ha).mono
        (Nat.zero_le _) (Nat.zero_le _)
    exact (red (cap_zero (by omega : D (dropSet G T) < a)) hb).mono
      (Nat.zero_le _) (Nat.zero_le _)
  exact fun p q hp ↦ flex_drop G T f p q (u.trans hp)

lemma pair_sum {L : ℕ} (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (p : 0 < d) (l : 2*d ≤ k)
    (low : P G d ≤ L) (mid : ∀ a b, Split (k+1-d) a b → 2 ≤ a → 2 ≤ b →
      Flex G a b M) (cost : L+M ≤ #A) :
    max (P G d) (#A/2) + P G (k+1-d) ≤ #A := by
  obtain ⟨z,hz,u,v⟩ := paired_cut G A hs hd p (by omega)
  have a : P G d ≤ max (#A/2) (#A-z) := by
    apply Budget.le
    intro a b s i j e
    by_cases h : 2 ≤ a ∧ 2 ≤ b
    · exact vertex_middle G A hs h.1 h.2 i j (by omega)
    have := s
    unfold Split at this
    exact extreme_delete u s (by omega) i j (by omega)
  have b : P G (k+1-d) ≤ max M z := by
    apply Budget.le
    intro a b s i j e
    by_cases h : 2 ≤ a ∧ 2 ≤ b
    · exact mid a b s h.1 h.2 i j (by omega)
    have := s
    unfold Split at this
    exact extreme_delete v s (by omega) i j (by omega)
  have c : P G (k+1-d) ≤ #A/2 := high_half G A hs (by omega)
  omega

lemma schedule_pairs (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (j : ℕ) (vol : 2*E G+j = k*#A)
    (pairs : ∀ d, 0 < d → 2*d ≤ k → max (P G d) (#A/2) + P G (k+1-d) ≤ #A)
    (strict : j = 0 → ∃ d, 0 < d ∧ 2*d ≤ k ∧ max (P G d) (#A/2) + P G (k+1-d) < #A) :
    ∃ c, Schedule G k (#A/2) c ∧ c+1 ≤ E G+j := by
  let f := fun i ↦ if 2*(i+1) ≤ k then max (P G (i+1)) (#A/2) else P G (i+1)
  let g := fun i ↦ f i + f (k-1-i)
  have eq (i : ℕ) (h : 2*(i+1) ≤ k) :
      g i = max (P G (i+1)) (#A/2) + P G (k+1-(i+1)) := by
    unfold g f
    rw [if_pos h,if_neg (by omega),show k-1-i+1 = k+1-(i+1) by omega]
  have bound (i) (hi : i ∈ range k) : g i ≤ #A := by
    have := mem_range.mp hi
    by_cases h : 2*(i+1) ≤ k
    · rw [eq i h]
      exact pairs _ (by omega) h
    by_cases l : 2*(k-1-i+1) ≤ k
    · have e : g i = g (k-1-i) := by
        unfold g
        rw [show k-1-(k-1-i) = i by omega,add_comm]
      rw [e,eq _ l]
      exact pairs _ (by omega) l
    have b : P G (i+1) ≤ #A/2 := high_half G A hs (by omega)
    unfold g f
    rw [if_neg h,if_neg l,show k-1-i = i by omega]
    omega
  have s : (∑ i ∈ range k, g i) < (∑ _i ∈ range k, #A) + j := by
    by_cases h : j = 0
    · rw [h,add_zero]
      obtain ⟨d,p,l,c⟩ := strict h
      apply sum_lt_sum bound
      refine ⟨d-1,mem_range.mpr (by omega),?_⟩
      rw [eq _ (by omega),Nat.sub_add_cancel p]
      exact c
    exact lt_of_le_of_lt (sum_le_sum bound) (by omega)
  unfold g at s
  rw [sum_add_distrib,sum_range_reflect,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at s
  refine ⟨_,⟨f,le_rfl,fun i _ ↦ ⟨?_,?_⟩⟩,by omega⟩
  · intro a b sp p q hp
    exact budget_P G _ a b sp p q ((show P G (i+1) ≤ f i by unfold f; split <;> omega).trans hp)
  intro h
  simp [f,h]


/- Fixed size sampling. A bad surviving vertex loses at most k-d
neighbors. Count the deletions by their intersection with its padded
neighborhood, and add the bad survivors themselves to the deletion. -/
namespace Small

def hits (n k d r : ℕ) :=
  ∑ i ∈ range (min r (k-d)+1), k.choose i * (n-1-k).choose (r-i)

omit [Fintype V] in
lemma hit_bound (A B : Finset V) {x : V} (hx : x ∈ A) (sub : B ⊆ A.erase x)
    (e : #B = k) (d r : ℕ) :
    #((A.powersetCard r).filter fun T ↦ x ∉ T ∧ #(B ∩ T) ≤ k-d) ≤ hits #A k d r := by
  let C := A.erase x \ B
  let F := fun i ↦ ((B.powersetCard i) ×ˢ (C.powersetCard (r-i))).image
    (fun z ↦ z.1 ∪ z.2)
  apply le_trans (b := #((range (min r (k-d)+1)).biUnion F))
  · apply card_le_card
    intro T h
    obtain ⟨m,u,v⟩ := mem_filter.mp h
    obtain ⟨s,t⟩ := mem_powersetCard.mp m
    have l : #(B ∩ T) ≤ r := by rw [← t]; exact card_le_card inter_subset_right
    refine mem_biUnion.mpr ⟨#(B ∩ T),mem_range.mpr (by omega),
      mem_image.mpr ⟨(B ∩ T,T \ B),mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨inter_subset_left,rfl⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩,?_⟩⟩
    · intro y hy
      obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h ↦ u (h ▸ hy),s hy⟩,hb⟩
    · rw [card_sdiff,inter_comm,t]
    · ext y
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro i _
  have c : #C = #A-1-k := by
    unfold C
    rw [card_sdiff_of_subset sub,card_erase_of_mem hx,e]
  exact card_image_le.trans (by rw [card_product,card_powersetCard,card_powersetCard,e,c])

lemma fixed_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (pos : 0 < d) (dk : d ≤ k)
    (r : ℕ) (ok : #A * hits #A k d r + r * (#A).choose r < (q+1) * (#A).choose r) :
    Deletes G d q := by
  have ex (x : V) (hx : x ∈ A) : ∃ B : Finset V, #B = k ∧ B ⊆ A.erase x ∧ G.neighborFinset x ⊆ B := by
    have sub : G.neighborFinset x ⊆ A.erase x := by
      intro y hy
      have h := (mem_neighborFinset _ _ _).mp hy
      exact mem_erase.mpr ⟨h.ne.symm,hs _ _ h.symm⟩
    have n := (G.degree_le_maxDegree x).trans hd
    rw [← card_neighborFinset_eq_degree] at n
    obtain ⟨B,l,u,e⟩ := exists_subsuperset_card_eq sub n (by rw [card_erase_of_mem hx]; omega)
    exact ⟨B,⟨e,u,l⟩⟩
  choose! B hb using ex
  let W := A.powersetCard r
  let R := fun T : Finset V ↦ A.filter fun x ↦ x ∉ T ∧ #(B x ∩ T) ≤ k-d
  have avg : (∑ T ∈ W, #(R T)) ≤ #A * hits #A k d r := by
    simp only [R,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ A, hits #A k d r := by
        apply sum_le_sum
        intro x hx
        rw [← card_filter]
        exact hit_bound A _ hx (hb x hx).2.1 (hb x hx).1 d r
      _ = _ := by simp
  obtain ⟨T,ht,l⟩ : ∃ T ∈ W, #(R T)+r ≤ q := by
    by_contra! h
    have z := sum_le_sum (s := W) (f := fun _ ↦ q+1) (g := fun T ↦ #(R T)+r) h
    rw [sum_const,sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
      show #W = (#A).choose r from card_powersetCard _ _,mul_comm _ (q+1),mul_comm _ r] at z
    omega
  refine ⟨R T ∪ T,card_union_le _ _ |>.trans (by rwa [(mem_powersetCard.mp ht).2]),?_⟩
  suffices D (dropSet G (R T ∪ T)) ≤ d-1 by omega
  apply D_le
  intro x
  by_contra! h
  obtain ⟨y,hy⟩ := degree_adj (lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨g,hx,_⟩ := drop_adj.mp hy
  have a := hs _ _ g
  apply hx
  refine mem_union_left _ (mem_filter.mpr ⟨a,fun u ↦ hx (mem_union_right _ u),?_⟩)
  have sub : (dropSet G (R T ∪ T)).neighborFinset x ⊆ B x \ T := by
    intro z hz
    obtain ⟨xz,_,nz⟩ := drop_adj.mp ((mem_neighborFinset _ _ _).mp hz)
    exact mem_sdiff.mpr ⟨(hb x a).2.2 ((mem_neighborFinset _ _ _).mpr xz),
      fun u ↦ nz (mem_union_right _ u)⟩
  have u := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_sdiff,inter_comm T,(hb x a).1] at u
  omega

open Rates

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && every f i

lemma every_at {f : ℕ → Bool} {n i : ℕ} (h : every f n = true) (l : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def middle (n d c : ℕ) :=
  every (fun a ↦ if 2 ≤ a ∧ a < d then
    every (fun p ↦ decide (n < (a+1)*(p+1)+(c-p) ∨ n < (d+2-a)*(c-p+1)+p)) (c+1)
    else true) d

omit [Fintype V] in
lemma mid_flex (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (h : middle #A d q = true) (s : Split d a b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Flex G a b q := by
  intro u v l
  obtain ⟨_,_,e⟩ := s
  let i := min q u
  have t := every_at h (show a < d by omega)
  rw [if_pos (by omega)] at t
  have g := of_decide_eq_true (every_at t (show i < q+1 by unfold i; omega))
  rw [show d+2-a = b+1 by omega] at g
  rcases g with g|g
  · exact (vertex_test G A hs (by omega : 1 ≤ a) (by omega : 1 ≤ b) g).mono
      (min_le_right _ _) (by unfold i; omega)
  exact (vertex_test G A hs (by omega : 1 ≤ b) (by omega : 1 ≤ a) g).swap.mono
    (min_le_right _ _) (by unfold i; omega)

def bin (n i : ℕ) := n.descFactorial i / i.factorial

lemma bin_eq (n i : ℕ) : bin n i = n.choose i :=
  (Nat.choose_eq_descFactorial_div_factorial n i).symm

def fixed (k n d c r : ℕ) :=
  decide (n * tally (fun i ↦ bin k i * bin (n-1-k) (r-i)) (min r (k-d)+1) +
    r * bin n r < (c+1)* bin n r)

lemma by_fixed (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (pos : 0 < d) (dk : d ≤ k)
    {r : ℕ} (h : fixed k #A d q r = true) : Deletes G d q := by
  apply fixed_cut G A hs hd sz pos dk r
  simpa only [fixed,decide_eq_true_eq,bin_eq,tally_eq,hits] using h

lemma by_cut (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (cut : Deletes G d q) (mid : middle #A d q = true) : P G d ≤ q := by
  apply Budget.le
  intro a b s
  by_cases l : 2 ≤ a ∧ 2 ≤ b
  · exact mid_flex G A hs mid s l.1 l.2
  exact extreme_delete cut s (by unfold Split at s; omega)

/- Entries give threshold, charge and initial deletion size. -/
def entry : ℕ → ℕ → ℕ × ℕ × ℕ
  | 4, 5 => (4,1,1)
  | 4, 7 => (4,2,2)
  | 4, 9 => (4,3,2)
  | 4, 11 => (4,4,3)
  | 4, 13 => (4,5,3)
  | 5, 11 => (5,3,3)
  | 5, 15 => (5,5,3)
  | 5, 17 => (5,6,4)
  | 6, 7 => (5,2,2)
  | 6, 9 => (5,3,3)
  | 6, 11 => (6,3,2)
  | 7, 9 => (6,3,2)
  | 7, 11 => (6,4,3)
  | 7, 13 => (6,5,4)
  | 7, 15 => (6,6,5)
  | 7, 17 => (7,5,3)
  | 7, 19 => (6,8,6)
  | 8, 9 => (7,3,2)
  | 8, 11 => (7,4,3)
  | 9, 11 => (8,3,2)
  | 9, 13 => (8,4,3)
  | 9, 15 => (8,5,4)
  | 10, 11 => (10,2,1)
  | 10, 13 => (9,4,3)
  | 10, 15 => (9,5,3)
  | 11, 13 => (11,3,1)
  | 11, 15 => (9,6,4)
  | _, _ => (0,0,0)

def valid (k n : ℕ) :=
  let e := entry k n
  if e.1 = 0 then true else
    fixed k n e.1 e.2.1 e.2.2 && middle n e.1 e.2.1

def Special (k n d : ℕ) : Prop :=
  (k = 5 ∧ (n = 7 ∨ n = 9) ∧ d = 4) ∨
  (k = 7 ∧ n = 9 ∧ d = 5) ∨ (k = 5 ∧ n = 13 ∧ d = 5)

instance (k n d : ℕ) : Decidable (Special k n d) := by unfold Special; infer_instance

def reduced (k w n j d : ℕ) :=
  if j = 1 ∧ Special k n d then (if n = 13 then 4 else n/2-1)
  else if d = (entry k n).1 then (entry k n).2.1
  else min (n/2) (rowCost n d (fun i ↦ rate k w i*n/100000))

def price (k w n j i : ℕ) :=
  if 2*(i+1) ≤ k then n/2 else reduced k w n j (i+1)

def invoice (k w n : ℕ) :=
  valid k n &&
  decide (2*tally (price k w n 0) k + 2*k ≤ k*n + (if k%2 = 0 then 2 else 3)) &&
  (if k%2 = 0 then true else decide (2*tally (price k w n 1) k + 2*k ≤ k*n+1))

def limit (k : ℕ) := if k = 4 then 116 else if k ≤ 7 then 72 else if k ≤ 11 then 54 else 40

def passes (k w : ℕ) :=
  decide (2*tally (oth k w) k * (limit k) + 200000*k ≤ 100000*k*(limit k)) &&
  every (fun n ↦ if k < n ∧ n%2 = 1 then invoice k w n else true) (limit k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma witness (k : ℕ) (lo : 4 ≤ k) (hi : k < 15) : ∃ w, passes k w = true := by
  interval_cases k
  · exact ⟨67, by decide +kernel⟩
  · exact ⟨70, by decide +kernel⟩
  · exact ⟨72, by decide +kernel⟩
  · exact ⟨6174, by decide +kernel⟩
  · exact ⟨6476, by decide +kernel⟩
  · exact ⟨6677, by decide +kernel⟩
  · exact ⟨596879, by decide +kernel⟩
  · exact ⟨617080, by decide +kernel⟩
  · exact ⟨637181, by decide +kernel⟩
  · exact ⟨58657382, by decide +kernel⟩
  · exact ⟨60667482, by decide +kernel⟩

lemma long_order {k w n : ℕ} (h : passes k w = true) (l : (limit k) ≤ n) :
    2*(∑ i ∈ range k, oth k w i * n / 100000) + 2*k ≤ k*n := by
  have u : 2*tally (oth k w) k * (limit k) + 200000*k ≤ 100000*k*(limit k) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have a : 2*tally (oth k w) k * n + 200000*k ≤ 100000*k*n := by
    apply le_of_mul_le_mul_right _ (show 0 < limit k by unfold limit; split_ifs <;> decide)
    nlinarith only [Nat.mul_le_mul_right n u,Nat.mul_le_mul_left (200000*k) l]
  rw [tally_eq] at a
  have s := sum_le_sum (s := range k) (fun i _ ↦ Nat.div_mul_le_self (oth k w i*n) 100000)
  rw [← sum_mul,← sum_mul] at s
  nlinarith only [a,s]

lemma parity {n j e : ℕ} (o : Odd n) (vol : 2*e+j = k*n) : k%2 = j%2 := by
  obtain ⟨m,rfl⟩ := o
  rw [mul_add,← mul_assoc,mul_comm k 2,mul_assoc,mul_one] at vol
  omega

lemma get_price {n j e : ℕ} (o : Odd n) (vol : 2*e+j = k*n)
    (c : invoice k w n = true) :
    (∑ i ∈ range k, price k w n j i) + k ≤ e+j+(if j = 0 then 1 else 0) := by
  have par := parity o vol
  simp only [invoice,Bool.and_eq_true,decide_eq_true_eq,tally_eq] at c
  by_cases h : j = 1
  · subst j
    have u := c.2
    rw [if_neg (by omega)] at u
    have v := of_decide_eq_true u
    omega
  have eq : price k w n j = price k w n 0 := by
    funext i
    simp [price,reduced,h]
  rw [eq]
  have u := c.1.2
  split at u <;> split <;> omega

def Specials (G : SimpleGraph V) (k n j : ℕ) :=
  j = 1 → ∀ d, Special k n d → P G d ≤ (if n = 13 then 4 else n/2-1)

lemma reduced_le (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (_lo : 4 ≤ k) (j : ℕ) (sp : Specials G k #A j)
    (c : valid k #A = true) (w : ℕ) (l : k < 2*d) (u : d ≤ k) :
    P G d ≤ reduced k w #A j d := by
  unfold reduced
  split
  next h => exact sp h.1 d h.2
  split
  next h =>
    unfold valid at c
    dsimp only at c
    rw [if_neg (by omega),Bool.and_eq_true] at c
    rw [← h] at c
    exact by_cut G A hs (by_fixed G A hs hd sz (by omega) u c.1) c.2
  exact le_min (high_half G A hs (by omega))
    (row_budget G A hs (fun i ↦ rate k w i * #A / 100000) (rate_cut G A hs hd sz w (by omega) u)
      (fun _ ↦ rate_cut G A hs hd sz w (by omega) (by omega))).le

lemma make_coupon (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (f : ℕ → ℕ) (low : ∀ i, 2*(i+1) ≤ k → f i = #A/2)
    (high : ∀ i, i < k → k < 2*(i+1) → P G (i+1) ≤ f i) :
    Coupon G k (#A/2) (∑ i ∈ range k, f i) := by
  refine ⟨f,le_rfl,fun i hi ↦ ?_⟩
  by_cases h : 2*(i+1) ≤ k
  · refine Or.inr ⟨h,(low i h).le,fun a ha ↦ ?_⟩
    rw [low i h]
    exact cap_vertices G A hs ha (by have := Nat.mul_le_mul_right (#A/2+1) (show 2 ≤ a+1 by omega); omega)
  exact Or.inl fun a b s p q hp ↦ budget_P G _ a b s p q ((high i hi (by omega)).trans hp)

lemma coupon (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (lo : 4 ≤ k) (hi : k < 15)
    (o : Odd #A) (j : ℕ) (vol : 2*E G+j = k*#A) (sp : Specials G k #A j) :
    ∃ c, Coupon G k (#A/2) c ∧ c+k ≤ E G+j+(if j = 0 then 1 else 0) := by
  obtain ⟨w,h⟩ := witness k lo hi
  by_cases l : (limit k) ≤ #A
  · have b := long_order h l
    refine ⟨_,make_coupon G A hs (fun i ↦ oth k w i * #A / 100000) ?_ ?_,by omega⟩
    · intro i hi
      rw [oth,if_pos hi]
      omega
    intro i hi z
    rw [oth,if_neg (by omega),Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact high_bound G A hs hd sz lo w z (by omega)
  have c := every_at (Bool.and_eq_true_iff.mp h).2 (show #A < (limit k) by omega)
  rw [if_pos (show k < #A ∧ #A%2 = 1 by obtain ⟨m,hm⟩ := o; omega)] at c
  refine ⟨_,make_coupon G A hs (price k w #A j) ?_ ?_,get_price o vol c⟩
  · intro i hi
    rw [price,if_pos hi]
  intro i hi z
  rw [price,if_neg (by omega)]
  exact reduced_le G A hs hd sz lo j sp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c).1).1
    w z (by omega)

lemma one_short (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (vol : 2*E G+1 = k*#A) :
    ∃ w ∈ A, G.degree w + 1 = k ∧ ∀ x ∈ A, x ≠ w → G.degree x = k := by
  have eq : inside G A = G := by
    ext x y
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hs _ _ h,hs _ _ h.symm⟩⟩
  have t := volume G A
  rw [eq] at t
  have le (x : V) : G.degree x ≤ k := (G.degree_le_maxDegree x).trans hd
  have total : (∑ _x ∈ A, k) = k*#A := by simp [mul_comm]
  have cnt : (∑ x ∈ A, G.degree x) = 2*E G := by
    have z : exits G A = 0 := by
      apply sum_eq_zero
      intro x _
      rw [nbr_card,card_eq_zero,eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hy,g⟩ := mem_filter.mp hy
      exact (mem_compl.mp hy) (hs _ _ g.symm)
    omega
  obtain ⟨w,hw,l⟩ : ∃ x ∈ A, G.degree x < k := by
    by_contra! h
    have := sum_le_sum h
    omega
  have v := sum_le_sum (s := A.erase w) (fun x _ ↦ le x)
  have c := sum_erase_add A (fun x ↦ G.degree x) hw
  have r := sum_erase_add A (fun _ ↦ k) hw
  refine ⟨w,hw,by omega,fun x hx ne ↦ ?_⟩
  by_contra hk
  have z := sum_lt_sum (s := A.erase w) (fun x _ ↦ le x)
    ⟨x,mem_erase.mpr ⟨ne,hx⟩,lt_of_le_of_ne (le x) hk⟩
  omega

def holes (G : SimpleGraph V) (A : Finset V) (x : V) := A.erase x \ G.neighborFinset x

lemma hole_mem {A : Finset V} {x y : V} :
    y ∈ holes G A x ↔ y ≠ x ∧ y ∈ A ∧ ¬G.Adj x y := by
  simp [holes,and_assoc]

lemma hole_size (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    {x : V} (hx : x ∈ A) : #(holes G A x) = #A - 1 - G.degree x := by
  have sub : G.neighborFinset x ⊆ A.erase x := by
    intro y hy
    have h := (mem_neighborFinset _ _ _).mp hy
    exact mem_erase.mpr ⟨h.ne.symm,hs _ _ h.symm⟩
  rw [holes,card_sdiff_of_subset sub,card_erase_of_mem hx,card_neighborFinset_eq_degree]

lemma keep_set (G : SimpleGraph V) (A U : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (s : U ⊆ A) (l : #A - #U ≤ q) (pos : 0 < d) (h : #U ≤ d+1)
    (f : ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ ¬G.Adj x y) : Deletes G d q := by
  refine ⟨A \ U,by rwa [card_sdiff_of_subset s],?_⟩
  suffices D (dropSet G (A \ U)) ≤ d-1 by omega
  apply D_le
  intro x
  by_contra! b
  have mem (u v) (g : (dropSet G (A \ U)).Adj u v) : u ∈ U := by
    obtain ⟨g,n,_⟩ := drop_adj.mp g
    exact by_contra fun e ↦ n (mem_sdiff.mpr ⟨hs _ _ g,e⟩)
  obtain ⟨z,g⟩ := degree_adj (lt_of_le_of_lt (Nat.zero_le _) b)
  have hx := mem _ _ g
  obtain ⟨y,hy,ne,na⟩ := f x hx
  have s' : (dropSet G (A \ U)).neighborFinset x ⊆ (U.erase x).erase y := by
    intro v hv
    have e := (mem_neighborFinset _ _ _).mp hv
    exact mem_erase.mpr ⟨fun a ↦ na (a ▸ (drop_adj.mp e).1),
      mem_erase.mpr ⟨e.ne.symm,mem _ _ e.symm⟩⟩
  have v := card_le_card s'
  rw [card_neighborFinset_eq_degree,card_erase_of_mem (mem_erase.mpr ⟨ne,hy⟩),
    card_erase_of_mem hx] at v
  omega

lemma near_complete (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (vol : 2*E G+1 = k*#A) (sz : #A = k+2)
    (casesK : k = 5 ∧ d = 4 ∨ k = 7 ∧ d = 5) : Deletes G d (#A/2-1) := by
  obtain ⟨w,hw,dw,full⟩ := one_short G A hs hd vol
  have one (x) (hx : x ∈ A) (n : x ≠ w) : #(holes G A x) = 1 := by
    rw [hole_size G A hs hx,full x hx n]; omega
  have uniq (x) (hx : x ∈ A) (n : x ≠ w) (u v) (a : u ∈ holes G A x)
      (b : v ∈ holes G A x) : u = v :=
    card_le_one.mp (one x hx n).le u a v b
  let U := G.neighborFinset w
  have su : U ⊆ A := fun _ h ↦ hs _ _ ((mem_neighborFinset _ _ _).mp h).symm
  have size : #U = G.degree w := card_neighborFinset_eq_degree _ _
  have pair (x) (hx : x ∈ U) : ∃ y ∈ U, y ∈ holes G A x := by
    have adj := (mem_neighborFinset _ _ _).mp hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(holes G A x) by rw [one x (su hx) adj.ne.symm]; decide)
    obtain ⟨ne,ay,na⟩ := hole_mem.mp hy
    have ny : y ≠ w := fun e ↦ na (e.symm ▸ adj.symm)
    refine ⟨y,(mem_neighborFinset _ _ _).mpr ?_,hy⟩
    by_contra hn
    exact adj.ne (uniq y ay ny w x (hole_mem.mpr ⟨ny.symm,hw,fun e ↦ hn e.symm⟩)
      (hole_mem.mpr ⟨ne.symm,su hx,fun e ↦ na e.symm⟩))
  rcases casesK with h|h
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #U by omega)
    obtain ⟨y,hy,he⟩ := pair x hx
    obtain ⟨ne,ay,na⟩ := hole_mem.mp he
    let T : Finset V := {x,y}
    have c : #T = 2 := by simp [T,ne.symm]
    have st : T ⊆ A := insert_subset (su hx) (singleton_subset_iff.mpr ay)
    apply keep_set G A (A \ T) hs (sdiff_subset) (by rw [card_sdiff_of_subset st]; omega)
      (by omega) (by rw [card_sdiff_of_subset st]; omega)
    intro z hz
    obtain ⟨az,nz⟩ := mem_sdiff.mp hz
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(holes G A z) by
      rw [hole_size G A hs az]; have := (G.degree_le_maxDegree z).trans hd; omega)
    obtain ⟨nv,av,n⟩ := hole_mem.mp hv
    refine ⟨v,mem_sdiff.mpr ⟨av,?_⟩,nv,n⟩
    intro m
    apply nz
    simp only [T,mem_insert,mem_singleton] at m ⊢
    rcases m with m|m <;> subst v
    · exact Or.inr (uniq _ (su hx) ((mem_neighborFinset _ _ _).mp hx).ne.symm z y
        (hole_mem.mpr ⟨nv.symm,az,fun e ↦ n e.symm⟩) he)
    exact Or.inl (uniq _ (su hy) ((mem_neighborFinset _ _ _).mp hy).ne.symm z x
      (hole_mem.mpr ⟨nv.symm,az,fun e ↦ n e.symm⟩)
      (hole_mem.mpr ⟨ne.symm,su hx,fun e ↦ na e.symm⟩))
  apply keep_set G A U hs su (by omega) (by omega) (by omega)
  intro x hx
  obtain ⟨y,hy,he⟩ := pair x hx
  exact ⟨y,hy,(hole_mem.mp he).1,(hole_mem.mp he).2.2⟩

lemma star_bound (H : SimpleGraph V) (x : V) (hb : 1 < b)
    (star : ∀ y z, H.Adj y z → y = x ∨ z = x)
    (deg : ∀ U : Finset V, (∀ z ∈ U, H.Adj x z) → #U < b) : D H < b := by
  suffices D H ≤ b-1 by omega
  apply D_le
  intro y
  rw [← card_neighborFinset_eq_degree]
  by_cases e : y = x
  · subst y
    exact Nat.le_sub_one_of_lt (deg _ fun z hz ↦ (mem_neighborFinset _ _ _).mp hz)
  have sub : H.neighborFinset y ⊆ {x} := by
    intro z hz
    exact mem_singleton.mpr ((star y z ((mem_neighborFinset _ _ _).mp hz)).resolve_left e)
  have := card_le_card sub
  rw [card_singleton] at this
  omega

lemma isolate_one (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    {x : V} (hx : x ∈ A) (deg : ∀ U : Finset V, (∀ z ∈ U, G.Adj x z) → #U < b)
    (hb : 1 < b) (ha : 1 ≤ a)
    (l : #A-1 < (a+1)*(p+1)) : Ach G a b p 0 := by
  let R := G.deleteIncidenceSet x
  refine ⟨R,G.deleteIncidenceSet_le x,cap_vertices R (A.erase x) ?_ ha
    (by rwa [card_erase_of_mem hx]),cap_zero (star_bound _ x hb ?_ ?_)⟩
  · intro u v h
    obtain ⟨e,n,_⟩ := deleteIncidenceSet_adj.mp h
    exact mem_erase.mpr ⟨n,hs _ _ e⟩
  · intro u v g
    by_contra! h
    exact g.2 (deleteIncidenceSet_adj.mpr ⟨g.1,h⟩)
  exact fun U hu ↦ deg U fun z hz ↦ (hu z hz).1

set_option maxHeartbeats 900000 in
lemma thirteen (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ 5) (vol : 2*E G+1 = 5*#A) (sz : #A = 13) : P G 5 ≤ 4 := by
  have cut : Deletes G 5 4 :=
    by_fixed G A hs hd (by omega) (by decide) le_rfl (r := 4) (by rw [sz]; decide +kernel)
  obtain ⟨x,hx,deg,_⟩ := one_short G A hs hd vol
  obtain ⟨y,xy⟩ := degree_adj (show 0 < G.degree x by omega)
  have ay := hs _ _ xy.symm
  have l (U : Finset V) (hu : ∀ z ∈ U, (G.deleteIncidenceSet y).Adj x z) : #U < 4 := by
    have s : U ⊆ (G.neighborFinset x).erase y := by
      intro z hz
      obtain ⟨e,_,ne⟩ := deleteIncidenceSet_adj.mp (hu z hz)
      exact mem_erase.mpr ⟨ne,(mem_neighborFinset _ _ _).mpr e⟩
    have v := card_le_card s
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr xy),card_neighborFinset_eq_degree] at v
    omega
  have key : Ach G 2 4 3 1 := by
    apply Ach.restore y
    refine isolate_one (a := 2) (b := 4) (p := 3) (G.deleteIncidenceSet y) (A.erase y) ?_ (x := x) (mem_erase.mpr ⟨xy.ne,hx⟩) l (by decide) (by decide) (by rw [card_erase_of_mem ay,sz]; decide)
    intro u v h
    obtain ⟨e,n,_⟩ := deleteIncidenceSet_adj.mp h
    exact mem_erase.mpr ⟨n,hs _ _ e⟩
  apply Budget.le
  intro a b s p q hp
  by_cases h : a = 1 ∨ b = 1
  · exact extreme_delete cut s h p q hp
  obtain ⟨ha,hb,e⟩ := s
  by_contra fail
  have u : (a+1)*(p+1)+q ≤ #A := le_of_not_gt fun z ↦ fail (vertex_test _ _ hs ha hb z)
  have v : (b+1)*(q+1)+p ≤ #A := le_of_not_gt fun z ↦ fail (vertex_test _ _ hs hb ha z).swap
  rcases (show a = 2 ∧ b = 4 ∨ a = 3 ∧ b = 3 ∨ a = 4 ∧ b = 2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fail (key.mono (by omega) (by omega))
  · omega
  exact fail (key.swap.mono (by omega) (by omega))

/- Number the neighbors of the deficient vertex 1 through 4. Within
2..4 and 5..8 sort by adjacency to 1. Branch on the remaining edges
and discard a row as soon as its degree differs from five. The unrolled
test fast9 reduces to try9 on the symmetric adjacency matrix. -/
def both9 (f : ℕ → Bool) : Bool := f 0 && f 1

lemma both9_get {f : ℕ → Bool} (h : both9 f = true) (x : ℕ) (l : x ≤ 1) : f x = true := by
  rw [both9,Bool.and_eq_true] at h
  interval_cases x
  · exact h.1
  exact h.2

def try9 (e : Fin 9 → Fin 9 → ℕ) : Bool :=
  ([(4,5,8),(4,5,7),(4,5,6),(1,5,6),(4,7,8),
    (4,6,7),(1,2,5),(1,6,8),(1,2,6),(4,6,8),
    (0,5,8),(2,5,6),(2,7,8)] : List (Fin 9 × Fin 9 × Fin 9)).any
    fun (a,b,c) ↦ (List.finRange 9).all fun i ↦
      decide (i = a ∨ i = b ∨ i = c) ||
      decide ((if i = 0 then 1 else 2) ≤ e i a + e i b + e i c)

def fast9 (x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x26 x27 x28 x34 x35 x36 x37 x38 x45 x46 x47 x48 x56 x57 x58 x67 x68 x78 : ℕ) : Bool :=
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x15+x18) && (
    decide (2 ≤ x24+x25+x28) && (
    decide (2 ≤ x34+x35+x38) && (
    decide (2 ≤ x46+x56+x68) && (
    decide (2 ≤ x47+x57+x78) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x15+x17) && (
    decide (2 ≤ x24+x25+x27) && (
    decide (2 ≤ x34+x35+x37) && (
    decide (2 ≤ x46+x56+x67) && (
    decide (2 ≤ x48+x58+x78) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x15+x16) && (
    decide (2 ≤ x24+x25+x26) && (
    decide (2 ≤ x34+x35+x36) && (
    decide (2 ≤ x47+x57+x67) && (
    decide (2 ≤ x48+x58+x68) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x12+x25+x26) && (
    decide (2 ≤ x13+x35+x36) && (
    decide (2 ≤ x14+x45+x46) && (
    decide (2 ≤ x17+x57+x67) && (
    decide (2 ≤ x18+x58+x68) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x17+x18) && (
    decide (2 ≤ x24+x27+x28) && (
    decide (2 ≤ x34+x37+x38) && (
    decide (2 ≤ x45+x57+x58) && (
    decide (2 ≤ x46+x67+x68) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x16+x17) && (
    decide (2 ≤ x24+x26+x27) && (
    decide (2 ≤ x34+x36+x37) && (
    decide (2 ≤ x45+x56+x57) && (
    decide (2 ≤ x48+x68+x78) && ( true))))))) || (
  (decide (1 ≤ 1+1+0) && (
    decide (2 ≤ x13+x23+x35) && (
    decide (2 ≤ x14+x24+x45) && (
    decide (2 ≤ x16+x26+x56) && (
    decide (2 ≤ x17+x27+x57) && (
    decide (2 ≤ x18+x28+x58) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x12+x26+x28) && (
    decide (2 ≤ x13+x36+x38) && (
    decide (2 ≤ x14+x46+x48) && (
    decide (2 ≤ x15+x56+x58) && (
    decide (2 ≤ x17+x67+x78) && ( true))))))) || (
  (decide (1 ≤ 1+1+0) && (
    decide (2 ≤ x13+x23+x36) && (
    decide (2 ≤ x14+x24+x46) && (
    decide (2 ≤ x15+x25+x56) && (
    decide (2 ≤ x17+x27+x67) && (
    decide (2 ≤ x18+x28+x68) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x14+x16+x18) && (
    decide (2 ≤ x24+x26+x28) && (
    decide (2 ≤ x34+x36+x38) && (
    decide (2 ≤ x45+x56+x58) && (
    decide (2 ≤ x47+x67+x78) && ( true))))))) || (
  (decide (2 ≤ 1+x15+x18) && (
    decide (2 ≤ 1+x25+x28) && (
    decide (2 ≤ 1+x35+x38) && (
    decide (2 ≤ 1+x45+x48) && (
    decide (2 ≤ 0+x56+x68) && (
    decide (2 ≤ 0+x57+x78) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x12+x15+x16) && (
    decide (2 ≤ x23+x35+x36) && (
    decide (2 ≤ x24+x45+x46) && (
    decide (2 ≤ x27+x57+x67) && (
    decide (2 ≤ x28+x58+x68) && ( true))))))) || (
  (decide (1 ≤ 1+0+0) && (
    decide (2 ≤ x12+x17+x18) && (
    decide (2 ≤ x23+x37+x38) && (
    decide (2 ≤ x24+x47+x48) && (
    decide (2 ≤ x25+x57+x58) && (
    decide (2 ≤ x26+x67+x68) && ( true))))))) || (
  false)))))))))))))

def scan9 : Bool :=
  both9 fun x12 ↦ both9 fun x13 ↦ both9 fun x14 ↦ both9 fun x15 ↦ both9 fun x16 ↦ both9 fun x17 ↦ both9 fun x18 ↦
  !decide (x12 ≤ x13 ∧ x13 ≤ x14 ∧ x15 ≤ x16 ∧ x16 ≤ x17 ∧ x17 ≤ x18) ||
  ((1+0+x12+x13+x14+x15+x16+x17+x18 != 5) ||
  both9 fun x23 ↦ both9 fun x24 ↦ both9 fun x25 ↦ both9 fun x26 ↦ both9 fun x27 ↦ both9 fun x28 ↦
  (1+x12+0+x23+x24+x25+x26+x27+x28 != 5) ||
  both9 fun x34 ↦ both9 fun x35 ↦ both9 fun x36 ↦ both9 fun x37 ↦ both9 fun x38 ↦
  (1+x13+x23+0+x34+x35+x36+x37+x38 != 5) ||
  both9 fun x45 ↦ both9 fun x46 ↦ both9 fun x47 ↦ both9 fun x48 ↦
  (1+x14+x24+x34+0+x45+x46+x47+x48 != 5) ||
  both9 fun x56 ↦ both9 fun x57 ↦ both9 fun x58 ↦
  (0+x15+x25+x35+x45+0+x56+x57+x58 != 5) ||
  both9 fun x67 ↦ both9 fun x68 ↦
  (0+x16+x26+x36+x46+x56+0+x67+x68 != 5) ||
  both9 fun x78 ↦
  (0+x17+x27+x37+x47+x57+x67+0+x78 != 5) ||
  ((0+x18+x28+x38+x48+x58+x68+x78+0 != 5) ||
  fast9 x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x26 x27 x28 x34 x35 x36 x37 x38 x45 x46 x47 x48 x56 x57 x58 x67 x68 x78))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma scan9_ok : scan9 = true := by decide +kernel

lemma skip9 {P : Prop} [Decidable P] {b : Bool} (h : (!decide P || b) = true) (hp : P) : b = true := by
  simpa [hp] using h

lemma row9 {s : ℕ} {b : Bool} (h : ((s != 5) || b) = true) (e : s = 5) : b = true := by
  simpa [e] using h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma solve9 (e : Fin 9 → Fin 9 → ℕ) (l : ∀ i j, e i j ≤ 1)
    (sym : ∀ i j, e j i = e i j) (diag : ∀ i, e i i = 0)
    (first : ∀ i, e 0 i = if 0 < i ∧ i ≤ 4 then 1 else 0)
    (sorted : e 1 2 ≤ e 1 3 ∧ e 1 3 ≤ e 1 4 ∧ e 1 5 ≤ e 1 6 ∧ e 1 6 ≤ e 1 7 ∧ e 1 7 ≤ e 1 8)
    (rows : ∀ i, i ≠ 0 → ∑ j, e i j = 5) : try9 e = true := by
  have h := scan9_ok
  unfold scan9 at h
  have h := both9_get h _ (l 1 2)
  have h := both9_get h _ (l 1 3)
  have h := both9_get h _ (l 1 4)
  have h := both9_get h _ (l 1 5)
  have h := both9_get h _ (l 1 6)
  have h := both9_get h _ (l 1 7)
  have h := both9_get h _ (l 1 8)
  have h := skip9 h sorted
  have r1 := rows 1 (by decide)
  rw [show ∑ j, e 1 j = e 1 0+e 1 1+e 1 2+e 1 3+e 1 4+e 1 5+e 1 6+e 1 7+e 1 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 1,first] at r1
  have h := row9 h r1
  have h := both9_get h _ (l 2 3)
  have h := both9_get h _ (l 2 4)
  have h := both9_get h _ (l 2 5)
  have h := both9_get h _ (l 2 6)
  have h := both9_get h _ (l 2 7)
  have h := both9_get h _ (l 2 8)
  have r2 := rows 2 (by decide)
  rw [show ∑ j, e 2 j = e 2 0+e 2 1+e 2 2+e 2 3+e 2 4+e 2 5+e 2 6+e 2 7+e 2 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 2,sym 1 2,first] at r2
  have h := row9 h r2
  have h := both9_get h _ (l 3 4)
  have h := both9_get h _ (l 3 5)
  have h := both9_get h _ (l 3 6)
  have h := both9_get h _ (l 3 7)
  have h := both9_get h _ (l 3 8)
  have r3 := rows 3 (by decide)
  rw [show ∑ j, e 3 j = e 3 0+e 3 1+e 3 2+e 3 3+e 3 4+e 3 5+e 3 6+e 3 7+e 3 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 3,sym 1 3,sym 2 3,first] at r3
  have h := row9 h r3
  have h := both9_get h _ (l 4 5)
  have h := both9_get h _ (l 4 6)
  have h := both9_get h _ (l 4 7)
  have h := both9_get h _ (l 4 8)
  have r4 := rows 4 (by decide)
  rw [show ∑ j, e 4 j = e 4 0+e 4 1+e 4 2+e 4 3+e 4 4+e 4 5+e 4 6+e 4 7+e 4 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 4,sym 1 4,sym 2 4,sym 3 4,first] at r4
  have h := row9 h r4
  have h := both9_get h _ (l 5 6)
  have h := both9_get h _ (l 5 7)
  have h := both9_get h _ (l 5 8)
  have r5 := rows 5 (by decide)
  rw [show ∑ j, e 5 j = e 5 0+e 5 1+e 5 2+e 5 3+e 5 4+e 5 5+e 5 6+e 5 7+e 5 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 5,sym 1 5,sym 2 5,sym 3 5,sym 4 5,first] at r5
  have h := row9 h r5
  have h := both9_get h _ (l 6 7)
  have h := both9_get h _ (l 6 8)
  have r6 := rows 6 (by decide)
  rw [show ∑ j, e 6 j = e 6 0+e 6 1+e 6 2+e 6 3+e 6 4+e 6 5+e 6 6+e 6 7+e 6 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 6,sym 1 6,sym 2 6,sym 3 6,sym 4 6,sym 5 6,first] at r6
  have h := row9 h r6
  have h := both9_get h _ (l 7 8)
  have r7 := rows 7 (by decide)
  rw [show ∑ j, e 7 j = e 7 0+e 7 1+e 7 2+e 7 3+e 7 4+e 7 5+e 7 6+e 7 7+e 7 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 7,sym 1 7,sym 2 7,sym 3 7,sym 4 7,sym 5 7,sym 6 7,first] at r7
  have h := row9 h r7
  have r8 := rows 8 (by decide)
  rw [show ∑ j, e 8 j = e 8 0+e 8 1+e 8 2+e 8 3+e 8 4+e 8 5+e 8 6+e 8 7+e 8 8 by
    simp [Fin.sum_univ_succ,add_assoc],diag,sym 0 8,sym 1 8,sym 2 8,sym 3 8,sym 4 8,sym 5 8,sym 6 8,sym 7 8,first] at r8
  have h := row9 h r8
  have eq : e = ![![0,1,1,1,1,0,0,0,0],
      ![1,0,e 1 2,e 1 3,e 1 4,e 1 5,e 1 6,e 1 7,e 1 8],
      ![1,e 1 2,0,e 2 3,e 2 4,e 2 5,e 2 6,e 2 7,e 2 8],
      ![1,e 1 3,e 2 3,0,e 3 4,e 3 5,e 3 6,e 3 7,e 3 8],
      ![1,e 1 4,e 2 4,e 3 4,0,e 4 5,e 4 6,e 4 7,e 4 8],
      ![0,e 1 5,e 2 5,e 3 5,e 4 5,0,e 5 6,e 5 7,e 5 8],
      ![0,e 1 6,e 2 6,e 3 6,e 4 6,e 5 6,0,e 6 7,e 6 8],
      ![0,e 1 7,e 2 7,e 3 7,e 4 7,e 5 7,e 6 7,0,e 7 8],
      ![0,e 1 8,e 2 8,e 3 8,e 4 8,e 5 8,e 6 8,e 7 8,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact diag _ | exact sym _ _ | exact first _ | exact (sym _ _).trans (first _)
  rw [eq]
  exact h

omit [Fintype V] in
lemma sort_three (T : Finset V) (c : #T = 3) (g : V → ℕ) :
    ∃ b c d, T = {b,c,d} ∧ g b ≤ g c ∧ g c ≤ g d := by
  obtain ⟨b,hb,lb⟩ := exists_min_image T g (card_pos.mp (by omega))
  have h := card_erase_of_mem hb
  obtain ⟨c,hc,lc⟩ := exists_min_image (T.erase b) g (card_pos.mp (by omega))
  have h' := card_erase_of_mem hc
  obtain ⟨d,hd⟩ := card_eq_one.mp (show #((T.erase b).erase c) = 1 by omega)
  exact ⟨b,c,d,by rw [← hd,insert_erase hc,insert_erase hb],lb _ (mem_of_mem_erase hc),
    lc _ (mem_of_mem_erase (by rw [hd]; exact mem_singleton_self d))⟩

set_option maxHeartbeats 1800000 in
lemma nine (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ 5) (vol : 2*E G+1 = 5*#A) (sz : #A = 9) : Deletes G 4 3 := by
  obtain ⟨w,hw,dw,full⟩ := one_short G A hs hd vol
  have na : #(G.neighborFinset w) = 4 := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(G.neighborFinset w) by omega)
  obtain ⟨b,c,d,h,bc,cd⟩ := sort_three ((G.neighborFinset w).erase a)
    (by rw [card_erase_of_mem ha]; omega) (wt G a)
  have H : G.neighborFinset w = {a,b,c,d} := by rw [← h,insert_erase ha]
  have nh : #(holes G A w) = 4 := by rw [hole_size G A hs hw]; omega
  obtain ⟨u,hu,lu⟩ := exists_min_image (holes G A w) (wt G a) (card_pos.mp (by omega))
  obtain ⟨v,r,s,h',vr,rs⟩ := sort_three ((holes G A w).erase u)
    (by rw [card_erase_of_mem hu]; omega) (wt G a)
  have K : holes G A w = {u,v,r,s} := by rw [← h',insert_erase hu]
  have uv := lu v (by rw [K]; simp)
  let f : Fin 9 → V := ![w,a,b,c,d,u,v,r,s]
  have cover : univ.image f = A := by
    have eq : A = insert w (G.neighborFinset w ∪ holes G A w) := by
      ext x
      simp only [mem_insert,mem_union,mem_neighborFinset,hole_mem]
      have : G.Adj w x → x ∈ A := fun h ↦ hs _ _ h.symm
      grind
    rw [eq,H,K]
    ext x
    simp [f,Fin.exists_fin_succ]
    simp only [eq_comm, or_left_comm]
  have inj : Function.Injective f := by
    have h : Set.InjOn f (↑(univ : Finset (Fin 9))) :=
      card_image_iff.mp (by rw [cover,sz,card_univ,Fintype.card_fin])
    exact fun i j e ↦ h (mem_univ i) (mem_univ j) e
  have mem (i) : f i ∈ A := cover ▸ mem_image_of_mem f (mem_univ i)
  let e := fun i j ↦ wt G (f i) (f j)
  have row (i : Fin 9) (hi : i ≠ 0) : ∑ j, e i j = 5 := by
    have sub : G.neighborFinset (f i) ⊆ A := fun _ h ↦ hs _ _ ((mem_neighborFinset _ _ _).mp h).symm
    have eq : A.filter (G.Adj (f i)) = G.neighborFinset (f i) := by
      ext y
      rw [mem_filter,mem_neighborFinset]
      exact ⟨And.right,fun h ↦ ⟨sub ((mem_neighborFinset _ _ _).mpr h),h⟩⟩
    change ∑ j, wt G (f i) (f j) = 5
    rw [← sum_image (f := fun y ↦ wt G (f i) y) inj.injOn,cover,← nbr,nbr_card,eq,
      card_neighborFinset_eq_degree,full _ (mem i) (fun h ↦ hi (inj h))]
  have fi (i : Fin 9) : e 0 i = if 0 < i ∧ i ≤ 4 then 1 else 0 := by
    by_cases l : 0 < i ∧ i ≤ 4
    · have t : f i ∈ G.neighborFinset w := by
        rw [H]
        fin_cases i <;> first | exact False.elim (by revert l; decide) | simp [f]
      exact (if_pos ((mem_neighborFinset _ _ _).mp t)).trans (if_pos l).symm
    have t : ¬G.Adj w (f i) := by
      intro h
      have m := (mem_neighborFinset _ _ _).mpr h
      rw [H] at m
      have z : f i ∈ ({f 1,f 2,f 3,f 4} : Finset V) := m
      simp only [mem_insert,mem_singleton,inj.eq_iff] at z
      omega
    exact (if_neg t).trans (if_neg l).symm
  have q := solve9 e (by intros; unfold e wt; split <;> omega)
    (by intros; simp only [e,wt,adj_comm]) (by intro i; simp [e,wt]) fi ⟨bc,cd,uv,vr,rs⟩ row
  unfold try9 at q
  obtain ⟨⟨i,j,k⟩,h,q⟩ := List.any_eq_true.mp q
  have distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  let T : Finset V := {f i,f j,f k}
  refine ⟨T,by simp [T,inj.eq_iff,distinct.1,distinct.2.1,distinct.2.2],?_⟩
  suffices D (dropSet G T) ≤ 3 by omega
  apply D_le
  intro y
  by_contra! gt
  obtain ⟨z,hz⟩ := degree_adj (lt_trans (by decide : 0 < 3) gt)
  obtain ⟨adj,ny,_⟩ := drop_adj.mp hz
  have my := hs _ _ adj
  rw [← cover] at my
  obtain ⟨x,_,rfl⟩ := mem_image.mp my
  have t := List.all_eq_true.mp q x (List.mem_finRange x)
  have notin : ¬(x = i ∨ x = j ∨ x = k) := by simpa [T,inj.eq_iff] using ny
  have z' : (if x = 0 then 1 else 2) ≤ e x i + e x j + e x k :=
    by
      change (decide (x = i ∨ x = j ∨ x = k) || decide ((if x = 0 then 1 else 2) ≤ e x i + e x j + e x k)) = true at t
      simpa [notin] using t
  have count : nbr G T (f x) = e x i + e x j + e x k := by
    simp [T,nbr,inj.eq_iff,distinct.1,distinct.2.1,distinct.2.2,e,add_assoc]
  have g := nbr_add G T (f x)
  rw [dropSet,degree_inside,if_pos (mem_compl.mpr ny)] at gt
  split at z'
  next hx => subst x; change G.degree (f 0) + 1 = 5 at dw; omega
  have := (G.degree_le_maxDegree (f x)).trans hd
  omega

lemma specials (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (j : ℕ) (vol : 2*E G+j = k*#A) : Specials G k #A j := by
  rintro rfl d (⟨rfl,h,rfl⟩|⟨rfl,h,rfl⟩|⟨rfl,h,rfl⟩)
  · rw [if_neg (by omega)]
    apply by_cut G A hs
    · rcases h with h|h
      · exact near_complete G A hs hd vol (by omega) (by decide)
      rw [h]
      exact nine G A hs hd vol h
    rcases h with h|h <;> rw [h] <;> decide +kernel
  · rw [if_neg (by omega)]
    exact by_cut G A hs (near_complete G A hs hd vol (by omega) (by decide)) (by rw [h]; decide +kernel)
  rw [if_pos h]
  exact thirteen G A hs hd vol h

/- A failed pair gives two actual failed colorings. This form avoids
rounding the two ranks independently in the subsequent estimates. -/
def Clash (G : SimpleGraph V) (n k d : ℕ) :=
  ∃ a b p q u v : ℕ, 2 ≤ a ∧ a ≤ b ∧ a+b+d = k+2 ∧
    ¬Ach G 1 d p q ∧ ¬Ach G a b u v ∧ n < (p+q+1)+(u+v+1)

omit [Fintype V] in
lemma low_failure (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (h : #A/2 < P G d) : ∃ p q, ¬Ach G 1 d p q ∧ P G d ≤ p+q+1 := by
  by_contra! no
  have z : P G d ≤ P G d-1 := by
    apply Budget.le
    rintro a b ⟨ha,hb,e⟩ p q l
    by_cases t : 2 ≤ a ∧ 2 ≤ b
    · exact vertex_middle G A hs t.1 t.2 p q (by omega)
    rcases (show a = 1 ∧ b = d ∨ a = d ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · by_contra g
      have := no p q g
      omega
    suffices z : Ach G 1 a q p from z.swap
    by_contra g
    have := no q p g
    omega
  omega

lemma no_clash (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (p : 0 < d) (l : 2*d ≤ k) (c : ¬Clash G #A k d) :
    max (P G d) (#A/2) + P G (k+1-d) ≤ #A := by
  by_cases t : P G d ≤ #A/2
  · have : P G (k+1-d) ≤ #A/2 := high_half G A hs (by omega)
    omega
  obtain ⟨i,j,f,r⟩ := low_failure G A hs (by omega : #A/2 < P G d)
  have s := vertex_bound G A hs d
  have m : P G d ≤ #A := by
    apply s.trans
    have v := Nat.div_mul_le_self ((d+1)*#A-d) (2*d+1)
    apply le_of_mul_le_mul_right _ (show 0 < 2*d+1 by omega)
    rw [mul_comm #A]
    exact v.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by omega)))
  apply pair_sum (M := #A-P G d) G A hs hd p l le_rfl _ (by omega)
  rintro a b ⟨_,_,e⟩ ha hb u v h
  by_contra fail
  apply c
  by_cases ab : a ≤ b
  · exact ⟨a,b,i,j,u,v,ha,ab,by omega,f,fail,by omega⟩
  exact ⟨b,a,i,j,v,u,hb,by omega,by omega,f,fun g ↦ fail g.swap,by omega⟩

omit [Fintype V] in
lemma product_rank (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (fail : ¬Ach G a b p q) :
    (3*(a+b)-4)*(p+q+1) + (2*(a+b)-4) ≤ (a+b)*#A := by
  have h := vertex_rank G A hs (by omega) (by omega) fail
  have m : 2*(a+b)-4 ≤ a*b := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    have e : 2*(2+i+(2+j))-4+4 = 2*(2+i+(2+j)) := by omega
    nlinarith [Nat.zero_le (i*j)]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (show 3*(a+b)-4 ≤ a*b+a+b by omega)) m).trans h

set_option maxHeartbeats 1000000 in
lemma ordinary (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (lo : 6 ≤ k) (hi : k < 15) (p : 2 ≤ d) (l : 2*d ≤ k) :
    max (P G d) (#A/2) + P G (k+1-d) ≤ #A := by
  apply no_clash G A hs hd (by omega) l
  rintro ⟨a,b,i,j,u,v,ha,ab,e,f,g,h⟩
  have low := vertex_rank G A hs le_rfl (by omega) f
  have high := product_rank G A hs ha (by omega) g
  rw [show a+b = k+2-d by omega] at high
  by_cases small : k = 6 ∨ k = 7 ∧ d = 2
  · have x := Rates.bonus_rank G A hs hd le_rfl (by omega) f
    have y := Rates.bonus_rank G A hs hd (by omega : 1 ≤ d) le_rfl (p := j) (q := i) (fun z ↦ f z.swap)
    have z := Rates.bonus_rank G A hs hd (by omega) (by omega) g
    have w := Rates.bonus_rank G A hs hd (by omega : 1 ≤ b) (by omega : 1 ≤ a)
      (p := v) (q := u) (fun r ↦ g r.swap)
    clear low high
    have ma : a ≤ 3 := by omega
    have md : d ≤ 3 := by omega
    have eb : b = k+2-d-a := by omega
    rw [eb] at w
    rcases small with rfl|⟨rfl,rfl⟩
    · interval_cases d <;> interval_cases a <;> omega
    interval_cases a <;> omega
  let I := i+j+1
  let U := u+v+1
  let S := k+2-d
  have L : (2*d+1)*I ≤ (d+1)*#A := by
    simp only [one_mul] at low
    rw [show 2*d+1 = d+1+d by omega,show (d+1)*#A = (1+d)*#A by rw [add_comm d 1]]
    exact (Nat.le_add_right _ _).trans low
  have H : (3*S-4)*U ≤ S*#A := (Nat.le_add_right _ _).trans high
  have cmp (c : ℕ) (dc : c ≤ d) (sc : 4 < 3*S) (tc : (2*c+1)*S ≤ (3*S-4)*c) :
      False := by
    have lI : (2*c+1)*I ≤ (c+1)*#A := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*d+1 by omega)
      calc
        _ = (2*c+1)*((2*d+1)*I) := by ring
        _ ≤ (2*c+1)*((d+1)*#A) := Nat.mul_le_mul_left _ L
        _ ≤ _ := by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ (by linarith only [dc])
    have hU : (2*c+1)*U ≤ c*#A := by
      apply le_of_mul_le_mul_left _ (show 0 < 3*S-4 by omega)
      calc
        _ = (2*c+1)*((3*S-4)*U) := by ring
        _ ≤ (2*c+1)*(S*#A) := Nat.mul_le_mul_left _ H
        _ ≤ _ := by
          rw [← mul_assoc,← mul_assoc]
          apply Nat.mul_le_mul_right
          exact tc
    exact (not_le_of_gt h) (show I+U ≤ #A by
      apply le_of_mul_le_mul_left _ (show 0 < 2*c+1 by omega)
      rw [mul_add]
      exact (add_le_add lI hU).trans_eq (by ring))
  by_cases d2 : d = 2
  · exact cmp 2 p (by unfold S; omega) (by unfold S; omega)
  exact cmp 3 (by omega) (by unfold S; omega) (by unfold S; omega)

set_option maxHeartbeats 900000 in
lemma strict_high (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (odd : Odd #A) (lo : 10 ≤ k) (hi : k < 15)
    (h : d = 2 ∨ 13 ≤ k ∧ d = 1) :
    max (P G d) (#A/2) + P G (k+1-d) < #A := by
  have z : P G (k+1-d) ≤ #A/2 := high_half G A hs (by omega)
  obtain ⟨m,hm⟩ := odd
  by_cases t : P G d ≤ #A/2
  · omega
  obtain ⟨i,j,f,r⟩ := low_failure G A hs (by omega : #A/2 < P G d)
  have x := Rates.bonus_rank G A hs hd le_rfl (by omega) f
  have y := Rates.bonus_rank G A hs hd (by omega : 1 ≤ d) le_rfl
    (p := j) (q := i) (fun z ↦ f z.swap)
  have aux (w : ℕ) : 100000 * P G (k+1-d) ≤ high k w (k+1-d) * #A :=
    high_bound G A hs hd sz (by omega) w (by omega) (by omega)
  have l : 1 ≤ d := by omega
  have u : d ≤ 2 := by omega
  rcases h with rfl|⟨l',rfl⟩
  · interval_cases k
    · have a := aux 596879
      rw [show high 10 596879 (10+1-2) = 40203 by decide +kernel] at a
      omega
    · have a := aux 617080
      rw [show high 11 617080 (11+1-2) = 37932 by decide +kernel] at a
      omega
    · have a := aux 637181
      rw [show high 12 637181 (12+1-2) = 37500 by decide +kernel] at a
      omega
    · have a := aux 58657382
      rw [show high 13 58657382 (13+1-2) = 37143 by decide +kernel] at a
      omega
    have a := aux 60667482
    rw [show high 14 60667482 (14+1-2) = 36843 by decide +kernel] at a
    omega
  interval_cases k
  · have a := aux 58657382
    rw [show high 13 58657382 (13+1-1) = 34089 by decide +kernel] at a
    by_cases big : 16 ≤ m
    · omega
    have lower : 7 ≤ m := by omega
    interval_cases m <;> omega
  have a := aux 60667482
  rw [show high 14 60667482 (14+1-1) = 32468 by decide +kernel] at a
  omega

/- Grow a set C with a vertex cover T of all edges meeting C. Each new
unpaid vertex after the first shares a neighbor with the previous set.
If growth stops early, C is closed and can be colored as a whole. -/
lemma grow_cover (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (ne : A.Nonempty) (hk : 4 ≤ k) (z : ℕ) (hz : 0 < z) :
    ∃ (t : ℕ) (C T : Finset V), 0 < t ∧ t ≤ z ∧ C ⊆ A ∧ T ⊆ C ∧
      #C = #T + t ∧ #T ≤ (k-1)*t+1 ∧
      (∀ x ∈ C, ∀ y, G.Adj x y → x ∈ T ∨ y ∈ T) ∧
      (t < z → ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases h : z = 0
    · subst z
      obtain ⟨x,hx⟩ := ne
      let N := G.neighborFinset x
      have nx : x ∉ N := fun e ↦ ((mem_neighborFinset _ _ _).mp e).ne rfl
      have bound : #N ≤ k := by
        rw [show #N = G.degree x from card_neighborFinset_eq_degree _ _]
        exact (G.degree_le_maxDegree x).trans hd
      refine ⟨1,insert x N,N,by decide,le_rfl,insert_subset hx
        (fun _ hy ↦ hs _ _ ((mem_neighborFinset _ _ _).mp hy).symm),subset_insert _ _,
        card_insert_of_notMem nx,by omega,?_,by omega⟩
      intro u hu v e
      rcases mem_insert.mp hu with rfl|m
      · exact Or.inr ((mem_neighborFinset _ _ _).mpr e)
      exact Or.inl m
    obtain ⟨t,C,T,ht,tz,ca,tc,cost,l,cov,closed⟩ := ih (by omega)
    by_cases cl : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C
    · exact ⟨t,C,T,ht,by omega,ca,tc,cost,l,cov,fun _ ↦ cl⟩
    have et : t = z := by by_contra e; exact cl (closed (by omega))
    subst t
    push Not at cl
    obtain ⟨u,hu,x,e,nx⟩ := cl
    let N := G.neighborFinset x \ C
    have sub : N ⊆ A := fun _ hy ↦ hs _ _ ((mem_neighborFinset _ _ _).mp
      (mem_sdiff.mp hy).1).symm
    have small : #N ≤ k-1 := by
      have m : u ∈ G.neighborFinset x := (mem_neighborFinset _ _ _).mpr e.symm
      have b : N ⊆ (G.neighborFinset x).erase u := fun y hy ↦
        mem_erase.mpr ⟨fun a ↦ (mem_sdiff.mp hy).2 (a.symm ▸ hu),(mem_sdiff.mp hy).1⟩
      have r := card_le_card b
      rw [card_erase_of_mem m,card_neighborFinset_eq_degree] at r
      have := (G.degree_le_maxDegree x).trans hd
      omega
    have dis : Disjoint C N := disjoint_left.mpr fun _ a b ↦ (mem_sdiff.mp b).2 a
    have xn : x ∉ C ∪ N := fun a ↦ (mem_union.mp a).elim nx fun b ↦
      ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp b).1).ne rfl
    refine ⟨z+1,insert x (C ∪ N),T ∪ N,by omega,le_rfl,
      insert_subset (hs _ _ e.symm) (union_subset ca sub),
      (union_subset_union tc (Subset.refl _)).trans (subset_insert _ _),?_,?_,?_,by omega⟩
    · rw [card_insert_of_notMem xn,card_union_of_disjoint dis,
        card_union_of_disjoint (dis.mono_left tc)]
      omega
    · rw [card_union_of_disjoint (dis.mono_left tc),Nat.mul_succ]
      omega
    intro w hw y wy
    rcases mem_insert.mp hw with rfl|hw
    · right
      by_cases my : y ∈ C
      · exact mem_union_left _ ((cov y my _ wy.symm).resolve_right fun m ↦ nx (tc m))
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr wy,my⟩)
    rcases mem_union.mp hw with cw|nw
    · exact (cov _ cw _ wy).imp (mem_union_left _) (mem_union_left _)
    exact Or.inl (mem_union_right _ nw)

set_option maxHeartbeats 900000 in
lemma cover_bonus (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (hk : 4 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℕ)
    (pay : (k-1)*z+1 ≤ q) (lt : #A < (a+1)*(p+1)+q+z) : Ach G a b p q := by
  induction z using Nat.strong_induction_on generalizing A G q with
  | h z ih =>
    by_cases trivial : #A < (a+1)*(p+1)+q
    · exact vertex_test _ _ hs ha hb trivial
    obtain ⟨t,C,T,ht,tz,ca,tc,cost,l,cov,closed⟩ :=
      grow_cover G A hs hd (card_pos.mp (by omega)) hk z (by omega)
    have size := card_sdiff_add_card_eq_card ca
    have le : #T ≤ q := l.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ tz) 1).trans pay)
    have sub : ∀ u v, (dropSet G T).Adj u v → u ∈ A \ C := by
      intro u v h
      obtain ⟨e,nu,nv⟩ := drop_adj.mp h
      exact mem_sdiff.mpr ⟨hs _ _ e,fun m ↦ (cov _ m _ e).elim nu nv⟩
    by_cases eq : t = z
    · exact (Rates.restoreSet G T (vertex_test _ _ sub ha hb (p := p) (q := q-#T)
        (by omega))).mono le_rfl (by omega)
    have tz' := Nat.mul_le_mul_left (k-1) tz
    by_cases cheap : #T ≤ (k-1)*t
    · have deg : D (dropSet G T) ≤ k := D_le _ _ fun v ↦
        (degree_mono (inside_le G _) v).trans ((G.degree_le_maxDegree v).trans hd)
      have aux := ih (z-t) (by omega) _ _ sub deg (q := q-#T)
        (by rw [Nat.mul_sub]; omega) (by omega)
      exact (Rates.restoreSet G T aux).mono le_rfl (by omega)
    obtain ⟨id,sep⟩ := split_inside G C (closed (by omega))
    let r := (k-1)*t
    have big : 3*t ≤ (k-1)*t := Nat.mul_le_mul_right t (by omega)
    have cap := cap_vertices (inside G C) C (fun _ _ e ↦ e.2.1) hb (p := r) (by
      have m := Nat.mul_le_mul_right (r+1) (show 2 ≤ b+1 by omega)
      unfold r at *
      omega)
    have rest : ∀ u v, (dropSet G C).Adj u v → u ∈ A \ C := fun _ _ h ↦
      mem_sdiff.mpr ⟨hs _ _ (drop_adj.mp h).1,(drop_adj.mp h).2.1⟩
    have deg : D (dropSet G C) ≤ k := D_le _ _ fun v ↦
      (degree_mono (inside_le G _) v).trans ((G.degree_le_maxDegree v).trans hd)
    have aux := ih (z-t) (by omega) _ _ rest deg (q := q-r)
      (by rw [Nat.mul_sub]; unfold r; omega) (by unfold r; omega)
    have res := aux.join (blue cap ha) ha hb (.inr sep)
    rw [id] at res
    exact res.mono (by omega) (by unfold r; omega)

lemma cover_rank (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (hk : 4 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (fail : ¬Ach G a b p q) :
    (k-1)*((a+1)*(p+1)+q)+q ≤ (k-1)*(#A+1) := by
  have le : (a+1)*(p+1)+q ≤ #A := le_of_not_gt fun h ↦ fail (vertex_test _ _ hs ha hb h)
  by_contra! h
  apply fail
  apply cover_bonus G A hs hd hk ha hb (#A+1-((a+1)*(p+1)+q)) _ (by omega)
  have : (k-1)*((a+1)*(p+1)+q) ≤ (k-1)*(#A+1) :=
    Nat.mul_le_mul_left (k-1) (le.trans (Nat.le_succ _))
  rw [Nat.mul_sub]
  omega

/- A matching can have extra edges between its endpoints. We maintain a
degree bound on those edges. The same payments both protect the bound
when we extend the matching and give the final two-coloring. -/
lemma nbr_inter (H : SimpleGraph V) (X : Finset V) (x : V) :
    nbr H X x = #(H.neighborFinset x ∩ X) := by
  rw [nbr_card]
  congr 1
  ext y
  simp only [mem_filter,mem_inter,mem_neighborFinset,and_comm]

lemma guard_cost (b c u l : ℕ) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (h : l < b+c) (hu : u ≤ l) : u+b*(l-u+1-b) ≤ b*c := by
  by_cases e : l-u+1 ≤ b
  · rw [Nat.sub_eq_zero_of_le e,mul_zero]
    have z := Nat.mul_le_mul_left b (Nat.sub_add_cancel hc).le
    rw [Nat.mul_add, Nat.mul_one] at z
    have := Nat.le_mul_of_pos_left (c-1) (by omega : 0 < b)
    omega
  have h' := Nat.mul_le_mul_left b (show u+(l-u+1-b) ≤ c by omega)
  rw [Nat.mul_add] at h'
  have := Nat.le_mul_of_pos_left u (by omega : 0 < b)
  omega

set_option maxHeartbeats 600000 in
lemma guard_set (H : SimpleGraph V) (A X : Finset V) (b : ℕ) (c : V → ℕ)
    (hs : ∀ x y, H.Adj x y → x ∈ A) (hb : 2 ≤ b)
    (h : ∀ x ∈ X, 1 ≤ c x ∧ H.degree x < b+c x ∧ nbr H X x < b) :
    ∃ T ⊆ A \ X, #T ≤ ∑ x ∈ X, c x ∧
      (∀ x ∈ X, #(H.neighborFinset x \ T) < b) ∧
      (∀ x ∉ X, x ∉ T → nbr H X x < b) := by
  let U := (A \ X).filter fun y ↦ b ≤ nbr H X y
  have pick (x : V) (hx : x ∈ X) :
      ∃ S ⊆ A \ X, nbr H U x + b*#S ≤ b*c x ∧
        #(H.neighborFinset x \ (U ∪ S)) < b := by
    let N := H.neighborFinset x \ U
    obtain ⟨pos,deg,small⟩ := h x hx
    have sz : #N = H.degree x - nbr H U x := by
      unfold N
      rw [card_sdiff,
        card_neighborFinset_eq_degree,nbr_inter,inter_comm U]
    have m : #(N ∩ X) < b := by
      rw [nbr_inter] at small
      exact lt_of_le_of_lt (card_le_card (inter_subset_inter sdiff_subset (Subset.refl X))) small
    obtain ⟨S,_,sub,eq⟩ := exists_subsuperset_card_eq (empty_subset (N \ X))
      (Nat.zero_le (#N+1-b)) (by rw [card_sdiff (t := N) (s := X),inter_comm X]; omega)
    refine ⟨S,fun y hy ↦ ?_,?_,?_⟩
    · obtain ⟨ny,nx⟩ := mem_sdiff.mp (sub hy)
      exact mem_sdiff.mpr ⟨hs _ _ ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp ny).1).symm,nx⟩
    · have v := nbr_add H U x
      rw [eq,sz]
      exact guard_cost _ _ _ _ hb pos deg (by omega)
    have e : H.neighborFinset x \ (U ∪ S) = N \ S := by
      ext; simp only [N,mem_sdiff,mem_union]; tauto
    rw [e,card_sdiff_of_subset (sub.trans sdiff_subset),eq]
    omega
  choose! S sub charge left using pick
  let T := U ∪ X.biUnion S
  have su : U ⊆ A \ X := filter_subset _ _
  refine ⟨T,union_subset su (biUnion_subset.mpr sub),?_,?_,?_⟩
  · have hit : b * #U ≤ ∑ x ∈ X, nbr H U x := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      apply le_trans (sum_le_sum (s := U) (fun y hy ↦ (mem_filter.mp hy).2))
      unfold nbr
      rw [sum_comm]
      exact le_of_eq (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [wt,adj_comm])
    have z := sum_le_sum charge
    rw [sum_add_distrib,← mul_sum,← mul_sum] at z
    have l := (card_union_le U (X.biUnion S)).trans (Nat.add_le_add_left card_biUnion_le _)
    have r := Nat.mul_le_mul_left b l
    rw [Nat.mul_add] at r
    exact Nat.le_of_mul_le_mul_left (r.trans ((Nat.add_le_add_right hit _).trans z)) (by omega)
  · intro x hx
    apply lt_of_le_of_lt _ (left x hx)
    apply card_le_card
    intro y hy
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨m,fun e ↦ n ((union_subset_union (Subset.refl U)
      (subset_biUnion_of_mem S hx)) e)⟩
  intro x nx nt
  by_contra! bad
  have ax : x ∈ A := by
    rw [nbr_card] at bad
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < b) bad)
    exact hs _ _ (mem_filter.mp hy).2
  exact nt (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ax,nx⟩,bad⟩))

def loose (G J : SimpleGraph V) := G \ J

structure Shield (G : SimpleGraph V) (A X : Finset V) (J : SimpleGraph V) (b : ℕ) : Prop where
  sub : X ⊆ A
  le : J ≤ G
  site : ∀ x y, J.Adj x y → x ∈ X
  thin : Thin J
  safe : ∀ x ∈ X, nbr (loose G J) X x < b

variable {A X : Finset V} {J : SimpleGraph V}

set_option maxHeartbeats 800000 in
lemma Shield.finish (s : Shield G A X J b) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (room : q+#X ≤ #A)
    (small : #A < (a+1)*(p+1)+q+#X) (T : Finset V) (sub : T ⊆ A \ X) (l : #T ≤ q)
    (left : ∀ x ∈ X, #((loose G J).neighborFinset x \ T) < b)
    (right : ∀ x ∉ X, x ∉ T → nbr (loose G J) X x < b) : Ach G a b p q := by
  obtain ⟨W,tw,wa,sz⟩ := exists_subsuperset_card_eq sub l
    (by rw [card_sdiff_of_subset s.sub]; omega)
  let H := dropSet G W
  have ml : J ≤ H := fun _ _ e ↦ drop_adj.mpr ⟨s.le e,
    fun h ↦ (mem_sdiff.mp (wa h)).2 (s.site _ _ e),
    fun h ↦ (mem_sdiff.mp (wa h)).2 (s.site _ _ e.symm)⟩
  have red₁ : Cap (dropSet H X) a p := by
    refine cap_vertices _ ((A \ X) \ W) ?_ (by omega) ?_
    · intro x y e
      obtain ⟨g,n,_⟩ := drop_adj.mp e
      obtain ⟨f,u,_⟩ := drop_adj.mp g
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs _ _ f,n⟩,u⟩
    rw [card_sdiff_of_subset wa,card_sdiff_of_subset s.sub]
    omega
  have red₂ : Cap J a 0 := by
    apply cap_zero
    apply lt_of_lt_of_le _ ha
    apply Nat.lt_succ_of_le
    apply D_le
    intro x
    rw [← card_neighborFinset_eq_degree]
    exact card_le_one.mpr fun _ hy _ hz ↦ s.thin ((mem_neighborFinset _ _ _).mp hy)
      ((mem_neighborFinset _ _ _).mp hz)
  let R := dropSet H X ⊔ J
  have red : Cap R a p := red₁.join red₂ (by omega)
    (.inr fun _ _ _ e f ↦ (drop_adj.mp e).2.1 (s.site _ _ f))
  have blue : D (loose H R) ≤ b-1 := by
    apply D_le
    intro x
    rw [← card_neighborFinset_eq_degree]
    by_cases hx : x ∈ X
    · apply le_trans _ (Nat.le_sub_one_of_lt (left x hx))
      apply card_le_card
      intro y hy
      have e := (mem_neighborFinset _ _ _).mp hy
      obtain ⟨g,_,n⟩ := drop_adj.mp e.1
      exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨g,fun f ↦ e.2 (.inr f)⟩,
        fun h ↦ n (tw h)⟩
    by_cases ht : x ∈ T
    · rw [show (loose H R).neighborFinset x = ∅ from eq_empty_iff_forall_notMem.mpr
        fun _ hy ↦ (drop_adj.mp ((mem_neighborFinset _ _ _).mp hy).1).2.1 (tw ht),card_empty]
      exact Nat.zero_le _
    have r := right x hx ht
    rw [nbr_card] at r
    apply le_trans _ (Nat.le_sub_one_of_lt r)
    apply card_le_card
    intro y hy
    have e := (mem_neighborFinset _ _ _).mp hy
    exact mem_filter.mpr ⟨by_contra fun n ↦ e.2 (.inl (drop_adj.mpr ⟨e.1,hx,n⟩)),
      (drop_adj.mp e.1).1,fun f ↦ e.2 (.inr f)⟩
  have doneH : Ach H a b p 0 := ⟨R,sup_le (inside_le _ _) ml,red,cap_zero (show D (loose H R) < b by omega)⟩
  exact (Rates.restoreSet G W doneH).mono le_rfl (by omega)

set_option maxHeartbeats 800000 in
lemma Shield.paint (s : Shield G A X J b) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (c : V → ℕ) (price : ∀ x ∈ X, 1 ≤ c x ∧ (loose G J).degree x < b+c x)
    (cost : ∑ x ∈ X, c x ≤ q) (room : q+#X ≤ #A)
    (small : #A < (a+1)*(p+1)+q+#X) : Ach G a b p q := by
  obtain ⟨T,sub,l,left,right⟩ := guard_set (loose G J) A X b c (fun _ _ e ↦ hs _ _ e.1) hb
    (fun x hx ↦ ⟨(price x hx).1,(price x hx).2,s.safe x hx⟩)
  exact s.finish hs ha hb room small T sub (l.trans cost) left right

lemma edge_away (G : SimpleGraph V) (Z : Finset V) (hd : D G ≤ k)
    (big : k*#Z < E G) : ∃ x y, G.Adj x y ∧ x ∉ Z ∧ y ∉ Z := by
  induction Z using Finset.induction_on generalizing G with
  | empty =>
    by_contra! h
    have z : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Set.notMem_empty,iff_false,mem_edgeSet]
        exact fun g ↦ notMem_empty _ (h x y g (notMem_empty _))
    rw [E,z,Set.ncard_empty] at big
    omega
  | @insert x Z hx ih =>
    rw [card_insert_of_notMem hx,Nat.mul_succ] at big
    have d : D (G.deleteIncidenceSet x) ≤ k := D_le _ _ fun y ↦
      (degree_mono (G.deleteIncidenceSet_le x) y).trans ((G.degree_le_maxDegree y).trans hd)
    have := E_del G x
    have := (G.degree_le_maxDegree x).trans hd
    obtain ⟨u,v,e,nu,nv⟩ := ih _ d (by omega)
    obtain ⟨g,m,n⟩ := deleteIncidenceSet_adj.mp e
    exact ⟨u,v,g,fun h ↦ (mem_insert.mp h).elim m nu,fun h ↦ (mem_insert.mp h).elim n nv⟩

lemma Shield.price (s : Shield G A X J b) (hd : D G ≤ k) {x : V}
    (h : ∃ y, J.Adj x y) : (loose G J).degree x < k := by
  obtain ⟨y,e⟩ := h
  have sub : (loose G J).neighborFinset x ⊆ (G.neighborFinset x).erase y := by
    intro z hz
    have g := (mem_neighborFinset _ _ _).mp hz
    exact mem_erase.mpr ⟨fun a ↦ g.2 (a.symm ▸ e),(mem_neighborFinset _ _ _).mpr g.1⟩
  have r := card_le_card sub
  have m := (mem_neighborFinset _ _ _).mpr (s.le e)
  have v := card_pos.mpr (show (G.neighborFinset x).Nonempty from ⟨y,m⟩)
  rw [card_neighborFinset_eq_degree,card_erase_of_mem m,card_neighborFinset_eq_degree] at r
  rw [card_neighborFinset_eq_degree] at v
  have := (G.degree_le_maxDegree x).trans hd
  omega

set_option maxHeartbeats 800000 in
lemma Shield.extend (s : Shield G A X J b) (T Y : Finset V) (sub : T ⊆ A \ X)
    (left : ∀ x ∈ X, #((loose G J).neighborFinset x \ T) < b)
    (right : ∀ x ∉ X, x ∉ T → nbr (loose G J) X x < b)
    (ya : Y ⊆ A) (small : #Y ≤ 2) (out : ∀ x ∈ Y, x ∉ X ∪ T) :
    Shield G A (X ∪ Y) (J ⊔ inside G Y) b := by
  have dis (x) (hx : x ∈ Y) : x ∉ X := fun e ↦ out x hx (mem_union_left _ e)
  refine ⟨union_subset s.sub ya,sup_le s.le (inside_le _ _),
    fun _ _ e ↦ e.elim (fun g ↦ mem_union_left _ (s.site _ _ g))
      (fun g ↦ mem_union_right _ g.2.1),?_,?_⟩
  · intro x y z e f
    rcases e with e|e <;> rcases f with f|f
    · exact s.thin e f
    · exact (dis x f.2.1 (s.site _ _ e)).elim
    · exact (dis x e.2.1 (s.site _ _ f)).elim
    have h : #(Y.erase x) ≤ 1 := by rw [card_erase_of_mem e.2.1]; omega
    exact card_le_one.mp h y (mem_erase.mpr ⟨e.1.ne.symm,e.2.2⟩) z
      (mem_erase.mpr ⟨f.1.ne.symm,f.2.2⟩)
  intro x hx
  rw [nbr_card]
  rcases mem_union.mp hx with m|m
  · apply lt_of_le_of_lt _ (left x m)
    apply card_le_card
    intro y hy
    obtain ⟨l,g⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨g.1,fun e ↦ g.2 (.inl e)⟩,?_⟩
    intro t
    rcases mem_union.mp l with n|n
    · exact (mem_sdiff.mp (sub t)).2 n
    exact out y n (mem_union_right _ t)
  have r := right x (dis x m) (fun t ↦ out x m (mem_union_right _ t))
  rw [nbr_card] at r
  apply lt_of_le_of_lt _ r
  apply card_le_card
  intro y hy
  obtain ⟨l,g⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_union.mp l).resolve_right (fun n ↦ g.2 (.inr ⟨g.1,m,n⟩)),
    g.1,fun f ↦ g.2 (.inl f)⟩

set_option maxHeartbeats 800000 in
lemma grow_pairs (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (hb : 2 ≤ b) {c : ℕ} (hc : 1 ≤ c) (bc : k = b+c)
    (t : ℕ) (big : k*(2*t+c*(2*t)) ≤ E G) :
    ∃ X J, Shield G A X J b ∧ #X = 2*t ∧ ∀ x ∈ X, ∃ y, J.Adj x y := by
  induction t with
  | zero =>
    refine ⟨∅,⊥,⟨empty_subset _,bot_le,?_,?_,?_⟩,by simp,?_⟩
    · intro x y e; exact e.elim
    · intro x y z e; exact e.elim
    · intro x h; exact (notMem_empty _ h).elim
    intro x h; exact (notMem_empty _ h).elim
  | succ t ih =>
    have inc : k*(2*t+c*(2*t)) < E G := by
      apply lt_of_lt_of_le _ big
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      rw [Nat.mul_succ,Nat.mul_add]
      omega
    obtain ⟨X,J,s,sz,full⟩ := ih inc.le
    obtain ⟨T,sub,l,left,right⟩ := guard_set (loose G J) A X b (fun _ ↦ c)
      (fun _ _ e ↦ hs _ _ e.1) hb (fun x hx ↦ ⟨hc,(s.price hd (full x hx)).trans_le bc.le,s.safe x hx⟩)
    rw [sum_const,smul_eq_mul,mul_comm,sz] at l
    have g := card_union_le X T
    obtain ⟨x,y,e,nx,ny⟩ := edge_away G (X ∪ T) hd
      (lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega : #(X ∪ T) ≤ 2*t+c*(2*t))) inc)
    have sx : x ∉ X := fun h ↦ nx (mem_union_left _ h)
    have sy : y ∉ X := fun h ↦ ny (mem_union_left _ h)
    have out : ∀ u ∈ ({x,y} : Finset V), u ∉ X ∪ T := by
      intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact nx
      rwa [mem_singleton.mp h]
    refine ⟨_,_,s.extend T {x,y} sub left right
      (insert_subset (hs _ _ e) (singleton_subset_iff.mpr (hs _ _ e.symm)))
      (by rw [card_pair e.ne]) out,?_,?_⟩
    · rw [union_insert,union_singleton,card_insert_of_notMem (by simp [e.ne,sx]),
        card_insert_of_notMem sy,sz]
      omega
    intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨v,g⟩ := full _ h
      exact ⟨v,.inl g⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨y,.inr ⟨e,by simp,by simp⟩⟩
    rw [mem_singleton.mp h]
    exact ⟨x,.inr ⟨e.symm,by simp,by simp⟩⟩

set_option maxHeartbeats 800000 in
lemma matching_gain (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℕ} (hc : 1 ≤ c) (bc : k = b+c)
    (t : ℕ) (big : k*(t+c*t) < E G) (room : q+t ≤ #A) (pay : c*t+t%2 ≤ q)
    (fail : ¬Ach G a b p q) : (a+1)*(p+1)+q+t ≤ #A := by
  have le : 2*(t/2) ≤ t := by omega
  have v := Nat.mul_le_mul_left c le
  obtain ⟨X,J,s,sz,full⟩ := grow_pairs G A hs hd hb hc bc (t/2)
    ((Nat.mul_le_mul_left k (Nat.add_le_add le v)).trans big.le)
  have price (x) (hx : x ∈ X) : (loose G J).degree x < b+c :=
    (s.price hd (full x hx)).trans_le bc.le
  by_contra! lt
  apply fail
  by_cases eq : #X = t
  · exact s.paint hs ha hb (fun _ ↦ c) (fun x h ↦ ⟨hc,price x h⟩)
      (by rw [sum_const,smul_eq_mul,mul_comm,eq]; omega) (by omega) (by omega)
  obtain ⟨T,sub,l,left,right⟩ := guard_set (loose G J) A X b (fun _ ↦ c)
    (fun _ _ e ↦ hs _ _ e.1) hb (fun x hx ↦ ⟨hc,price x hx,s.safe x hx⟩)
  rw [sum_const,smul_eq_mul,mul_comm,sz] at l
  have g := card_union_le X T
  obtain ⟨x,y,e,nx,_⟩ := edge_away G (X ∪ T) hd
    (lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega : #(X ∪ T) ≤ t+c*t)) big)
  have sx : x ∉ X := fun h ↦ nx (mem_union_left _ h)
  have w := s.extend T {x} sub left right (singleton_subset_iff.mpr (hs _ _ e))
    (by simp) (fun u h ↦ (mem_singleton.mp h).symm ▸ nx)
  rw [union_singleton] at w
  have id : #X+1 = t := by omega
  apply w.paint hs ha hb (fun u ↦ if u = x then c+1 else c)
  · intro u hu
    have m : loose G (J ⊔ inside G {x}) ≤ loose G J := fun _ _ h ↦ ⟨h.1,fun f ↦ h.2 (.inl f)⟩
    split
    next h =>
      have d := (degree_mono (show loose G (J ⊔ inside G {x}) ≤ G from
        fun _ _ h ↦ h.1) u).trans ((G.degree_le_maxDegree u).trans hd)
      omega
    next h => exact ⟨hc,lt_of_le_of_lt (degree_mono m u) (price u ((mem_insert.mp hu).resolve_left h))⟩
  · rw [sum_insert sx,if_pos rfl,sum_congr rfl (g := fun _ ↦ c) (fun u hu ↦
        if_neg (show u ≠ x from fun a ↦ sx (a ▸ hu))),sum_const,smul_eq_mul,mul_comm]
    have z := congrArg (c * ·) id
    rw [Nat.mul_succ] at z
    omega
  · rw [card_insert_of_notMem sx,id]; exact room
  rw [card_insert_of_notMem sx,id]; exact lt

/- Two matching estimates for the narrow high splits. -/
lemma pair_gain (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (hk : 4 ≤ k) (hi : k ≤ 12) (j : ℕ) (hj : j < k)
    (vol : 2*E G+j = k*#A) (fail : ¬Ach G 2 (k-1) p q) :
    3*(p+1)+q+2*(q/2) ≤ #A := by
  have n : k*(q+1)+p ≤ #A := by
    by_contra! z
    apply fail
    exact (vertex_test G A hs (by omega : 1 ≤ k-1) (by decide : 1 ≤ 2)
      (p := q) (q := p) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])).swap
  apply matching_gain G A hs hd (by decide : 2 ≤ 2) (by omega) (by decide : 1 ≤ 1) (by omega) (2*(q/2))
    _ _ (by omega) fail
  · interval_cases k <;> omega
  have := Nat.mul_le_mul_right (q+1) hk
  omega

lemma four_gain (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ 4) (j : ℕ) (hj : j < 4) (vol : 2*E G+j = 4*#A)
    (fail : ¬Ach G 2 2 p q) : 3*(p+1)+q+12*q/25 ≤ #A := by
  have n : 3*(q+1)+p ≤ #A := by
    by_contra! z
    exact fail (vertex_test G A hs (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      (p := q) (q := p) z).swap
  apply matching_gain G A hs hd (by decide : 2 ≤ 2) (by decide) (by decide : 1 ≤ 2) rfl (12*q/25)
    (by omega) (by omega) _ fail
  by_cases h : q = 0
  · subst q; decide
  omega

set_option maxHeartbeats 1800000 in
lemma remaining_pairs (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (_odd : Odd #A) (lo : 4 ≤ k)
    (j : ℕ) (hj : j < k) (vol : 2*E G+j = k*#A)
    (h : d = 1 ∧ k ≤ 12 ∨ d = 2 ∧ k ≤ 5) :
    max (P G d) (#A/2) + P G (k+1-d) ≤ #A := by
  apply no_clash G A hs hd (by omega) (by omega)
  rintro ⟨a,b,i,r,u,v,ha,ab,e,f,g,c⟩
  have low₁ := cover_rank G A hs hd lo le_rfl (by omega) f
  have low₂ := cover_rank G A hs hd lo (by omega : 1 ≤ d) le_rfl
    (p := r) (q := i) (fun y ↦ f y.swap)
  rcases h with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · by_cases two : a = 2
    · subst a
      have eb : b = k-1 := by omega
      subst b
      have high₁ := pair_gain G A hs hd lo hi j hj vol g
      have high₂ := cover_rank G A hs hd lo (by omega : 1 ≤ k-1) (by decide : 1 ≤ 2)
        (p := v) (q := u) (fun y ↦ g y.swap)
      interval_cases k <;> omega
    by_cases small : k ≤ 6
    · have high₁ := cover_rank G A hs hd lo (by omega) (by omega) g
      have high₂ := cover_rank G A hs hd lo (by omega : 1 ≤ b) (by omega : 1 ≤ a)
        (p := v) (q := u) (fun y ↦ g y.swap)
      rcases (show a = 3 ∧ (k = 5 ∧ b = 3 ∨ k = 6 ∧ b = 4) by omega) with
        ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> omega
    have prod : 3*(k+1)-9 ≤ a*b := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a by omega)
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b by omega)
      rw [show k+1 = a+b by omega,hx,hy]
      have h' : 3*(3+x+(3+y))-9+9 = 3*(3+x+(3+y)) := by omega
      nlinarith only [h',Nat.zero_le (x*y)]
    have rank := vertex_rank G A hs (by omega) (by omega) g
    have est := (Nat.add_le_add (Nat.mul_le_mul_right (u+v+1)
      (show 4*(k+1)-9 ≤ a*b+a+b by omega)) prod).trans rank
    rw [show a+b = k+1 by omega] at est
    have big : 7 ≤ k := by omega
    interval_cases k <;> omega
  rcases (show k = 4 ∧ a = 2 ∧ b = 2 ∨ k = 5 ∧ a = 2 ∧ b = 3 by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have high₁ := four_gain G A hs hd j hj vol g
    have high₂ := four_gain G A hs hd j hj vol (p := v) (q := u) (fun y ↦ g y.swap)
    omega
  have high₁ := cover_rank G A hs hd lo (by decide) (by decide) g
  have high₂ := cover_rank G A hs hd lo (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
    (p := v) (q := u) (fun y ↦ g y.swap)
  omega

/- Greedy domination. A is the pool of available vertices, X the set of
unhit targets. The two coefficients charge these sets separately. -/
def Fee (N : V → Finset V) (a b : ℕ) :=
  ∀ A X : Finset V, (∀ x ∈ X, x ∈ N x ∧ N x ⊆ A ∧ 7 ≤ #(N x)) →
    ∃ T : Finset V, 1000*#T ≤ a*#A+b*#X ∧ ∀ x ∈ X, ∃ y ∈ T, y ∈ N x

omit [Fintype V] in
lemma Fee.step {N : V → Finset V} {i u v : ℕ} (h : Fee N a b)
    (pay : 1000 ≤ u+v*i)
    (switch : ∀ n r : ℕ, 7*r ≤ (i-1)*n → a*n+b*r ≤ u*n+v*r) : Fee N u v := by
  intro A X ok
  induction A using Finset.strongInductionOn generalizing X with
  | _ A ih =>
    let C := fun y ↦ X.filter fun x ↦ y ∈ N x
    by_cases hit : ∃ y ∈ A, i ≤ #(C y)
    · obtain ⟨y,hy,g⟩ := hit
      have rest (x) (hx : x ∈ X \ C y) : x ∈ N x ∧ N x ⊆ A.erase y ∧ 7 ≤ #(N x) := by
        obtain ⟨m,n⟩ := mem_sdiff.mp hx
        obtain ⟨f,s,l⟩ := ok x m
        exact ⟨f,fun z hz ↦ mem_erase.mpr ⟨fun e ↦ n (mem_filter.mpr ⟨m,e ▸ hz⟩),s hz⟩,l⟩
      obtain ⟨T,c,t⟩ := ih _ (erase_ssubset hy) _ rest
      refine ⟨insert y T,?_,?_⟩
      · have e := congrArg (v * ·) (card_sdiff_add_card_eq_card (show C y ⊆ X from filter_subset _ _))
        rw [Nat.mul_add] at e
        have f : #(A.erase y)+1 = #A := by
          rw [card_erase_of_mem hy]
          have := card_pos.mpr (show A.Nonempty from ⟨y,hy⟩)
          omega
        have d := congrArg (u * ·) f
        rw [Nat.mul_succ] at d
        have := Nat.mul_le_mul_left v g
        have := card_insert_le y T
        omega
      intro x hx
      by_cases m : x ∈ C y
      · exact ⟨y,mem_insert_self _ _,(mem_filter.mp m).2⟩
      obtain ⟨z,hz,nz⟩ := t x (mem_sdiff.mpr ⟨hx,m⟩)
      exact ⟨z,mem_insert_of_mem hz,nz⟩
    obtain ⟨T,c,t⟩ := h A X ok
    refine ⟨T,c.trans (switch _ _ ?_),t⟩
    push Not at hit
    calc
      _ = ∑ _x ∈ X, 7 := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, ∑ y ∈ A, if y ∈ N x then 1 else 0 := by
        apply sum_le_sum
        intro x hx
        have e : (A.filter fun y ↦ y ∈ N x) = N x := by
          ext y
          exact mem_filter.trans ⟨And.right,fun l ↦ ⟨(ok x hx).2.1 l,l⟩⟩
        rw [← sum_filter,e]
        simpa using (ok x hx).2.2
      _ = ∑ y ∈ A, #(C y) := by rw [sum_comm]; simp [C]
      _ ≤ ∑ _y ∈ A, (i-1) := sum_le_sum fun y hy ↦ Nat.le_sub_one_of_lt (hit y hy)
      _ = _ := by simp [mul_comm]

omit [Fintype V] in
lemma seven_fee (N : V → Finset V) : Fee N 231 110 := by
  have a : Fee N 0 1000 := fun _ X h ↦
    ⟨X,by simp,fun x hx ↦ ⟨x,hx,(h x hx).1⟩⟩
  have b : Fee N 78 461 := a.step (i := 2) (by decide) (by intro n r h; omega)
  have c : Fee N 127 291 := b.step (i := 3) (by decide) (by intro n r h; omega)
  have d : Fee N 162 210 := c.step (i := 4) (by decide) (by intro n r h; omega)
  have e : Fee N 190 162 := d.step (i := 5) (by decide) (by intro n r h; omega)
  have f : Fee N 212 132 := e.step (i := 6) (by decide) (by intro n r h; omega)
  exact f.step (i := 7) (by decide) (by intro n r h; omega)

lemma dom_six (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (hk : 6 ≤ k) : Deletes G k (341*#A/1000) := by
  let N := fun x ↦ insert x (G.neighborFinset x)
  let X := A.filter fun x ↦ G.degree x = k
  have sub : X ⊆ A := filter_subset _ _
  have ok (x) (hx : x ∈ X) : x ∈ N x ∧ N x ⊆ A ∧ 7 ≤ #(N x) := by
    refine ⟨mem_insert_self _ _,insert_subset (sub hx)
      (fun _ m ↦ hs _ _ ((mem_neighborFinset _ _ _).mp m).symm),?_⟩
    unfold N
    rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,(mem_filter.mp hx).2]
    omega
  obtain ⟨T,c,t⟩ := seven_fee N A X ok
  have := card_le_card sub
  refine ⟨T,by omega,?_⟩
  suffices D (dropSet G T) ≤ k-1 by omega
  apply D_le
  intro x
  by_contra! high
  have l := degree_mono (inside_le G Tᶜ) x
  change (dropSet G T).degree x ≤ G.degree x at l
  have := (G.degree_le_maxDegree x).trans hd
  obtain ⟨y,e⟩ := degree_adj (lt_of_le_of_lt (Nat.zero_le _) high)
  obtain ⟨z,hz,m⟩ := t x (mem_filter.mpr ⟨hs _ _ (drop_adj.mp e).1,by omega⟩)
  rcases mem_insert.mp m with rfl|m
  · exact (drop_adj.mp e).2.1 hz
  have u : (dropSet G T).neighborFinset x ⊆ (G.neighborFinset x).erase z := by
    intro w hw
    obtain ⟨g,_,n⟩ := drop_adj.mp ((mem_neighborFinset _ _ _).mp hw)
    exact mem_erase.mpr ⟨fun f ↦ n (f.symm ▸ hz),(mem_neighborFinset _ _ _).mpr g⟩
  have r := card_le_card u
  rw [card_erase_of_mem m,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at r
  omega

def domFour (n : ℕ) := if n = 11 then 3 else if n = 21 then 7 else 50*n/131

/- Equal charge at the two ends forces one of three small budgets.
In the first case the missing unit in the matching gain forces odd q. -/
def Tight (k n p q : ℕ) :=
  (q = 1 ∧ n = 3*k-1 ∧ p = k-2) ∨
  (q = 1 ∧ n = 3*k+1 ∧ p = k-1) ∨
  (q = 3 ∧ n = 6*k-1 ∧ p = 2*k-3)

lemma reverse_gain (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (h : k = 4 ∨ k = 6 ∨ k = 8) (vol : 2*E G = k*#A)
    (fail : ¬Ach G 2 (k-1) p q) (t : ℕ) (pay : (k-2)*t+t%2 ≤ p) :
    k*(q+1)+p+t ≤ #A := by
  have n : 3*(p+1)+q ≤ #A := le_of_not_gt fun v ↦
    fail (vertex_test G A hs (by decide) (by omega) v)
  have r := matching_gain G A hs hd (by omega : 2 ≤ k-1) (by decide : 2 ≤ 2)
    (by omega : 1 ≤ k-2) (by omega) t (by rcases h with rfl|rfl|rfl <;> omega)
    (by rcases h with rfl|rfl|rfl <;> omega) pay (p := q) (fun v ↦ fail v.swap)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at r

set_option maxHeartbeats 1800000 in
lemma tight_cases {i j n : ℕ} (h : k = 4 ∨ k = 6 ∨ k = 8) (odd : Odd n)
    (eq : n ≤ i+j+p+q+2) (g : 3*(p+1)+q+2*(q/2) ≤ n)
    (x : (k-1)*(2*(i+1)+j)+j ≤ (k-1)*(n+1))
    (y : (k-1)*(2*(j+1)+i)+i ≤ (k-1)*(n+1))
    (rev : ∀ t, (k-2)*t+t%2 ≤ p → k*(q+1)+p+t ≤ n) : Tight k n p q := by
  obtain ⟨m,hm⟩ := odd
  have a := rev 0 (by simp)
  have b : 2*(k-2) ≤ p → k*(q+1)+p+2 ≤ n := fun z ↦ rev 2 (by omega)
  have c : 3*(k-2)+1 ≤ p → k*(q+1)+p+3 ≤ n := fun z ↦ rev 3 (by omega)
  unfold Tight
  by_cases w : n = 3*p+2*q+2
  · have r : q = 2*(q/2)+1 := by omega
    have order : p+q/2+1 ≤ i ∨ p+q/2+1 ≤ j := by omega
    have top : 2*p ≤ (k-2)*(q+1)+2 := by
      rcases h with rfl|rfl|rfl <;> rcases order with u|u <;> omega
    clear x y eq order g b rev
    have bound : q ≤ 3 := by rcases h with rfl|rfl|rfl <;> omega
    rcases (show q = 1 ∨ q = 3 by omega) with rfl|rfl
    · right; left; rcases h with rfl|rfl|rfl <;> omega
    right; right; rcases h with rfl|rfl|rfl <;> omega
  have r : n = 3*p+2*q+3 ∧ 2*p = (k-2)*(q+1) := by
    rcases h with rfl|rfl|rfl <;> omega
  have t : q ≤ 2 := by rcases h with rfl|rfl|rfl <;> omega
  left
  interval_cases q <;> rcases h with rfl|rfl|rfl <;> omega

/- After domination the only possible tie involves the split (2,k-1). -/
set_option maxHeartbeats 1200000 in
lemma regular_reduce (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (odd : Odd #A) (h : k = 4 ∨ k = 6 ∨ k = 8)
    (vol : 2*E G = k*#A)
    (four : k = 4 → Deletes G 4 (domFour #A))
    (special : ∀ p q, Tight k #A p q → Ach G 2 (k-1) p q) :
    max (P G 1) (#A/2) + P G k < #A := by
  obtain ⟨m,hm⟩ := odd
  have half : P G k ≤ #A/2 := high_half G A hs (by omega)
  by_cases l : P G 1 ≤ #A/2
  · omega
  obtain ⟨i,j,f,r⟩ := low_failure G A hs (by omega : #A/2 < P G 1)
  have lo : 4 ≤ k := by omega
  have x := cover_rank G A hs hd lo le_rfl le_rfl f
  have y := cover_rank G A hs hd lo le_rfl le_rfl
    (p := j) (q := i) (fun z ↦ f z.swap)
  have rank := vertex_rank G A hs le_rfl le_rfl f
  have dom : ∃ z, Deletes G k z ∧ P G 1 + z < #A := by
    rcases h with rfl|rfl|rfl
    · refine ⟨_,four rfl,?_⟩
      unfold domFour
      by_cases small : m ≤ 10
      · interval_cases m <;> split_ifs <;> omega
      split_ifs <;> omega
    · exact ⟨_,dom_six G A hs hd le_rfl,by omega⟩
    exact ⟨_,dom_six G A hs hd (by decide),by omega⟩
  obtain ⟨z,del,cost⟩ := dom
  have sorted (a b : ℕ) (s : Split k a b) (ab : a ≤ b) : Flex G a b (#A-P G 1-1) := by
    intro p q g
    by_cases e : a = 1
    · exact extreme_delete del s (.inl e) p q (by omega)
    obtain ⟨ha,hb,eq⟩ := s
    by_contra bad
    have v := cover_rank G A hs hd lo hb ha (p := q) (q := p) (fun t ↦ bad t.swap)
    by_cases two : a = 2
    · subst a
      have eb : b = k-1 := by omega
      subst b
      exact bad (special p q (tight_cases h ⟨m,hm⟩ (by omega)
        (pair_gain G A hs hd lo (by omega) 0 (by omega) vol bad) x y
        (reverse_gain G A hs hd h vol bad)))
    have u := cover_rank G A hs hd lo ha hb bad
    rcases (show k = 6 ∧ a = 3 ∧ b = 4 ∨ k = 8 ∧ a = 3 ∧ b = 6 ∨
        k = 8 ∧ a = 4 ∧ b = 5 by omega) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have bound : P G k ≤ #A-P G 1-1 := by
    apply Budget.le
    intro a b s
    rcases le_total a b with hl|hl
    · exact sorted _ _ s hl
    exact fun p q g ↦ (sorted b a ⟨s.2.1,s.1,(add_comm _ _).trans s.2.2⟩ hl q p (by omega)).swap
  omega


structure Uniform (G : SimpleGraph V) (A : Finset V) (k : ℕ) : Prop where
  site : ∀ x y, G.Adj x y → x ∈ A
  deg : ∀ x ∈ A, G.degree x = k

lemma uniform_of_volume (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (vol : 2*E G = k*#A) : Uniform G A k := by
  refine ⟨hs,fun x hx ↦ ?_⟩
  have eq : inside G A = G := by
    ext x y
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hs _ _ h,hs _ _ h.symm⟩⟩
  have t := volume G A
  rw [eq] at t
  have le (y : V) : G.degree y ≤ k := (G.degree_le_maxDegree y).trans hd
  have total : (∑ _x ∈ A, k) = k*#A := by simp [mul_comm]
  by_contra ne
  have := sum_lt_sum (s := A) (fun y _ ↦ le y) ⟨x,hx,lt_of_le_of_ne (le x) ne⟩
  omega

def ball (G : SimpleGraph V) (x : V) := insert x (G.neighborFinset x)

lemma ball_self (G : SimpleGraph V) (x : V) : x ∈ ball G x := mem_insert_self _ _

lemma ball_rev {x y : V} (h : x ∈ ball G y) : y ∈ ball G x := by
  simpa only [ball,mem_insert,mem_neighborFinset,eq_comm,adj_comm] using h

lemma Uniform.ball_sub (r : Uniform G A k) {x : V} (hx : x ∈ A) : ball G x ⊆ A :=
  insert_subset hx (fun _ h ↦ r.site _ _ ((mem_neighborFinset _ _ _).mp h).symm)

lemma Uniform.count (r : Uniform G A k) {x : V} (hx : x ∈ A) : #(ball G x) = k+1 := by
  rw [ball,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,r.deg x hx]

lemma ball_sum (G : SimpleGraph V) (B C : Finset V) :
    ∑ x ∈ B, #(ball G x ∩ C) = ∑ x ∈ C, #(ball G x ∩ B) := by
  have e (x : V) (T : Finset V) :
      #(ball G x ∩ T) = ∑ y ∈ T, if y ∈ ball G x then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,inter_comm]
    congr 1
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    if_congr ⟨ball_rev,ball_rev⟩ rfl rfl

def tint (i : ℕ) := if i = 0 then 0 else if i = 1 then 406 else
    if i = 2 then 510 else if i = 3 then 585 else 625

def delta (i : ℕ) := tint i - tint (i-1)

lemma tint_mono {i j : ℕ} (h : i ≤ j) : tint i ≤ tint j := by
  unfold tint
  split_ifs <;> omega

lemma tint_save {i j m : ℕ} (l : 1 ≤ m) (h : m ≤ 5) (e : i+j ≤ m) :
    tint i + delta m * j ≤ tint (i+j) := by
  have hi : i ≤ 5 := by omega
  have hj : j ≤ 5 := by omega
  have z : ∀ a b c : Fin 6, 1 ≤ c.val → a.val+b.val ≤ c.val →
      tint a.val + delta c.val * b.val ≤ tint (a.val+b.val) := by decide +kernel
  exact z ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨m,by omega⟩ l e

def paintWt (G : SimpleGraph V) (W : Finset V) (x : V) :=
  if x ∈ W then 1000 else tint #(ball G x ∩ W)

lemma tint_bill {m : ℕ} (l : 1 ≤ m) (h : m ≤ 5) :
    2624 + (if m = 5 then 36 else 0) ≤
      (1000-tint (m-2))*m + delta m*((5-m)*m) + tint (m-2) := by
  interval_cases m <;> decide

set_option maxHeartbeats 1500000 in
lemma Uniform.fade (r : Uniform G A 4) (W : Finset V) (sub : W ⊆ A) (ne : W.Nonempty) :
    ∃ y ∈ A, (W \ ball G y) ⊂ W ∧
      (∑ x ∈ A, paintWt G (W \ ball G y) x) + 2624 + (if W = A then 36 else 0) ≤
        ∑ x ∈ A, paintWt G W x := by
  let g := fun x ↦ #(ball G x ∩ W)
  obtain ⟨y,hy,opt⟩ := exists_max_image A (fun x ↦ 2*g x + if x ∈ W then 1 else 0)
    (ne.mono sub)
  let m := g y
  let L := ball G y ∩ W
  let Q := A \ insert y W
  let R := W \ ball G y
  have ml : #L = m := rfl
  have bound (x) (hx : x ∈ A) : g x ≤ m := by
    have := opt x hx
    unfold m
    split_ifs at this <;> omega
  have pos : 1 ≤ m := by
    obtain ⟨x,hx⟩ := ne
    exact le_trans (card_pos.mpr ⟨x,mem_inter.mpr ⟨ball_self G x,hx⟩⟩) (bound x (sub hx))
  have hi : m ≤ 5 := (card_le_card (inter_subset_left : L ⊆ ball G y)).trans (r.count hy).le
  have part (x : V) : #(ball G x ∩ R) + #(ball G x ∩ L) = g x := by
    unfold g
    have s : ball G x ∩ L ⊆ ball G x ∩ W := inter_subset_inter (Subset.refl _) inter_subset_right
    have eq : ball G x ∩ R = (ball G x ∩ W) \ (ball G x ∩ L) := by
      ext; simp only [R,L,mem_inter,mem_sdiff]; tauto
    rw [eq,card_sdiff_add_card_eq_card s]
  have old (x) (hx : x ∈ L) : 5-m ≤ #(ball G x ∩ Q) := by
    obtain ⟨xy,xw⟩ := mem_inter.mp hx
    have xa := sub xw
    have eq : ball G x ∩ Q = ball G x \ (ball G x ∩ insert y W) := by
      ext z
      simp only [Q,mem_inter,mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1,fun e ↦ h.2.2 e.2⟩,fun h ↦
        ⟨h.1,r.ball_sub xa h.1,fun e ↦ h.2 ⟨h.1,e⟩⟩⟩
    rw [eq,card_sdiff_of_subset inter_subset_left,r.count xa]
    apply Nat.sub_le_sub_left
    by_cases yw : y ∈ W
    · rw [insert_eq_of_mem yw]; exact bound x xa
    have o := opt x xa
    rw [if_pos xw,if_neg yw] at o
    have s : ball G x ∩ insert y W ⊆ insert y (ball G x ∩ W) := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_insert.mpr ((mem_insert.mp b).imp_right fun e ↦ mem_inter.mpr ⟨a,e⟩)
    exact (card_le_card s).trans ((card_insert_le _ _).trans (show g x+1 ≤ g y by omega))
  have edges : (5-m)*m ≤ ∑ x ∈ Q, #(ball G x ∩ L) := by
    rw [ball_sum]
    simpa only [sum_const,smul_eq_mul,ml,mul_comm] using sum_le_sum old
  let c := 1000-tint (m-2)
  have point (x) (hx : x ∈ A) :
      paintWt G R x + (if x ∈ L then c else 0) +
        (if x ∈ Q then delta m * #(ball G x ∩ L) else 0) +
        (if x = y then tint (m-2) else 0) ≤ paintWt G W x := by
    have v := part x
    have w := bound x hx
    by_cases e : x = y
    · subst x
      have empty : #(ball G y ∩ R) = 0 := by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        exact fun _ h ↦ (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp h).1
      have yn : y ∉ R := fun h ↦ (mem_sdiff.mp h).2 (ball_self G y)
      have no : y ∉ Q := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have yl : y ∈ L ↔ y ∈ W := by simp [L,ball_self]
      simp only [paintWt,if_neg yn,empty,yl,if_neg no,↓reduceIte,add_zero]
      change (tint 0 + (if y ∈ W then c else 0) + tint (m-2)) ≤
        if y ∈ W then 1000 else tint m
      have t : tint 0 = 0 := rfl
      have b : tint (m-2) ≤ 1000 := (tint_mono (show m-2 ≤ 5 by omega)).trans (by decide)
      have := tint_mono (show m-2 ≤ m by omega)
      unfold c
      split <;> omega
    rw [if_neg e,add_zero]
    by_cases xw : x ∈ W
    · have no : x ∉ Q := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_of_mem xw)
      rw [if_neg no,add_zero,paintWt,paintWt,if_pos xw]
      by_cases l : x ∈ L
      · have xy := (mem_inter.mp l).1
        have yw : y ∈ W ∨ g x < m := by
          have o := opt x hx
          rw [if_pos xw] at o
          unfold m
          by_cases h : y ∈ W
          · exact .inl h
          rw [if_neg h] at o
          exact .inr (by omega)
        have z : #(ball G x ∩ R) ≤ m-2 := by
          have a : x ∈ ball G x ∩ L := mem_inter.mpr ⟨ball_self G x,l⟩
          rcases yw with h|h
          · have b : y ∈ ball G x ∩ L := mem_inter.mpr ⟨ball_rev xy,mem_inter.mpr ⟨ball_self G y,h⟩⟩
            have u := card_le_card (show ({x,y} : Finset V) ⊆ ball G x ∩ L from
              insert_subset a (singleton_subset_iff.mpr b))
            rw [card_pair e] at u
            omega
          have := card_pos.mpr (show (ball G x ∩ L).Nonempty from ⟨x,a⟩)
          omega
        rw [if_neg (show x ∉ R from fun h ↦ (mem_sdiff.mp h).2 xy),if_pos l]
        have := tint_mono z
        have := tint_mono (show m-2 ≤ 5 by omega)
        have : tint 5 = 625 := rfl
        unfold c
        omega
      rw [if_neg l,if_pos (show x ∈ R from mem_sdiff.mpr ⟨xw,fun a ↦ l (mem_inter.mpr ⟨a,xw⟩)⟩),add_zero]
    have q : x ∈ Q := mem_sdiff.mpr ⟨hx,fun h ↦ (mem_insert.mp h).elim e xw⟩
    have n : x ∉ L := fun h ↦ xw (mem_inter.mp h).2
    have u : x ∉ R := fun h ↦ xw (mem_sdiff.mp h).1
    rw [if_neg n,if_pos q,paintWt,paintWt,if_neg u,if_neg xw,add_zero]
    have z := tint_save pos hi (v.le.trans w)
    rw [v] at z
    exact z
  have s := sum_le_sum point
  have ls : L ⊆ A := inter_subset_right.trans sub
  have qs : Q ⊆ A := sdiff_subset
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    show A.filter (· ∈ L) = L by ext x; rw [mem_filter]; exact ⟨And.right,fun h ↦ ⟨ls h,h⟩⟩,
    show A.filter (· ∈ Q) = Q by ext x; rw [mem_filter]; exact ⟨And.right,fun h ↦ ⟨qs h,h⟩⟩,
    sum_const,smul_eq_mul,ml,mul_comm m c,← mul_sum,sum_ite_eq',if_pos hy] at s
  have bill := tint_bill pos hi
  have pay := Nat.mul_le_mul_left (delta m) edges
  have more : (if W = A then 36 else 0) ≤ (if m = 5 then 36 else 0) := by
    split
    next he =>
      have eq : m = 5 := by
        change #(ball G y ∩ W) = 5
        rw [he,inter_eq_left.mpr (r.ball_sub hy),r.count hy]
      simp [eq]
    exact Nat.zero_le _
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #L by omega)
  refine ⟨y,hy,⟨sdiff_subset,fun z ↦ (mem_sdiff.mp (z (mem_inter.mp hx).2)).2 (mem_inter.mp hx).1⟩,?_⟩
  change (∑ x ∈ A, paintWt G R x) + _ + _ ≤ _
  unfold c at s
  omega

def Covered (G : SimpleGraph V) (W T : Finset V) := ∀ x ∈ W, ∃ y ∈ T, x ∈ ball G y

lemma Uniform.hit (r : Uniform G A 4) (W : Finset V) (sub : W ⊆ A) :
    ∃ T, Covered G W T ∧ 2624*#T + (if W = A ∧ W.Nonempty then 36 else 0) ≤
      ∑ x ∈ A, paintWt G W x := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases ne : W.Nonempty
    · obtain ⟨y,_,lt,c⟩ := r.fade W sub ne
      obtain ⟨T,t,b⟩ := ih _ lt (sdiff_subset.trans sub)
      refine ⟨insert y T,?_,?_⟩
      · intro x hx
        by_cases h : x ∈ ball G y
        · exact ⟨y,mem_insert_self _ _,h⟩
        obtain ⟨z,hz,e⟩ := t x (mem_sdiff.mpr ⟨hx,h⟩)
        exact ⟨z,mem_insert_of_mem hz,e⟩
      have := card_insert_le y T
      simp only [ne,and_true]
      omega
    exact ⟨∅,fun x hx ↦ (ne ⟨x,hx⟩).elim,by simp [ne]⟩

lemma covered_drop (hs : ∀ x y, G.Adj x y → x ∈ A) (hd : D G ≤ 4)
    {T : Finset V} (t : Covered G A T) (l : #T ≤ q) : Deletes G 4 q := by
  refine ⟨T,l,?_⟩
  suffices D (dropSet G T) ≤ 3 by omega
  apply D_le
  intro x
  by_contra! high
  obtain ⟨y,e⟩ := degree_adj (lt_of_le_of_lt (Nat.zero_le _) high)
  obtain ⟨z,hz,m⟩ := t x (hs _ _ (drop_adj.mp e).1)
  rcases mem_insert.mp (ball_rev m) with rfl|m
  · exact (drop_adj.mp e).2.1 hz
  have u : (dropSet G T).neighborFinset x ⊆ (G.neighborFinset x).erase z := by
    intro w hw
    obtain ⟨g,_,n⟩ := drop_adj.mp ((mem_neighborFinset _ _ _).mp hw)
    exact mem_erase.mpr ⟨fun f ↦ n (f.symm ▸ hz),(mem_neighborFinset _ _ _).mpr g⟩
  have v := card_le_card u
  rw [card_erase_of_mem m,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at v
  have := (G.degree_le_maxDegree x).trans hd
  omega

/- If no three balls cover eleven points then every pair of balls meets.
After choosing one ball all ten remaining gains must be exactly three. -/
set_option maxHeartbeats 1300000 in
lemma Uniform.eleven (r : Uniform G A 4) (sz : #A = 11) :
    ∃ T, Covered G A T ∧ #T ≤ 3 := by
  by_contra! bad
  have finish (x y z : V) (h : ∀ w ∈ A, w ∈ ball G x ∨ w ∈ ball G y ∨ w ∈ ball G z) :
      False := by
    have a := bad {x,y,z} (by
      intro w hw
      rcases h w hw with e|e|e
      · exact ⟨x,by simp,e⟩
      · exact ⟨y,by simp,e⟩
      exact ⟨z,by simp,e⟩)
    have := card_insert_le x ({y,z} : Finset V)
    have := card_insert_le y ({z} : Finset V)
    rw [card_singleton] at this
    omega
  have pair (x) (hx : x ∈ A) (y) (hy : y ∈ A) : (ball G x ∩ ball G y).Nonempty := by
    by_contra n
    have z := card_union_add_card_inter (ball G x) (ball G y)
    rw [r.count hx,r.count hy,not_nonempty_iff_eq_empty.mp n,card_empty] at z
    have c : #(A \ (ball G x ∪ ball G y)) = 1 := by
      rw [card_sdiff_of_subset (union_subset (r.ball_sub hx) (r.ball_sub hy))]
      omega
    obtain ⟨w,hw⟩ := card_eq_one.mp c
    apply finish x y w
    intro u hu
    by_cases h : u ∈ ball G x ∪ ball G y
    · exact (mem_union.mp h).imp_right Or.inl
    have t : u ∈ A \ (ball G x ∪ ball G y) := mem_sdiff.mpr ⟨hu,h⟩
    rw [hw,mem_singleton] at t
    exact .inr (.inr (t.symm ▸ ball_self G w))
  have two (S : Finset V) (sa : S ⊆ A) (c : #S ≤ 2) (a b : V)
      (h : ∀ w ∈ A, w ∉ ball G a → w ∉ ball G b → w ∈ S) : False := by
    obtain ⟨U,s,u,eq⟩ := exists_subsuperset_card_eq sa c (by omega)
    obtain ⟨x,y,_,e⟩ := card_eq_two.mp eq
    subst U
    obtain ⟨z,hz⟩ := pair x (u (by simp)) y (u (by simp))
    apply finish a b z
    intro w hw
    by_cases p : w ∈ ball G a
    · exact .inl p
    by_cases q : w ∈ ball G b
    · exact .inr (.inl q)
    have m := s (h w hw p q)
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact .inr (.inr (ball_rev (mem_inter.mp hz).1))
    exact .inr (.inr (ball_rev (mem_inter.mp hz).2))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #A by omega)
  let W := A \ ball G a
  have wa : W ⊆ A := sdiff_subset
  have size : #W = 6 := by unfold W; rw [card_sdiff_of_subset (r.ball_sub ha),sz,r.count ha]
  have low (x : V) : #(ball G x ∩ W) ≤ 3 := by
    by_contra! big
    apply two (W \ ball G x) (sdiff_subset.trans wa) _ a x
      (fun _ h m n ↦ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,m⟩,n⟩)
    rw [card_sdiff]
    omega
  have total : (∑ x ∈ A.erase a, #(ball G x ∩ W)) = 30 := by
    rw [ball_sum]
    have e (x) (hx : x ∈ W) : #(ball G x ∩ A.erase a) = 5 := by
      rw [inter_eq_left.mpr (show ball G x ⊆ A.erase a from fun y hy ↦ mem_erase.mpr
        ⟨fun e ↦ (mem_sdiff.mp hx).2 (ball_rev (e ▸ hy)),r.ball_sub (wa hx) hy⟩),r.count (wa hx)]
    rw [sum_congr rfl e,sum_const,smul_eq_mul,size]
  have full (x) (hx : x ∈ W) : #(ball G x ∩ W) = 3 := by
    by_contra n
    have u : x ∈ A.erase a := mem_erase.mpr ⟨fun e ↦ (mem_sdiff.mp hx).2 (e.symm ▸ ball_self G a),wa hx⟩
    have v := sum_lt_sum (s := A.erase a) (fun y _ ↦ low y) ⟨x,u,lt_of_le_of_ne (low x) n⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha,total] at v
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #W by omega)
  let C := ball G x ∩ W
  have cw : C ⊆ W := inter_subset_right
  have cx : x ∈ C := mem_inter.mpr ⟨ball_self G x,hx⟩
  have cs : #C = 3 := full x hx
  have meet (y) (hy : y ∈ W) : 1 ≤ #(ball G y ∩ C) := by
    by_contra! n
    apply finish a x y
    intro w hw
    by_cases m : w ∈ ball G a
    · exact .inl m
    have eq : C ∪ (ball G y ∩ W) = W := by
      apply eq_of_subset_of_card_le (union_subset cw inter_subset_right)
      have z := card_union_add_card_inter C (ball G y ∩ W)
      have := card_le_card (show C ∩ (ball G y ∩ W) ⊆ ball G y ∩ C from
        fun _ h ↦ mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).2).1,(mem_inter.mp h).1⟩)
      rw [full y hy] at z
      omega
    have h : w ∈ W := mem_sdiff.mpr ⟨hw,m⟩
    rw [← eq] at h
    exact .inr ((mem_union.mp h).imp (fun l ↦ (mem_inter.mp l).1) (fun l ↦ (mem_inter.mp l).1))
  have strong (y) (hy : y ∈ C) : 2 ≤ #(ball G y ∩ C) := by
    by_cases e : x = y
    · subst y
      rw [inter_eq_right.mpr (show C ⊆ ball G x from inter_subset_left),cs]
      decide
    have sub : ({x,y} : Finset V) ⊆ ball G y ∩ C := insert_subset
      (mem_inter.mpr ⟨ball_rev (mem_inter.mp hy).1,cx⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨ball_self G y,hy⟩))
    simpa only [card_pair e] using card_le_card sub
  have extra : 2 < #(ball G x ∩ C) := by
    rw [inter_eq_right.mpr (show C ⊆ ball G x from inter_subset_left),cs]; decide
  have u := sum_lt_sum strong ⟨x,cx,extra⟩
  have v := sum_le_sum (s := W \ C) (fun y hy ↦ meet y (mem_sdiff.mp hy).1)
  have eq := ball_sum G W C
  rw [← sum_sdiff cw] at eq
  have b := sum_le_sum (s := C) (fun y _ ↦ low y)
  rw [sum_const,smul_eq_mul,cs] at u b
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset cw,cs,size] at v
  omega

lemma dom_four (r : Uniform G A 4) (hd : D G ≤ 4) (sz : 4 < #A) :
    Deletes G 4 (domFour #A) := by
  by_cases h : #A = 11
  · obtain ⟨T,t,l⟩ := r.eleven h
    exact covered_drop r.site hd t (by simpa [domFour,h] using l)
  obtain ⟨T,t,c⟩ := r.hit A (Subset.refl _)
  have ne : A.Nonempty := card_pos.mp (by omega)
  have e (x) (hx : x ∈ A) : paintWt G A x = 1000 := if_pos hx
  rw [if_pos ⟨rfl,ne⟩,sum_congr rfl e,sum_const,smul_eq_mul] at c
  apply covered_drop r.site hd t
  unfold domFour
  split_ifs <;> omega


lemma Uniform.neighbors (r : Uniform G A k) {x : V} (hx : x ∈ A) :
    #(G.neighborFinset x) = k := (card_neighborFinset_eq_degree _ _).trans (r.deg _ hx)

lemma Uniform.pick (r : Uniform G A k) {x : V} (hx : x ∈ A) (S : Finset V) (c : #S < k) :
    ∃ y, G.Adj x y ∧ y ∉ S := by
  by_contra! h
  have := card_le_card (show G.neighborFinset x ⊆ S from
    fun _ hy ↦ h _ ((mem_neighborFinset _ _ _).mp hy))
  rw [r.neighbors hx] at this
  omega

omit [Fintype V] in
lemma two_nbr {x y z : V} (hy : y ∈ X) (hz : z ∈ X) (e : y ≠ z)
    (a : G.Adj x y) (b : G.Adj x z) : 2 ≤ nbr G X x := by
  rw [nbr_card]
  have s : ({y,z} : Finset V) ⊆ X.filter (G.Adj x) :=
    insert_subset (mem_filter.mpr ⟨hy,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,b⟩))
  simpa only [card_pair e] using card_le_card s

omit [Fintype V] in
lemma nbr_limit (G : SimpleGraph V) (X : Finset V) (x : V) : nbr G X x ≤ #X := by
  rw [nbr_card]
  exact card_filter_le _ _

lemma red_block (r : Uniform G A k) (lo : 4 ≤ k) (X : Finset V) (u : V)
    (xa : X ⊆ A) (ua : u ∈ A) (ux : u ∉ X)
    (left : ∀ x ∈ X, 2 ≤ nbr G (insert u X) x)
    (right : ∀ x ∉ X, x ≠ u → nbr G X x ≤ k-2)
    (cost : #X/3 + (#A-1-#X)/3 ≤ p) : Ach G 2 (k-1) p 1 := by
  let W := ({u} : Finset V)
  let H := dropSet G W
  let R := inside H X ⊔ dropSet H X
  have a : Cap (inside H X) 2 (#X/3) :=
    cap_vertices _ X (fun _ _ e ↦ e.2.1) (by decide) (by omega)
  have b : Cap (dropSet H X) 2 ((#A-1-#X)/3) := by
    apply cap_vertices _ (A \ insert u X) _ (by decide)
    · rw [card_sdiff_of_subset (insert_subset ua xa),card_insert_of_notMem ux]
      omega
    intro x y e
    obtain ⟨g,n,_⟩ := drop_adj.mp e
    obtain ⟨f,m,_⟩ := drop_adj.mp g
    exact mem_sdiff.mpr ⟨r.site _ _ f,fun t ↦
      (mem_insert.mp t).elim (fun h ↦ m (mem_singleton.mpr h)) n⟩
  have red : Cap R 2 p := (a.join b (by decide)
    (.inr fun _ _ _ e f ↦ (drop_adj.mp f).2.1 e.2.1)).mono le_rfl cost
  have blue : D (loose H R) ≤ k-2 := by
    apply D_le
    intro x
    rw [← card_neighborFinset_eq_degree]
    by_cases hx : x ∈ X
    · have h := nbr_add G (insert u X) x
      rw [r.deg _ (xa hx)] at h
      have l := left x hx
      apply le_trans _ (show nbr G (insert u X)ᶜ x ≤ k-2 by omega)
      rw [nbr_card]
      apply card_le_card
      intro y hy
      have e := (mem_neighborFinset _ _ _).mp hy
      obtain ⟨g,_,n⟩ := drop_adj.mp e.1
      exact mem_filter.mpr ⟨mem_compl.mpr fun t ↦ (mem_insert.mp t).elim
        (fun h ↦ n (mem_singleton.mpr h)) (fun m ↦ e.2 (.inl ⟨e.1,hx,m⟩)),g⟩
    by_cases h : x = u
    · rw [show (loose H R).neighborFinset x = ∅ from eq_empty_iff_forall_notMem.mpr
        fun _ hy ↦ (drop_adj.mp ((mem_neighborFinset _ _ _).mp hy).1).2.1 (mem_singleton.mpr h),card_empty]
      exact Nat.zero_le _
    apply le_trans _ (right x hx h)
    rw [nbr_card]
    apply card_le_card
    intro y hy
    have e := (mem_neighborFinset _ _ _).mp hy
    exact mem_filter.mpr ⟨by_contra fun n ↦ e.2 (.inr (drop_adj.mpr ⟨e.1,hx,n⟩)),
      (drop_adj.mp e.1).1⟩
  have ok : Ach H 2 (k-1) p 0 := ⟨R,sup_le (inside_le _ _) (inside_le _ _),red,
    cap_zero (show D (loose H R) < k-1 by omega)⟩
  exact (Rates.restoreSet G W ok).mono le_rfl (by simp [W])

def NoTri (G : SimpleGraph V) := ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False

lemma square_exists (r : Uniform G A k) (nt : NoTri G) (lo : 4 ≤ k)
    (sz : k < #A) (small : #A ≤ 3*k+1) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 2 ≤ #(G.neighborFinset a ∩ G.neighborFinset b) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #A by omega)
  by_contra! bad
  let N := G.neighborFinset a
  have na : N ⊆ A := fun _ h ↦ r.site _ _ ((mem_neighborFinset _ _ _).mp h).symm
  have s : #N = k := r.neighbors ha
  have cnt : (∑ b ∈ A, nbr G N b) = k*k := by
    have eq (x) (hx : x ∈ N) : nbr G A x = k := by
      rw [nbr_inter,inter_eq_left.mpr (show G.neighborFinset x ⊆ A from
        fun _ h ↦ r.site _ _ ((mem_neighborFinset _ _ _).mp h).symm),r.neighbors (na hx)]
    have comm : ∑ b ∈ A, nbr G N b = ∑ x ∈ N, nbr G A x := by
      unfold nbr
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [wt,adj_comm]
    rw [comm,sum_congr rfl eq,sum_const,smul_eq_mul,s]
  have z (x) (hx : x ∈ N) : nbr G N x = 0 := by
    rw [nbr_card,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun y hy ↦ nt a x y ((mem_neighborFinset _ _ _).mp hx)
      ((mem_neighborFinset _ _ _).mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
  have bound (x) (hx : x ∈ A \ insert a N) : nbr G N x ≤ 1 := by
    rw [nbr_inter,inter_comm]
    exact Nat.le_of_lt_succ (bad a ha x (mem_sdiff.mp hx).1
      (fun e ↦ (mem_sdiff.mp hx).2 (mem_insert.mpr (.inl e.symm))))
  have h := sum_le_sum bound
  have no : a ∉ N := by simp [N]
  rw [← sum_sdiff (insert_subset ha na),sum_insert no,sum_eq_zero z] at cnt
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (insert_subset ha na),card_insert_of_notMem no,s] at h
  have m := nbr_limit G N a
  have := Nat.mul_le_mul_right k lo
  omega

/- At orders eleven and thirteen, if every opposite pair were twins, any square
would lie in an isolated K₄,₄. The remaining vertices cannot
support an edge with disjoint neighborhoods of size four. -/
set_option maxHeartbeats 900000 in
lemma useful_square (r : Uniform G A k) (nt : NoTri G) (lo : 4 ≤ k)
    (sz : 3*k-1 ≤ #A) (small : #A ≤ 3*k+1) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 2 ≤ #(G.neighborFinset a ∩ G.neighborFinset b) ∧
      (k = 4 → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 3) := by
  obtain ⟨a,ha,b,hb,ab,c⟩ := square_exists r nt lo (by omega) small
  by_contra! bad
  obtain ⟨e,_⟩ := bad a ha b hb ab c
  subst k
  have twins (x y : V) (z w : V) (ne : z ≠ w)
      (xz : G.Adj x z) (xw : G.Adj x w) (yz : G.Adj y z) (yw : G.Adj y w) :
      G.neighborFinset x = G.neighborFinset y := by
    by_cases h : x = y
    · rw [h]
    have l : 2 ≤ #(G.neighborFinset x ∩ G.neighborFinset y) := by
      rw [← nbr_inter]
      exact two_nbr ((mem_neighborFinset _ _ _).mpr yz) ((mem_neighborFinset _ _ _).mpr yw) ne xz xw
    have t := (bad x (r.site _ _ xz) y (r.site _ _ yz) h l).2
    have u := r.neighbors (r.site _ _ xz)
    have v := r.neighbors (r.site _ _ yz)
    exact (eq_of_subset_of_card_le inter_subset_left (by omega :
      #(G.neighborFinset x) ≤ #(G.neighborFinset x ∩ G.neighborFinset y))).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega))
  obtain ⟨S,_,sub,eq⟩ := exists_subsuperset_card_eq
    (empty_subset (G.neighborFinset a ∩ G.neighborFinset b)) (Nat.zero_le 2) c
  obtain ⟨v,w,vw,rfl⟩ := card_eq_two.mp eq
  have hv := mem_inter.mp (sub (mem_insert_self _ _))
  have hw := mem_inter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  simp only [mem_neighborFinset] at hv hw
  have av := hv.1
  have va := r.site _ _ av.symm
  have t := twins a b v w vw av hw.1 hv.2 hw.2
  have t' := twins v w a b ab av.symm hv.2.symm hw.1.symm hw.2.symm
  let U := G.neighborFinset a ∪ G.neighborFinset v
  have close (x y : V) (xy : G.Adj x y) (hx : x ∈ U) : y ∈ U := by
    rcases mem_union.mp hx with h|h
    · have f := twins x v a b ab ((mem_neighborFinset _ _ _).mp h).symm
        ((mem_neighborFinset _ _ _).mp (t ▸ h)).symm av.symm hv.2.symm
      exact mem_union_right _ (f ▸ (mem_neighborFinset _ _ _).mpr xy)
    have f := twins x a v w vw ((mem_neighborFinset _ _ _).mp h).symm
      ((mem_neighborFinset _ _ _).mp (t' ▸ h)).symm av hw.1
    exact mem_union_left _ (f ▸ (mem_neighborFinset _ _ _).mpr xy)
  have ua : U ⊆ A := union_subset (fun _ h ↦ r.site _ _ ((mem_neighborFinset _ _ _).mp h).symm)
    (fun _ h ↦ r.site _ _ ((mem_neighborFinset _ _ _).mp h).symm)
  have dis : Disjoint (G.neighborFinset a) (G.neighborFinset v) :=
    disjoint_left.mpr fun x hx hy ↦ nt a v x av ((mem_neighborFinset _ _ _).mp hx)
      ((mem_neighborFinset _ _ _).mp hy)
  have size : #(A \ U) = #A-8 := by
    rw [card_sdiff_of_subset ua,show #U = 8 by
      unfold U; rw [card_union_of_disjoint dis,r.neighbors ha,r.neighbors va]]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A \ U) by omega)
  obtain ⟨y,g,_⟩ := r.pick (mem_sdiff.mp hx).1 ∅ (by simp)
  have hy : y ∈ A \ U := mem_sdiff.mpr ⟨r.site _ _ g.symm,fun e ↦
    (mem_sdiff.mp hx).2 (close _ _ g.symm e)⟩
  have outside (z) (hz : z ∈ A \ U) : G.neighborFinset z ⊆ A \ U := by
    intro i hi
    have f := (mem_neighborFinset _ _ _).mp hi
    exact mem_sdiff.mpr ⟨r.site _ _ f.symm,fun e ↦ (mem_sdiff.mp hz).2 (close _ _ f.symm e)⟩
  have l := card_le_card (union_subset (outside x hx) (outside y hy))
  have d : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
    disjoint_left.mpr fun z m n ↦ nt x y z g ((mem_neighborFinset _ _ _).mp m)
      ((mem_neighborFinset _ _ _).mp n)
  rw [card_union_of_disjoint d,r.neighbors (mem_sdiff.mp hx).1,r.neighbors (mem_sdiff.mp hy).1] at l
  omega

omit [Fintype V] in
lemma wt_pair (nt : NoTri G) {a b : V} (ab : G.Adj a b) (x : V) :
    wt G a x + wt G b x ≤ 1 := by
  unfold wt
  split_ifs with h g
  · exact (nt a b x ab h g).elim
  all_goals decide

set_option maxHeartbeats 1400000 in
lemma one_blue (r : Uniform G A k) (lo : 4 ≤ k)
    (row : #A = 3*k-1 ∧ p = k-2 ∨ #A = 3*k+1 ∧ p = k-1) :
    Ach G 2 (k-1) p 1 := by
  by_cases nt : NoTri G
  swap
  · unfold NoTri at nt
    push Not at nt
    obtain ⟨u,a,b,ua,ub,ab,_⟩ := nt
    apply red_block r lo {a,b} u (insert_subset (r.site _ _ ab)
      (singleton_subset_iff.mpr (r.site _ _ ab.symm))) (r.site _ _ ua)
      (by simp [ua.ne,ub.ne])
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact two_nbr (by simp) (by simp) ub.ne ua.symm ab
      exact two_nbr (by simp) (by simp) ua.ne ub.symm ab.symm
    · intro x _ _
      exact (nbr_limit _ _ _).trans (by rw [card_pair ab.ne]; omega)
    rw [card_pair ab.ne]
    omega
  obtain ⟨a,ha,b,hb,ab,cnt,thin⟩ := useful_square r nt lo (by omega) (by omega)
  let N := G.neighborFinset a ∩ G.neighborFinset b
  obtain ⟨S,_,sub,eq⟩ := exists_subsuperset_card_eq (empty_subset N) (Nat.zero_le 2) cnt
  obtain ⟨v,w,vw,rfl⟩ := card_eq_two.mp eq
  have hv := mem_inter.mp (sub (mem_insert_self _ _))
  have hw := mem_inter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  simp only [mem_neighborFinset] at hv hw
  obtain ⟨av,bv⟩ := hv
  obtain ⟨aw,bw⟩ := hw
  have va := r.site _ _ av.symm
  have wa := r.site _ _ aw.symm
  obtain ⟨c,vc,n⟩ := r.pick va {a,b} (by rw [card_pair ab]; omega)
  have ca := r.site _ _ vc.symm
  have cw : c ≠ w := fun h ↦ nt a v w av aw (h ▸ vc)
  let X : Finset V := {c,a,b,v,w}
  have cv := vc.ne.symm
  have ca' : c ≠ a := fun e ↦ n (mem_insert.mpr (.inl e))
  have cb : c ≠ b := fun e ↦ n (by simp [e])
  have an : a ∉ ({b,v,w} : Finset V) := by simp [ab,av.ne,aw.ne]
  have bn : b ∉ ({v,w} : Finset V) := by simp [bv.ne,bw.ne]
  have cn : c ∉ ({a,b,v,w} : Finset V) := by simp [ca',cb,cv,cw]
  have xs : #X = 5 := by
    unfold X
    rw [card_insert_of_notMem cn,card_insert_of_notMem an,card_insert_of_notMem bn,card_pair vw]
  have xa : X ⊆ A := insert_subset ca (insert_subset ha (insert_subset hb
    (insert_subset va (singleton_subset_iff.mpr wa))))
  have chooseU : ∃ u, G.Adj c u ∧ u ∉ X ∧
      ∀ x ∉ X, x ≠ u → k = 4 → G.Adj c x → x ∉ N := by
    by_cases h : ∃ y, y ∉ X ∧ k = 4 ∧ G.Adj c y ∧ y ∈ N
    · obtain ⟨u,nu,e,g,m⟩ := h
      refine ⟨u,g,nu,fun x nx ne _ _ l ↦ ?_⟩
      have z : ({x,u,v,w} : Finset V) ⊆ N := insert_subset l (insert_subset m sub)
      have vn : u ∉ ({v,w} : Finset V) := fun f ↦ nu
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem f)))
      have xn : x ∉ ({u,v,w} : Finset V) := fun f ↦ (mem_insert.mp f).elim ne
        (fun f ↦ nx (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem f))))
      have t := (card_le_card z).trans (thin e)
      rw [card_insert_of_notMem xn,card_insert_of_notMem vn,card_pair vw] at t
      omega
    obtain ⟨u,g,no⟩ := r.pick ca {v,w} (by rw [card_pair vw]; omega)
    refine ⟨u,g,?_,fun x nx _ e l f ↦ h ⟨x,nx,e,l,f⟩⟩
    intro hu
    rcases mem_insert.mp hu with rfl|t
    · exact g.ne rfl
    rcases mem_insert.mp t with rfl|t
    · exact nt v c _ vc av.symm g
    rcases mem_insert.mp t with rfl|t
    · exact nt v c _ vc bv.symm g
    exact no t
  obtain ⟨u,cu,nu,guard⟩ := chooseU
  have uv : u ≠ v := fun e ↦ nu (by simp [X,e])
  apply red_block r lo X u xa (r.site _ _ cu.symm) nu
  · intro x hx
    simp only [X,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact two_nbr (by simp [X]) (by simp [X]) uv cu vc.symm
    · exact two_nbr (by simp [X]) (by simp [X]) vw av aw
    · exact two_nbr (by simp [X]) (by simp [X]) vw bv bw
    · exact two_nbr (by simp [X]) (by simp [X]) ab av.symm bv.symm
    exact two_nbr (by simp [X]) (by simp [X]) ab aw.symm bw.symm
  · intro x nx ne
    unfold X
    rw [nbr_insert G cn,nbr_insert G an,nbr_insert G bn,nbr_insert G (by simpa using vw :
      v ∉ ({w} : Finset V)),show nbr G {w} x = wt G w x by rw [nbr,sum_singleton]; simp only [wt,adj_comm]]
    have i := wt_pair nt av x
    have j := wt_pair nt bw x
    have l := wt_pair nt vc x
    have s := wt_pair nt aw x
    have t := wt_pair nt bv x
    by_contra! high
    have e : k = 4 ∧ G.Adj c x ∧ G.Adj a x ∧ G.Adj b x := by
      have unit (z : V) : wt G z x ≤ 1 := by unfold wt; split <;> decide
      have := unit c
      have := unit a
      have := unit b
      have := unit v
      have := unit w
      have yes (z) (h : 1 ≤ wt G z x) : G.Adj z x := by
        by_contra m
        simp [wt,m] at h
      exact ⟨by omega,yes c (by omega),yes a (by omega),yes b (by omega)⟩
    exact guard x nx ne e.1 e.2.1 (mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr e.2.2.1,(mem_neighborFinset _ _ _).mpr e.2.2.2⟩)
  rw [xs]
  omega


lemma guard_extra (H : SimpleGraph V) (A X U : Finset V) (b q : ℕ)
    (hs : ∀ x y, H.Adj x y → x ∈ A) (_hb : 2 ≤ b) (su : U ⊆ A \ X)
    (safe : ∀ x ∈ X, nbr H X x < b)
    (paid : #U + (∑ x ∈ X, (H.degree x - nbr H U x + 1 - b)) ≤ q)
    (out : ∀ y ∉ X, y ∉ U → nbr H X y < b) :
    ∃ T ⊆ A \ X, #T ≤ q ∧
      (∀ x ∈ X, #(H.neighborFinset x \ T) < b) ∧
      (∀ x ∉ X, x ∉ T → nbr H X x < b) := by
  have pick (x : V) (hx : x ∈ X) :
      ∃ S ⊆ A \ X, #S = H.degree x - nbr H U x + 1 - b ∧
        #(H.neighborFinset x \ (U ∪ S)) < b := by
    let N := H.neighborFinset x \ U
    have sz : #N = H.degree x - nbr H U x := by
      unfold N
      rw [card_sdiff,card_neighborFinset_eq_degree,nbr_inter,inter_comm U]
    have m : #(N ∩ X) < b := by
      have small := safe x hx
      rw [nbr_inter] at small
      exact lt_of_le_of_lt (card_le_card (inter_subset_inter sdiff_subset (Subset.refl X))) small
    obtain ⟨S,_,sub,eq⟩ := exists_subsuperset_card_eq (empty_subset (N \ X))
      (Nat.zero_le (#N+1-b)) (by rw [card_sdiff (t := N) (s := X),inter_comm X]; omega)
    refine ⟨S,fun y hy ↦ ?_,by omega,?_⟩
    · obtain ⟨ny,nx⟩ := mem_sdiff.mp (sub hy)
      exact mem_sdiff.mpr ⟨hs _ _ ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp ny).1).symm,nx⟩
    have e : H.neighborFinset x \ (U ∪ S) = N \ S := by
      ext; simp only [N,mem_sdiff,mem_union]; tauto
    rw [e,card_sdiff_of_subset (sub.trans sdiff_subset),eq]
    omega
  choose! S sub charge left using pick
  refine ⟨U ∪ X.biUnion S,union_subset su (biUnion_subset.mpr sub),?_,?_,
    fun x nx nt ↦ out x nx (fun e ↦ nt (mem_union_left _ e))⟩
  · rw [← sum_congr rfl charge] at paid
    exact (card_union_le _ _).trans ((Nat.add_le_add_left card_biUnion_le _).trans paid)
  intro x hx
  apply lt_of_le_of_lt _ (left x hx)
  apply card_le_card
  intro y hy
  obtain ⟨m,n⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨m,fun e ↦ n ((union_subset_union (Subset.refl U)
    (subset_biUnion_of_mem S hx)) e)⟩

set_option maxHeartbeats 1200000 in
lemma three_blue (r : Uniform G A k) (lo : 4 ≤ k) (hd : D G ≤ k)
    (n : #A = 6*k-1) : Ach G 2 (k-1) (2*k-3) 3 := by
  obtain ⟨x,xa⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨u,xu,_⟩ := r.pick xa ∅ (by simp; omega)
  obtain ⟨y,xy,yn⟩ := r.pick xa {u} (by simp; omega)
  have ya := r.site _ _ xy.symm
  obtain ⟨z,yz,zn⟩ := r.pick ya {x,u} (by rw [card_pair xu.ne]; omega)
  have zx : z ≠ x := fun e ↦ zn (mem_insert.mpr (.inl e))
  have zu : z ≠ u := fun e ↦ zn (by simp [e])
  let X : Finset V := {z,x,u}
  let J := inside G {x,u}
  let H := loose G J
  have sz : #X = 3 := by unfold X; rw [card_insert_of_notMem zn,card_pair xu.ne]
  have yn' : y ∉ X := fun h ↦ (mem_insert.mp h).elim yz.ne
    (fun f ↦ (mem_insert.mp f).elim xy.ne.symm yn)
  have safe (w) (hw : w ∈ X) : nbr H X w < k-1 := by
    rw [nbr_card]
    have sub : X.filter (H.Adj w) ⊆ X.erase w := fun _ ht ↦
      mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm,(mem_filter.mp ht).1⟩
    have := card_le_card sub
    rw [card_erase_of_mem hw] at this
    omega
  have s : Shield G A X J (k-1) := by
    refine ⟨insert_subset (r.site _ _ yz.symm) (insert_subset xa
      (singleton_subset_iff.mpr (r.site _ _ xu.symm))),inside_le _ _,
      fun _ _ e ↦ mem_insert_of_mem e.2.1,?_,safe⟩
    intro w a b e f
    have h : #(({x,u} : Finset V).erase w) ≤ 1 := by
      rw [card_erase_of_mem e.2.1,card_pair xu.ne]
    exact card_le_one.mp h a (mem_erase.mpr ⟨e.1.ne.symm,e.2.2⟩) b
      (mem_erase.mpr ⟨f.1.ne.symm,f.2.2⟩)
  have dx : H.degree x < k := s.price hd ⟨u,xu,by simp,by simp⟩
  have du : H.degree u < k := s.price hd ⟨x,xu.symm,by simp,by simp⟩
  have dz : H.degree z ≤ k := (degree_mono (show H ≤ G from fun _ _ e ↦ e.1) z).trans
    ((G.degree_le_maxDegree z).trans hd)
  let M := (A \ X).filter fun w ↦ k-1 ≤ nbr H X w
  have ms : M ⊆ A \ X := filter_subset _ _
  have hit (w) (hw : w ∈ X) : nbr H M w = #M := by
    rw [nbr_card]
    congr 1
    apply filter_true_of_mem
    intro i hi
    have l := (mem_filter.mp hi).2
    rw [nbr_card] at l
    have eq : X.filter (H.Adj i) = X := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (mem_filter.mp (show w ∈ X.filter (H.Adj i) by rw [eq]; exact hw)).2.symm
  have hs (i j) (g : H.Adj i j) : i ∈ A := r.site _ _ g.1
  have out (w) (nw : w ∉ X) (no : w ∉ M) : nbr H X w < k-1 := by
    by_contra! high
    have l := high
    rw [nbr_card] at l
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(X.filter (H.Adj w)) by omega)
    exact no (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs _ _ (mem_filter.mp hi).2,nw⟩,high⟩)
  have solve (U : Finset V) (sub : U ⊆ A \ X) (mu : M ⊆ U)
      (bill : #U + (∑ i ∈ X, (H.degree i - nbr H U i + 1 - (k-1))) ≤ 3) :
      Ach G 2 (k-1) (2*k-3) 3 := by
    obtain ⟨T,st,l,left,right⟩ := guard_extra H A X U (k-1) 3 hs (by omega) sub safe bill
      (fun w nw nu ↦ out w nw (fun e ↦ nu (mu e)))
    exact s.finish r.site (by decide) (by omega) (by omega) (by omega) T st l left right
  by_cases ne : M.Nonempty
  · apply solve M ms (Subset.refl _)
    have m := hit x (by simp [X])
    have l := nbr_add H M x
    have high := (mem_filter.mp ne.choose_spec).2
    have small := nbr_limit H X ne.choose
    have pos := card_pos.mpr ne
    unfold X
    rw [sum_insert zn,sum_insert (by simpa using xu.ne : x ∉ ({u} : Finset V)),sum_singleton,
      hit z (by simp [X]),hit u (by simp [X]),m]
    omega
  apply solve {y} (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ya,yn'⟩))
    (fun i hi ↦ (ne ⟨i,hi⟩).elim)
  have ey : H.Adj x y := ⟨xy,fun f ↦ yn' (s.site _ _ f.symm)⟩
  have ez : H.Adj z y := ⟨yz.symm,fun f ↦ yn' (s.site _ _ f.symm)⟩
  unfold X
  rw [sum_insert zn,sum_insert (by simpa using xu.ne : x ∉ ({u} : Finset V)),sum_singleton,
    card_singleton,show nbr H {y} x = 1 by rw [nbr,sum_singleton,wt,if_pos ey],
    show nbr H {y} z = 1 by rw [nbr,sum_singleton,wt,if_pos ez]]
  omega

lemma regular_strict (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (odd : Odd #A) (h : k = 4 ∨ k = 6 ∨ k = 8)
    (vol : 2*E G = k*#A) :
    ∃ d, 0 < d ∧ 2*d ≤ k ∧ max (P G d) (#A/2) + P G (k+1-d) < #A := by
  refine ⟨1,by decide,by omega,?_⟩
  rw [Nat.add_sub_cancel]
  have r := uniform_of_volume hs hd vol
  apply regular_reduce G A hs hd sz odd h vol
  · rintro rfl
    exact dom_four r hd sz
  intro p q t
  rcases t with ⟨rfl,n,m⟩|⟨rfl,n,m⟩|⟨rfl,n,rfl⟩
  · exact one_blue r (by omega) (.inl ⟨n,m⟩)
  · exact one_blue r (by omega) (.inr ⟨n,m⟩)
  exact three_blue r (by omega) hd n

lemma reserve (G : SimpleGraph V) (A : Finset V) (hs : ∀ x y, G.Adj x y → x ∈ A)
    (hd : D G ≤ k) (sz : k < #A) (odd : Odd #A) (lo : 4 ≤ k) (hi : k < 15)
    (j : ℕ) (hj : j < k) (vol : 2*E G+j = k*#A) :
    ∃ c, Schedule G k (#A/2) c ∧ c+1 ≤ E G+j := by
  apply schedule_pairs G A hs hd j vol
  · intro d p l
    by_cases h : d = 1 ∧ k ≤ 12 ∨ d = 2 ∧ k ≤ 5
    · exact remaining_pairs G A hs hd sz odd lo j hj vol h
    by_cases a : d = 1
    · exact (strict_high G A hs hd sz odd (by omega) hi (d := d) (by omega)).le
    exact ordinary G A hs hd (by omega) hi (by omega) l
  intro e
  by_cases h : 10 ≤ k
  · exact ⟨2,by decide,by omega,strict_high G A hs hd sz odd h hi (Or.inl rfl)⟩
  have := parity odd vol
  exact regular_strict G A hs hd sz odd (by omega) (by omega)

end Small

lemma rates_small (k : ℕ) (lo : 4 ≤ k) (hi : k < 15) : PieceRates k := by
  intro W inst G A j hs hd odd sz hj vol
  exact ⟨Small.reserve G A hs hd sz odd lo hi j hj vol,
    Small.coupon G A hs hd sz lo hi odd j vol (Small.specials G A hs hd j vol)⟩

lemma large_joint (b : Barrier G S u B) (h : 4 ≤ D G) (bad : 0 < deficiency G)
    (ih : Smaller (E G)) :
    Cost (dropSet G S.toFinset) (D G) + D G * (#(pieces G u B) - 1) + 1 ≤
      E (dropSet G S.toFinset) + (∑ i ∈ pieces G u B, exits G (B i).toFinset) +
        (deficiency G - 1) * (D G - 1) := by
  apply b.assemble h bad ih
  by_cases l : 120 ≤ D G
  · exact asymptotic _ l
  by_cases m : 15 ≤ D G
  · exact rates_finite _ m (by omega)
  exact rates_small _ h (by omega)

theorem large (G : SimpleGraph V) (h : 4 ≤ D G) (bad : 0 < deficiency G)
    (ih : Smaller (E G)) : Sharp G := by
  obtain ⟨ι,S,u,B,b⟩ := barrier_exists bad
  exact b.sharp (by omega) bad (large_joint b h bad ih)

theorem all_claims (e : ℕ) : Smaller e := by
  induction e with
  | zero => intro W inst H h; omega
  | succ e ih =>
    intro W inst H h
    by_cases lt : E H < e
    · exact ih H lt
    obtain rfl : e = E H := by omega
    by_cases low : D H ≤ 2
    · exact small H low
    by_cases bad : Exceptional H
    · by_cases h3 : D H = 3
      · exact (cubic H h3 bad.positive ih).claims
      exact (large H (by omega) bad.positive ih).claims
    unfold Exceptional at bad
    push Not at bad
    exact peel_claims (by omega) (by omega) bad.2 ih

def Host (n : Fin s → ℕ) (m : Fin t → ℕ) : Set ℕ :=
  {e | ∃ (N : ℕ) (G : SimpleGraph (Fin N)), E G = e ∧ Force G n m}

lemma host_eq (n : Fin s → ℕ) (m : Fin t → ℕ) :
    sizeRamsey (forest n) (forest m) = sInf (Host n m) := by
  unfold sizeRamsey Host Force E
  simp only [pack_iff]

lemma host_ex (n : Fin s → ℕ) (m : Fin t → ℕ) :
    ∃ e ∈ Host n m, e ≤ total n m := by
  obtain ⟨N,G,h,f⟩ := upper_host n m
  exact ⟨E G,⟨N,G,rfl,f⟩,h⟩

theorem upper (n : Fin s → ℕ) (m : Fin t → ℕ) :
    sizeRamsey (forest n) (forest m) ≤ total n m := by
  rw [host_eq]
  obtain ⟨e,he,h⟩ := host_ex n m
  exact (Nat.sInf_le he).trans h

theorem main : type_of% @Erdos561.erdos_561 := by
  intro s t hs _ n m hn hm pn pm
  change sizeRamsey (forest n) (forest m) = total n m
  refine le_antisymm (upper n m) ?_
  rw [host_eq]
  obtain ⟨e,he,_⟩ := host_ex n m
  obtain ⟨N,G,hg,hf⟩ := Nat.sInf_mem (show (Host n m).Nonempty from ⟨e,he⟩)
  rw [← hg]
  exact profile_total (all_claims (E G+1) G (Nat.lt_succ_self _)).three ⟨hn,pn⟩ ⟨hm,pm⟩ hf hs

end SF561

theorem OMA.solution : type_of% @Erdos561.erdos_561 := by
  exact SF561.main

