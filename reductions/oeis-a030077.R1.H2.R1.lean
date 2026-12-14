import OMAReductions.R_oeis_a030077_R1

/-! Path forests for prescribed chords of a regular polygon. A cyclic shift by
a requested length must hit the chosen path heads whenever there are more
than n/2 paths. Reversing one path and joining the two heads preserves all
previous chords. The remaining cases concern exposing a join at small forest
sizes. The problem is the prime case of the Buratti--Horak--Rosa conjecture. -/
namespace ChordForests
open Finset

/-- A nonzero jump crosses every proper nonempty vertex set at prime order.
One may thus grow a connected tree, choosing the chord length at every step. -/
theorem leaves_set {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (hne : S.Nonempty) (hproper : S≠univ) (d : ZMod p) (hd : d≠0) :
    ∃ x∈S,x+d∉S := by
  by_contra! h
  obtain ⟨x,hx⟩ := hne
  apply hproper
  apply Finset.eq_univ_of_forall
  intro y
  have iter (k : ℕ) : x+(k:ZMod p)*d ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [Nat.cast_succ,add_mul,add_assoc] using h _ ih
  have s := iter (((y-x)/d).val)
  simpa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd] using s

/-- Attach one new vertex for each nonzero jump, in the specified order.
Starting with a singleton and p-1 jumps gives a spanning rooted tree with
exactly those directed differences. -/
theorem grow_tree {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (hne : S.Nonempty)
    (L : List (ZMod p)) (nz : ∀ d∈L,d≠0) (room : S.card+L.length≤p) :
    ∃ V : List (ZMod p), V.length=L.length ∧ V.Nodup ∧ (∀ v∈V,v∉S) ∧
      ∀ (i : ℕ) (d : ZMod p), L[i]?=some d →
        ∃ b∈S ∪ (V.take i).toFinset,V[i]?=some (b+d) := by
  classical
  induction L generalizing S with
  | nil => exact ⟨[],rfl,by simp,by simp,by simp⟩
  | cons d L ih =>
    have proper : S≠univ := by
      intro eq;rw [eq,Finset.card_univ,ZMod.card,List.length_cons] at room;omega
    obtain ⟨b,hb,out⟩ := leaves_set S hne proper d (nz d (by simp))
    let y := b+d
    have hy : y∉S := out
    have room' : (insert y S).card+L.length≤p := by
      rw [Finset.card_insert_of_notMem hy];simp only [List.length_cons] at room;omega
    obtain ⟨V,len,nd,avoid,links⟩ := ih (insert y S) (Finset.insert_nonempty _ _)
      (fun z hz => nz z (by simp [hz])) room'
    refine ⟨y::V,by simp [len],List.nodup_cons.mpr ⟨fun h => avoid y h (by simp),nd⟩,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hy
      · exact fun vs => avoid v h (Finset.mem_insert_of_mem vs)
    · intro i z h
      cases i with
      | zero =>
        obtain rfl : d=z := by simpa using h
        exact ⟨b,by simp [hb],rfl⟩
      | succ i =>
        obtain ⟨c,hc,eq⟩ := links i z (by simpa using h)
        refine ⟨c,?_,by simpa using eq⟩
        simpa [List.take_succ_cons,or_assoc,or_left_comm,or_comm] using hc

/-- A translation collision between heads, with the exact geometric length. -/
theorem dense_heads (n : ℕ) (hn : 0<n) (E : Finset (Fin n)) (big : n<2*E.card)
    (d : ℕ) (hd : 0<d) (short : d≤n/2) :
    ∃ x∈E,∃ y∈E, x≠y ∧ min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)=d := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let step : Fin n := ⟨d,by omega⟩
  let rot := Equiv.addRight step
  have ov : ¬Disjoint E (E.map rot.toEmbedding) := by
    intro dis
    have card := Finset.card_le_univ (E ∪ E.map rot.toEmbedding)
    rw [Finset.card_union_of_disjoint dis,Finset.card_map,Fintype.card_fin] at card
    omega
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp ov
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy'
  refine ⟨x,hx,_,hy,?_,?_⟩
  · intro eq
    have e := congrArg Fin.val eq
    change x.val=(x.val+d)%n at e
    by_cases small : x.val+d<n
    · rw [Nat.mod_eq_of_lt small] at e;omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e;omega
  · change min (Nat.dist x.val ((x.val+d)%n)) (n-Nat.dist x.val ((x.val+d)%n))=d
    by_cases small : x.val+d<n
    · rw [Nat.mod_eq_of_lt small];simp [Nat.dist];omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      simp [Nat.dist];omega

/-- Reversing the first path changes no undirected label. Exactly one
additional label is created on joining two nonempty paths at their heads. -/
theorem splice_labels {V A : Type*} (f : V→V→A) (sym : ∀ x y,f x y=f y x)
    (x y : V) (xs ys : List V) :
    let labels (l : List V) : Multiset A := l.zipWith f l.tail
    labels ((x::xs).reverse ++ y::ys) = f x y ::ₘ (labels (x::xs) + labels (y::ys)) := by
  intro labels
  have step (u v : V) (l : List V) : labels (u::v::l)=f u v ::ₘ labels (v::l) := rfl
  induction xs generalizing x y ys with
  | nil => simp [labels]
  | cons u us ih =>
    rw [show (x::u::us).reverse ++ y::ys = (u::us).reverse ++ x::y::ys by simp]
    rw [ih,step x y ys,step x u us,sym u x]
    simp [Multiset.add_cons,Multiset.cons_add,Multiset.cons_swap]

/-- At any valid dense forest the requested next chord can be exposed
using only permutation of the paths. -/
theorem dense_pair (n : ℕ) (hn : 0<n) (F : Multiset (List (Fin n)))
    (non : []∉F) (full : F.bind (fun l => (l:Multiset (Fin n)))=univ.val)
    (big : n<2*F.card) (d : ℕ) (hd : 0<d) (short : d≤n/2) :
    ∃ x y : Fin n,∃ xs ys : List (Fin n),∃ rest,
      F=(x::xs) ::ₘ (y::ys) ::ₘ rest ∧ min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)=d := by
  classical
  let head (l : List (Fin n)) := l.headD ⟨0,hn⟩
  have le (T : Multiset (List (Fin n))) (nn : []∉T) :
      T.map head ≤ T.bind (fun l => (l:Multiset (Fin n))) := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons l T ih =>
      have lne : l≠[] := by intro e;subst l;exact nn (by simp)
      have hd' : head l∈l := by cases l <;> simp_all [head]
      rw [Multiset.map_cons,Multiset.cons_bind,←Multiset.singleton_add]
      exact add_le_add (Multiset.singleton_le.mpr hd') (ih (by intro h;exact nn (by simp [h])))
  have sub := le F non
  rw [full] at sub
  have nodup := Multiset.nodup_of_le sub univ.nodup
  have size := Multiset.toFinset_card_of_nodup nodup
  rw [Multiset.card_map] at size
  obtain ⟨x,hx,y,hy,ne,dist⟩ := dense_heads n hn _ (by rwa [size]) d hd short
  obtain ⟨l,hl,hxl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨m,hm,hym⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  obtain ⟨T,eq⟩ := Multiset.exists_cons_of_mem hl
  have ml : m≠l := by intro h;subst m;exact ne (hxl.symm.trans hym)
  obtain ⟨R,eq'⟩ := Multiset.exists_cons_of_mem (show m∈T by simpa [eq,ml] using hm)
  cases l with
  | nil => exact (non hl).elim
  | cons v vs =>
    cases m with
    | nil => exact (non hm).elim
    | cons u us =>
      exact ⟨v,u,vs,us,R,by rw [eq,eq'],by simpa [←hxl,←hym,head] using dist⟩

/-- Insert an exposed chord, preserving all old sites and the old label multiset. -/
theorem join {V A : Type*} (f : V→V→A) (sym : ∀ x y,f x y=f y x)
    (F : Multiset (List V)) (non : []∉F) (x y : V) (xs ys : List V) (rest)
    (eq : F=(x::xs) ::ₘ (y::ys) ::ₘ rest) :
    let labels (l : List V) : Multiset A := l.zipWith f l.tail
    ∃ G : Multiset (List V), []∉G ∧ G.card+1=F.card ∧
      G.bind (fun l => (l:Multiset V))=F.bind (fun l => (l:Multiset V)) ∧
      G.bind labels=f x y ::ₘ F.bind labels := by
  intro labels
  subst F
  let l := (x::xs).reverse ++ y::ys
  have ne : l≠[] := by simp [l]
  refine ⟨l ::ₘ rest,by simpa [ne] using non,by simp [Nat.add_assoc],?_,?_⟩
  · simp only [Multiset.cons_bind,l,←Multiset.coe_add,Multiset.coe_reverse,add_assoc]
  · simp only [Multiset.cons_bind]
    rw [show labels l=f x y ::ₘ (labels (x::xs)+labels (y::ys)) from splice_labels f sym x y xs ys]
    simp [add_assoc]

/-- Iteration of any admissible one-chord extension rule up to its stated
capacity. A forest is represented by a multiset of nonempty oriented paths;
its vertices together form exactly the full polygon. -/
theorem grow (n cap : ℕ) (limit : cap<n) (f : Fin n→Fin n→ℕ)
    (advance : ∀ (F : Multiset (List (Fin n))), []∉F →
      F.bind (fun l => (l:Multiset (Fin n)))=univ.val → n-F.card<cap → 1<F.card →
      ∀ d : ℕ, 0<d → d≤n/2 →
      ∃ G : Multiset (List (Fin n)), []∉G ∧ G.card+1=F.card ∧
        G.bind (fun l => (l:Multiset (Fin n)))=univ.val ∧
        G.bind (fun l => (l.zipWith f l.tail : Multiset ℕ)) =
          d ::ₘ F.bind (fun l => (l.zipWith f l.tail : Multiset ℕ)))
    (L : List ℕ) (size : L.length≤cap) (legal : ∀ d∈L,0<d ∧ d≤n/2) :
    ∃ F : Multiset (List (Fin n)), []∉F ∧ F.card+L.length=n ∧
      F.bind (fun l => (l:Multiset (Fin n)))=univ.val ∧
      F.bind (fun l => (l.zipWith f l.tail : Multiset ℕ))=(L:Multiset ℕ) := by
  induction L with
  | nil =>
    refine ⟨univ.val.map (fun v : Fin n => [v]),?_,by simp,?_,?_⟩
    · simp
    · rw [Multiset.bind_map]
      change univ.val.bind (fun v : Fin n => ({v}:Multiset (Fin n))) = univ.val
      rw [show (fun v : Fin n => ({v}:Multiset (Fin n)))=(fun v => ({id v}:Multiset (Fin n))) from rfl,Multiset.bind_singleton,Multiset.map_id]
    · rw [Multiset.bind_map]
      simp
  | cons d L ih =>
    obtain ⟨F,nn,k,all,profile⟩ := ih (by simp at size;omega) (fun d hd => legal d (by simp [hd]))
    have ds := legal d (by simp)
    simp only [List.length_cons] at size
    obtain ⟨G,ng,k',all',prof⟩ := advance F nn all (by omega) (by omega) d ds.1 ds.2
    exact ⟨G,ng,by simp;omega,all',by simpa [profile] using prof⟩

/-- On every polygon with n≥3, any prescribed list of up to ⌈n/2⌉ chords
can be placed in pairwise vertex-disjoint paths spanning all n vertices.
The proof also works at composite n. -/
theorem half_profile (n : ℕ) (hn : 3≤n) (L : List ℕ)
    (small : L.length≤(n+1)/2) (legal : ∀ d∈L,0<d ∧ d≤n/2) :
    let f (x y : Fin n) := min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)
    ∃ F : Multiset (List (Fin n)), []∉F ∧ F.card+L.length=n ∧
      F.bind (fun l => (l:Multiset (Fin n)))=univ.val ∧
      F.bind (fun l => (l.zipWith f l.tail : Multiset ℕ))=(L:Multiset ℕ) := by
  intro f
  apply grow n ((n+1)/2) (by omega) f _ L small legal
  intro F nn all used k d hd short
  obtain ⟨x,y,xs,ys,R,eq,hf⟩ := dense_pair n (by omega) F nn all (by omega) d hd short
  obtain ⟨G,ng,k',all',prof⟩ := join f (fun u v => by simp [f,Nat.dist_comm]) F nn x y xs ys R eq
  exact ⟨G,ng,k',all'.trans all,by rwa [show f x y=d from hf] at prof⟩

/-- Read a one-path forest back as the permutation and length list in the
original Lean statement; the final vertex is visited, with no closing edge. -/
theorem singleton_permutation (n : ℕ) (P : List (Fin n))
    (all : (P:Multiset (Fin n))=univ.val) (f : Fin n→Fin n→ℕ) :
    ∃ p : Equiv.Perm (Fin n), List.ofFn (fun k : Fin (n-1) =>
        f (p ⟨k.val,by omega⟩) (p ⟨k.val+1,by omega⟩)) = P.zipWith f P.tail := by
  have len : P.length=n := by simpa using congrArg Multiset.card all
  have nd : P.Nodup := by change (P:Multiset (Fin n)).Nodup;rw [all];exact univ.nodup
  let g (i : Fin n) := P.get (Fin.cast len.symm i)
  have inj : Function.Injective g := (List.nodup_iff_injective_get.mp nd).comp (Fin.cast_injective _)
  let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,List.ext_getElem (by simp [len]) ?_⟩
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem_zipWith,List.getElem_tail]
  rfl
/-- Complete a path forest to an unrestricted Hamiltonian path. The old
label multiset is retained as a submultiset. -/
theorem finish_forest (n : ℕ) (f : Fin n→Fin n→ℕ) (sym : ∀ x y,f x y=f y x)
    (F : Multiset (List (Fin n))) (pos : 0<F.card) (nn : []∉F)
    (full : F.bind (fun l => (l:Multiset (Fin n)))=univ.val) :
    ∃ P : List (Fin n), (P:Multiset (Fin n))=univ.val ∧
      F.bind (fun l => (l.zipWith f l.tail : Multiset ℕ))≤(P.zipWith f P.tail : Multiset ℕ) := by
  classical
  generalize eq : F.card=k
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases one : F.card=1
    · obtain ⟨P,rfl⟩ := Multiset.card_eq_one.mp one
      exact ⟨P,by simpa using full,by simp⟩
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    obtain ⟨T,eqT⟩ := Multiset.exists_cons_of_mem ha
    have tpos : 0<T.card := by have v := congrArg Multiset.card eqT;simp at v;omega
    obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp tpos
    obtain ⟨R,eqR⟩ := Multiset.exists_cons_of_mem hb
    cases a with
    | nil => exact (nn ha).elim
    | cons x xs =>
      cases b with
      | nil => exact (nn (by simp [eqT,hb])).elim
      | cons y ys =>
        obtain ⟨G,ng,sg,vg,eg⟩ := join f sym F nn x y xs ys R (by rw [eqT,eqR])
        obtain ⟨P,perm,sub⟩ := ih G.card (by omega) G (by omega) ng (vg.trans full) rfl
        refine ⟨P,perm,le_trans ?_ sub⟩
        rw [eg];exact Multiset.le_cons_self _ _

/-- A stronger partial realization: any list of up to ⌈n/2⌉ admissible
chord lengths occurs, with multiplicity, in one Hamiltonian path. -/
theorem half_hamiltonian (n : ℕ) (hn : 3≤n) (L : List ℕ)
    (small : L.length≤(n+1)/2) (legal : ∀ d∈L,0<d ∧ d≤n/2) :
    let f (x y : Fin n) := min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)
    ∃ p : Equiv.Perm (Fin n), (L:Multiset ℕ)≤(List.ofFn (fun k : Fin (n-1) =>
      f (p ⟨k.val,by omega⟩) (p ⟨k.val+1,by omega⟩)) : Multiset ℕ) := by
  intro f
  obtain ⟨F,nn,size,full,labels⟩ := half_profile n hn L small legal
  obtain ⟨P,all,sub⟩ := finish_forest n f (fun u v => by simp [f,Nat.dist_comm]) F (by omega) nn full
  obtain ⟨p,hp⟩ := singleton_permutation n P all f
  refine ⟨p,?_⟩
  rw [hp,← labels]
  exact sub

/-- Two seven-vertex examples where even arbitrary reversal of the current
paths cannot expose length three. Repartitioning the same vertices and labels
does expose it. The three-path example is immediately below the dense range. -/
theorem examples_seven :
    let f (x y : Fin 7) := min (Nat.dist x.val y.val) (7-Nat.dist x.val y.val)
    let e (l : List (Fin 7)) : Multiset ℕ := l.zipWith f l.tail
    (∀ x∈([0,1] : List (Fin 7)),∀ y∈([2,6] : List (Fin 7)), f x y≠3) ∧ f 0 1≠3 ∧
    (∀ y∈([1,5] : List (Fin 7)),f 0 y≠3) ∧
    e [1,2,3,4,6,5]=e [0,1,2]+e [3,4,6,5] ∧
    e [2,3,5,4,6]=e [0,1,2]+e [3,5]+e [4,6] ∧ f 0 3=3 := by decide
end ChordForests

namespace OMA.R_oeis_a030077_R1_H2_R1
open Finset ChordForests

/-- The last join: expose a prescribed missing chord by reorienting or repartitioning two paths without changing the existing length counts. -/
def H1 : Prop :=
  ∀ (n : ℕ), n.Prime → 3≤n →
  let f (x y : Fin n) := min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)
  let labels (l : List (Fin n)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin n)) : Multiset (Fin n) := l
  ∀ F : Multiset (List (Fin n)), []∉F → F.bind vertices=univ.val → F.card=2 →
  ∀ d : ℕ, 0<d → d≤n/2 →
    (¬ ∃ x y : Fin n,∃ xs ys : List (Fin n), ∃ R,
      F=(x::xs) ::ₘ (y::ys) ::ₘ R ∧ f x y=d) →
    ∃ x y : Fin n,∃ xs ys : List (Fin n),∃ R : Multiset (List (Fin n)),
      let G := (x::xs) ::ₘ (y::ys) ::ₘ R
      []∉G ∧ G.card=F.card ∧ G.bind vertices=univ.val ∧ G.bind labels=F.bind labels ∧ f x y=d

/-- Sparse forests with at least three components. Preserve the number of paths and the label inventory while exposing the requested next chord. -/
def H2 : Prop :=
  ∀ (n : ℕ), n.Prime → 3≤n →
  let f (x y : Fin n) := min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)
  let labels (l : List (Fin n)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin n)) : Multiset (Fin n) := l
  ∀ F : Multiset (List (Fin n)), []∉F → F.bind vertices=univ.val → 3≤F.card → 2*F.card≤n →
  ∀ d : ℕ, 0<d → d≤n/2 →
    (¬ ∃ x y : Fin n,∃ xs ys : List (Fin n), ∃ R,
      F=(x::xs) ::ₘ (y::ys) ::ₘ R ∧ f x y=d) →
    ∃ x y : Fin n,∃ xs ys : List (Fin n),∃ R : Multiset (List (Fin n)),
      let G := (x::xs) ::ₘ (y::ys) ::ₘ R
      []∉G ∧ G.card=F.card ∧ G.bind vertices=univ.val ∧ G.bind labels=F.bind labels ∧ f x y=d

theorem main : H1 → H2 → OMA.R_oeis_a030077_R1.H2 := by
  classical
  intro two sparse n prime hn prof _
  let f (x y : Fin n) := min (Nat.dist x.val y.val) (n-Nat.dist x.val y.val)
  let labels (l : List (Fin n)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin n)) : Multiset (Fin n) := l
  have sym (x y : Fin n) : f x y=f y x := by simp [f,Nat.dist_comm]
  let L : List ℕ := (prof.val.map (fun i => i.val+1)).toList
  have list_eq : (L:Multiset ℕ)=prof.val.map (fun i => i.val+1) := Multiset.coe_toList _
  have len : L.length=n-1 := by simpa [prof.property] using congrArg Multiset.card list_eq
  have legal : ∀ d∈L,0<d ∧ d≤n/2 := by
    intro d h
    have mem : d∈(L:Multiset ℕ) := h
    rw [list_eq] at mem
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp mem
    omega
  have advance (F : Multiset (List (Fin n))) (nn : []∉F) (all : F.bind vertices=univ.val)
      (_ : n-F.card<n-1) (k : 1<F.card) (d : ℕ) (hd : 0<d) (short : d≤n/2) :
      ∃ G : Multiset (List (Fin n)), []∉G ∧ G.card+1=F.card ∧ G.bind vertices=univ.val ∧
        G.bind labels=d ::ₘ F.bind labels := by
    have finish (T : Multiset (List (Fin n))) (nt : []∉T) (sz : T.card=F.card)
        (full : T.bind vertices=univ.val) (same : T.bind labels=F.bind labels)
        (x y : Fin n) (xs ys : List (Fin n)) (R) (eq : T=(x::xs) ::ₘ (y::ys) ::ₘ R) (hit : f x y=d) :
        ∃ G : Multiset (List (Fin n)), []∉G ∧ G.card+1=F.card ∧ G.bind vertices=univ.val ∧
          G.bind labels=d ::ₘ F.bind labels := by
      obtain ⟨G,ng,k',full',inv⟩ := join f sym T nt x y xs ys R eq
      exact ⟨G,ng,k'.trans sz,full'.trans full,by change G.bind labels=f x y ::ₘ T.bind labels at inv; rwa [hit,same] at inv⟩
    by_cases hit : ∃ x y : Fin n,∃ xs ys : List (Fin n),∃ R,
        F=(x::xs) ::ₘ (y::ys) ::ₘ R ∧ f x y=d
    · obtain ⟨x,y,xs,ys,R,eq,dist⟩ := hit
      exact finish F nn rfl all rfl x y xs ys R eq dist
    have sm : 2*F.card≤n := by
      by_contra! h
      exact hit (dense_pair n (by omega) F nn all h d hd short)
    by_cases k2 : F.card=2
    · obtain ⟨x,y,xs,ys,R,nt,sz,full,same,dist⟩ := two n prime hn F nn all k2 d hd short hit
      exact finish _ nt sz full same x y xs ys R rfl dist
    · obtain ⟨x,y,xs,ys,R,nt,sz,full,same,dist⟩ := sparse n prime hn F nn all (by omega) sm d hd short hit
      exact finish _ nt sz full same x y xs ys R rfl dist
  obtain ⟨F,_,sz,full,same⟩ := grow n (n-1) (by omega) f advance L len.le legal
  obtain ⟨P,rfl⟩ := Multiset.card_eq_one.mp (show F.card=1 by omega)
  simp only [Multiset.singleton_bind] at full same
  obtain ⟨p,hp⟩ := singleton_permutation n P full f
  refine ⟨p,?_⟩
  change (List.ofFn (fun k : Fin (n-1) => f (p ⟨k.val,by omega⟩) (p ⟨k.val+1,by omega⟩)) : Multiset ℕ) = _
  rw [hp,same,list_eq]

end OMA.R_oeis_a030077_R1_H2_R1
