import OMAStatements.S_mo_440608
import Mathlib

/-!
A finite witness prescribes a predecessor and a successor at each tested
vertex. Internal links must agree in both directions and increase an integer
rank. The rank excludes finite cycles. Only neighbors of the tested set can
occur, and only the relative order of the finite set of ranks matters.

The compactness observation on MathOverflow is due to bof. We keep the
acyclicity constraint explicit. The orbit indexing uses the same permutation
viewpoint described in the desk notes of @samuelmichelich. The implications
from a double-ray factor to the other two clauses are due to the questioner.
-/

-- Credit: @Deldor14
namespace OMA.R_mo_440608_R1
open SimpleGraph Finset
open scoped Classical
universe u

private def Routes {V : Type u} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (p q : V → V) (h : V → ℤ),
    (∀ v ∈ S, G.Adj v (p v) ∧ G.Adj v (q v) ∧ p v ≠ q v) ∧
    (∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v) ∧
    ∀ v ∈ S, ∀ w ∈ S, q v = w → h v < h w

private def Doubles {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c,i)) (e (c,i+1))

private theorem index_orbits {V : Type u} (f : Equiv.Perm V)
    (aper : ∀ x : V, ∀ n : ℕ, 0 < n → (f ^ n) x ≠ x) (G : SimpleGraph V)
    (step : ∀ x, G.Adj x (f x)) : Doubles G := by
  classical
  let r := Equiv.Perm.SameCycle.setoid f
  let C := Quotient r
  let π (x : V) : C := Quotient.mk r x
  let b (a : C) := Quotient.out a
  let ev (a : C × ℤ) := (f ^ a.2) (b a.1)
  have cls (a : C) (i : ℤ) : π ((f^i) (b a)) = a := by
    calc
      _ = π (b a) := Quotient.sound (Equiv.Perm.SameCycle.symm ⟨i,rfl⟩)
      _ = a := Quotient.out_eq _
  have free (x : V) {i j : ℤ} (lt : i < j) : (f^i) x ≠ (f^j) x := by
    intro eq
    let n := (j-i).toNat
    have pos : 0 < n := by dsimp [n]; omega
    have add : (n : ℤ) + i = j := by dsimp [n]; omega
    have fix : (f^n) ((f^i) x) = (f^j) x := by
      rw [← add,zpow_add,Equiv.Perm.mul_apply,zpow_natCast]
    exact aper _ n pos (fix.trans eq.symm)
  have inj : Function.Injective ev := by
    rintro ⟨a,i⟩ ⟨b',j⟩ eq
    have ab : a = b' := (cls a i).symm.trans ((congrArg π eq).trans (cls b' j))
    subst b'
    have ij : i = j := by
      rcases lt_trichotomy i j with l | e | l
      · exact (free (b a) l eq).elim
      · exact e
      · exact (free (b a) l eq.symm).elim
    subst j; rfl
  have sur : Function.Surjective ev := by
    intro x
    have same : f.SameCycle (b (π x)) x := Quotient.exact (Quotient.out_eq (π x))
    obtain ⟨i,hi⟩ := same
    exact ⟨(π x,i),hi⟩
  refine ⟨C,Equiv.ofBijective ev ⟨inj,sur⟩,?_⟩
  intro c i
  change G.Adj ((f^i) (b c)) ((f^(i+1)) (b c))
  rw [add_comm i 1,zpow_add,Equiv.Perm.mul_apply,zpow_one]
  exact step _

/-- The factor exists exactly when every finite test has consistent ranked routes. -/
theorem finite_routes_iff {V : Type u} (G : SimpleGraph V)
    (loc : ∀ v, (G.neighborSet v).Finite) : (∀ S, Routes G S) ↔ Doubles G := by
  classical
  constructor
  · intro test
    choose p q h ok using test
    let B (v : V) := G.neighborSet v
    let (v : V) : Finite (B v) := (loc v).to_subtype
    let opt (S : Finset V) (v : V) : B v × B v :=
      if hv : v ∈ S then (⟨p S v,((ok S).1 v hv).1⟩,⟨q S v,((ok S).1 v hv).2.1⟩)
      else (⟨p {v} v,((ok {v}).1 v (by simp)).1⟩,⟨q {v} v,((ok {v}).1 v (by simp)).2.1⟩)
    obtain ⟨sel,hsel⟩ := Finset.rado_selection opt
    let pred (v : V) : V := (sel v).1.val
    let succ (v : V) : V := (sel v).2.val
    have agree (S : Finset V) : ∃ T, S ⊆ T ∧ ∀ v ∈ S, pred v = p T v ∧ succ v = q T v := by
      obtain ⟨T,st,he⟩ := hsel S
      refine ⟨T,st,?_⟩
      intro v hv
      have eq := he v hv
      simp only [opt,dif_pos (st hv)] at eq
      exact ⟨congrArg (fun z : B v × B v => z.1.val) eq,congrArg (fun z : B v × B v => z.2.val) eq⟩
    have link (v w : V) : succ v = w ↔ pred w = v := by
      obtain ⟨T,sub,he⟩ := agree {v,w}
      have a : v ∈ ({v,w} : Finset V) := by simp
      have b : w ∈ ({v,w} : Finset V) := by simp
      rw [(he v a).2,(he w b).1]
      exact (ok T).2.1 v (sub a) w (sub b)
    let f : Equiv.Perm V := ⟨succ,pred,fun x => (link x _).mp rfl,fun x => (link _ x).mpr rfl⟩
    apply index_orbits f ?_ G (fun x => (sel x).2.property)
    intro x n pos eq
    let a (i : ℕ) := (f ^ i) x
    let S := (range (n+1)).image a
    obtain ⟨T,sub,he⟩ := agree S
    have mem {i : ℕ} (hi : i ≤ n) : a i ∈ S := mem_image_of_mem a (mem_range.mpr (by omega))
    have rise {i : ℕ} (hi : i < n) : h T (a i) < h T (a (i+1)) := by
      have next : succ (a i) = a (i+1) := by simp [a,pow_succ',Equiv.Perm.mul_apply,f]
      exact (ok T).2.2 _ (sub (mem hi.le)) _ (sub (mem (by omega))) ((he _ (mem hi.le)).2.symm.trans next)
    have up (m : ℕ) (hm : m ≤ n) : h T (a 0) ≤ h T (a m) := by
      induction m with
      | zero => rfl
      | succ m ih => exact le_trans (ih (by omega)) (rise (by omega : m < n)).le
    have bad := lt_of_le_of_lt (up (n-1) (by omega)) (rise (by omega : n-1 < n))
    have last : n-1+1=n := by omega
    rw [last] at bad
    simp [a,eq] at bad
  · rintro ⟨C,e,step⟩ S
    let atPos (v : V) (z : ℤ) := e ((e.symm v).1,(e.symm v).2+z)
    refine ⟨fun v => atPos v (-1),fun v => atPos v 1,fun v => (e.symm v).2,?_,?_,?_⟩
    · intro v _
      obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective v
      simp only [atPos,Equiv.symm_apply_apply]
      exact ⟨(by simpa [sub_eq_add_neg,add_assoc] using (step c (i-1)).symm),step c i,fun eq => by
        have := congrArg Prod.snd (e.injective eq); dsimp at this; omega⟩
    · intro v _ w _
      obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective v
      obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective w
      simp [atPos,Prod.ext_iff,eq_comm]; omega
    · intro v _ w _ eq
      rw [← eq]
      simp [atPos]

private def lines (C : Type u) : SimpleGraph (C × ℤ) where
  Adj x y := x.1 = y.1 ∧ (x.2+1=y.2 ∨ y.2+1=x.2)
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h => by rcases h.2 with he | he <;> omega⟩

private theorem lines_acyclic (C : Type u) : (lines C).IsAcyclic := by
  have bridge (c : C) (i : ℤ) : (lines C).IsBridge s((c,i),(c,i+1)) := by
    rw [isBridge_iff,reachable_iff_reflTransGen]
    let left (a : C × ℤ) := a.1 = c ∧ a.2 ≤ i
    have stays {a b : C × ℤ} (ha : left a)
        (edge : ((lines C).deleteEdges {s((c,i),(c,i+1))}).Adj a b) : left b := by
      obtain ⟨h,keep⟩ := deleteEdges_adj.mp edge
      obtain ⟨ab,up | down⟩ := h
      · refine ⟨ab ▸ ha.1,?_⟩
        by_contra! beyond
        have ha' := ha.2
        have eq1 : a = (c,i) := Prod.ext ha.1 (by dsimp; omega)
        have eq2 : b = (c,i+1) := Prod.ext (ab.symm.trans ha.1) (by dsimp; omega)
        exact keep (by simp [eq1,eq2])
      · exact ⟨ab.symm.trans ha.1,by have := ha.2; omega⟩
    intro reach
    have follow {v : C × ℤ} (h : Relation.ReflTransGen
        (((lines C).deleteEdges {s((c,i),(c,i+1))}).Adj) (c,i) v) : left v := by
      induction h with
      | refl => exact ⟨rfl,le_rfl⟩
      | tail _ step ih => exact stays ih step
    have bad : i+1 ≤ i := (follow reach).2
    omega
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro ⟨c,i⟩ ⟨d,j⟩ ⟨rfl,h⟩
  rcases h with eq | eq
  · change i+1=j at eq
    subst j; exact bridge c i
  · change j+1=i at eq
    subst i; rw [Sym2.eq_swap]; exact bridge c j

private theorem consequences {V : Type u} (G : SimpleGraph V) (con : G.Connected) (ds : Doubles G) :
    (∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
    ∃ (D : Type u) (j : D × ℕ ≃ V), ∀ d i, G.Adj (j (d,i)) (j (d,i+1)) := by
  obtain ⟨C,e,step⟩ := ds
  let L := (lines C).comap e.symm
  have transport (a b : C × ℤ) (h : (lines C).Adj a b) : L.Adj (e a) (e b) := by
    simpa [L,SimpleGraph.comap] using h
  have le : L ≤ G := by
    intro x y he
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective y
    change (lines C).Adj (e.symm (e (c,i))) (e.symm (e (d,j))) at he
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    obtain ⟨rfl,h | h⟩ := he
    · change i+1=j at h; subst j; exact step c i
    · change j+1=i at h; subst i; exact (step c j).symm
  obtain ⟨T,lt,tg,tree⟩ := con.exists_isTree_le_of_le_of_isAcyclic le
    ((lines_acyclic C).of_comap e.symm.toEmbedding)
  refine ⟨⟨T,tg,tree,?_⟩,?_⟩
  · intro x unique
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    have a := lt (transport (c,i) (c,i+1) ⟨rfl,Or.inl rfl⟩)
    have b := lt (transport (c,i) (c,i-1) ⟨rfl,Or.inr (by dsimp; omega)⟩)
    have eq := congrArg Prod.snd (e.injective (unique.unique a b))
    dsimp at eq; omega
  · let split : Bool × ℕ ≃ ℤ :=
      { toFun := fun x => if x.1 then (x.2 : ℤ) else Int.negSucc x.2
        invFun := fun z => match z with | .ofNat n => (true,n) | .negSucc n => (false,n)
        left_inv := by rintro ⟨b,n⟩; cases b <;> rfl
        right_inv := by rintro (n|n) <;> rfl }
    let iso := ((Equiv.prodAssoc C Bool ℕ).trans ((Equiv.refl C).prodCongr split)).trans e
    refine ⟨C × Bool,iso,?_⟩
    rintro ⟨c,b⟩ n
    cases b
    · change G.Adj (e (c,Int.negSucc n)) (e (c,Int.negSucc (n+1)))
      have eq : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      simpa only [eq] using (step c (Int.negSucc (n+1))).symm
    · exact step c n

private def Ports {V : Type u} (G : SimpleGraph V) (S : Finset V) (p q : V → V) : Prop :=
  (∀ v ∈ S, G.Adj v (p v) ∧ G.Adj v (q v) ∧ p v ≠ q v) ∧
  ∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v

private def NoReturn {V : Type u} (S : Finset V) (q : V → V) (r : ℕ) : Prop :=
  ∀ v ∈ S, ∀ j, 0 < j → j ≤ r → (∀ i < j, q^[i] v ∈ S) → q^[j] v ≠ v

private theorem no_two {V : Type u} {G : SimpleGraph V} {S : Finset V} {p q : V → V}
    (ok : Ports G S p q) : NoReturn S q 2 := by
  intro v hv j hj bound inside fix
  interval_cases j
  · exact (ok.1 v hv).2.1.ne (by simpa using fix.symm)
  · have w : q v ∈ S := by simpa using inside 1 (by decide)
    have back : q (q v) = v := fix
    exact (ok.1 v hv).2.2 ((ok.2 _ w _ hv).mp back)

/-- A path which has not exited after |S| steps would repeat a vertex. The
first exit time provides an integer rank increasing on all internal links. -/
private theorem ranked_of_no_return {V : Type u} {G : SimpleGraph V} {S : Finset V} {p q : V → V}
    (ok : Ports G S p q) (nr : NoReturn S q S.card) : Routes G S := by
  classical
  have exits (v : V) : ∃ n : ℕ, q^[n] v ∉ S := by
    by_contra! stays
    let a (i : ℕ) := q^[i] v
    obtain ⟨i,hi,j,hj,diff,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (S.card+1)) (t := S) (f := a) (by simp) (fun n _ => stays n)
    have collide {i j : ℕ} (lt : i < j) (bound : j ≤ S.card) (eq : a i = a j) : False := by
      apply nr (a i) (stays _) (j-i) (by omega) (by omega) ?_ ?_
      · intro t _
        dsimp [a]
        rw [← Function.iterate_add_apply]; exact stays _
      · dsimp [a] at eq ⊢
        rw [← Function.iterate_add_apply,show j-i+i=j by omega]; exact eq.symm
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne diff with l | l
    · exact collide l (by omega) eq
    · exact collide l (by omega) eq.symm
  let d (v : V) := Nat.find (exits v)
  refine ⟨p,q,fun v => -(d v : ℤ),ok.1,ok.2,?_⟩
  rintro v hv _ _ rfl
  have first : q^[d v] v ∉ S := Nat.find_spec (exits v)
  have pos : 0 < d v := by
    by_contra! z
    have : d v = 0 := by omega
    simp [this,hv] at first
  have found : q^[d v - 1] (q v) ∉ S := by
    rw [← Function.iterate_succ_apply,show (d v-1).succ = d v by omega]; exact first
  have le : d (q v) ≤ d v - 1 := Nat.find_min' (exits (q v)) found
  change -(d v : ℤ) < -(d (q v) : ℤ)
  omega

/-- Finite cyclic labels suffice, for example labels pulled back from a model
with a long Hamiltonian cycle and unique neighbor lifts of its two cycle edges.
The model and labels may vary from one test set to the next. -/
theorem factor_of_cyclic_labels {V : Type u} (G : SimpleGraph V) (loc : ∀ v, (G.neighborSet v).Finite)
    (models : ∀ S : Finset V, ∃ (m : ℕ) (l : V → ZMod (m+3)), S.card < m+3 ∧
      ∀ v ∈ S, (∃! w, G.Adj v w ∧ l v = l w + 1) ∧ (∃! w, G.Adj v w ∧ l w = l v + 1)) :
    Doubles G := by
  classical
  apply (finite_routes_iff G loc).mp
  intro S
  obtain ⟨m,l,bound,opts⟩ := models S
  let p (v : V) := if hv : v ∈ S then ((opts v hv).1.exists).choose else v
  let q (v : V) := if hv : v ∈ S then ((opts v hv).2.exists).choose else v
  have pp (v : V) (hv : v ∈ S) : G.Adj v (p v) ∧ l v = l (p v) + 1 := by
    simpa [p,hv] using ((opts v hv).1.exists).choose_spec
  have qq (v : V) (hv : v ∈ S) : G.Adj v (q v) ∧ l (q v) = l v + 1 := by
    simpa [q,hv] using ((opts v hv).2.exists).choose_spec
  apply ranked_of_no_return (p := p) (q := q)
  · constructor
    · intro v hv
      refine ⟨(pp v hv).1,(qq v hv).1,?_⟩
      intro eq
      have a := (pp v hv).2
      rw [eq,(qq v hv).2] at a
      have z : ((2 : ℕ) : ZMod (m+3)) = 0 := by linear_combination -a
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
      omega
    · intro v hv w hw
      constructor
      · rintro rfl
        exact (opts _ hw).1.unique (pp _ hw) ⟨(qq _ hv).1.symm,(qq _ hv).2⟩
      · rintro rfl
        exact (opts _ hv).2.unique (qq _ hv) ⟨(pp _ hw).1.symm,(pp _ hw).2⟩
  · intro v hv j pos le inside eq
    have count (i : ℕ) (hi : i ≤ j) : l (q^[i] v) = l v + i := by
      induction i with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply',(qq _ (inside _ (by omega))).2,ih (by omega)]; push_cast; abel
    have he := count j le_rfl
    rw [eq] at he
    have z : (j : ZMod (m+3)) = 0 := by linear_combination -he
    have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega

private theorem countable_connected {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (con : G.Connected) (loc : ∀ v, (G.neighborSet v).Finite) : Countable V := by
  classical
  let root : V := Classical.arbitrary _
  let F : ℕ → Finset V := Nat.rec {root} (fun _ A => A ∪ A.biUnion (fun v => (loc v).toFinset))
  have all (v : V) : ∃ n, v ∈ F n := by
    have reach := (reachable_iff_reflTransGen _ _).mp (con.preconnected root v)
    induction reach with
    | refl => exact ⟨0,mem_singleton_self _⟩
    | tail _ adj ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,mem_union_right _ (mem_biUnion.mpr ⟨_,hn,(Set.Finite.mem_toFinset _).mpr adj⟩)⟩
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ => (F n).finite_toSet.countable)).mono
  intro v _
  obtain ⟨n,hn⟩ := all v
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

/-- Find two compatible, distinct adjacent choices at every vertex of a finite
patch. Interior directed cycles of length at least three are allowed. -/
def H1 : Prop := ∀ (G : SimpleGraph ℕ), G.Connected →
  (∀ v, (G.neighborSet v).Finite) → (∀ v w, ∃ f : G ≃g G, f v = w) →
  ∀ S : Finset ℕ, ∃ p q : ℕ → ℕ,
    (∀ v ∈ S, G.Adj v (p v) ∧ G.Adj v (q v) ∧ p v ≠ q v) ∧
    ∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v

/-- When r+1 is the shortest possible remaining return length, replace the
local assignment to rule out that length as well. Only lengths up to |S|
need to be considered, and the functions are tested on S and its neighbors. -/
def H2 : Prop := ∀ (G : SimpleGraph ℕ), G.Connected →
  (∀ v, (G.neighborSet v).Finite) → (∀ v w, ∃ f : G ≃g G, f v = w) →
  ∀ (S : Finset ℕ) (r : ℕ), 2 ≤ r → r < S.card → ∀ p q : ℕ → ℕ,
  (∀ v ∈ S, G.Adj v (p v) ∧ G.Adj v (q v) ∧ p v ≠ q v) →
  (∀ v ∈ S, ∀ w ∈ S, q v = w ↔ p w = v) →
  (∀ v ∈ S, ∀ j, 0 < j → j ≤ r → (∀ i < j, q^[i] v ∈ S) → q^[j] v ≠ v) →
  (∃ v ∈ S, (∀ i < r+1, q^[i] v ∈ S) ∧ q^[r+1] v = v) →
  ∃ p' q' : ℕ → ℕ, (∀ v ∈ S, G.Adj v (p' v) ∧ G.Adj v (q' v) ∧ p' v ≠ q' v) ∧
    (∀ v ∈ S, ∀ w ∈ S, q' v = w ↔ p' w = v) ∧
    ∀ v ∈ S, ∀ j, 0 < j → j ≤ r+1 → (∀ i < j, q'^[i] v ∈ S) → q'^[j] v ≠ v

theorem main : H1 → H2 → type_of% @OMA.S_mo_440608.main := by
  intro base improve V _ G con loc trans
  have ranked (J : SimpleGraph ℕ) (jc : J.Connected) (jl : ∀ v, (J.neighborSet v).Finite)
      (jt : ∀ v w, ∃ f : J ≃g J, f v = w) (S : Finset ℕ) : Routes J S := by
    obtain ⟨p,q,a,b⟩ := base J jc jl jt S
    have ok : Ports J S p q := ⟨a,b⟩
    have base2 := no_two ok
    have go (r : ℕ) (bound : r ≤ S.card) : ∃ p' q', Ports J S p' q' ∧ NoReturn S q' r := by
      induction r with
      | zero => exact ⟨p,q,ok,fun _ _ _ pos le => (by omega : False).elim⟩
      | succ r ih =>
        by_cases small : r+1 ≤ 2
        · exact ⟨p,q,ok,fun _ hv j pos le => base2 _ hv j pos (le.trans small)⟩
        obtain ⟨p',q',ok',nr⟩ := ih (by omega)
        by_cases hit : ∃ v ∈ S, (∀ i < r+1, q'^[i] v ∈ S) ∧ q'^[r+1] v = v
        · obtain ⟨a',b',pa,li,nr'⟩ := improve J jc jl jt S r (by omega) (by omega)
            p' q' ok'.1 ok'.2 nr hit
          exact ⟨a',b',⟨pa,li⟩,nr'⟩
        · refine ⟨p',q',ok',?_⟩
          intro v hv j pos le inside eq
          rcases Nat.lt_or_eq_of_le le with lt | rfl
          · exact nr v hv j pos (by omega) inside eq
          · exact hit ⟨v,hv,inside,eq⟩
    obtain ⟨a',b',ok',nr'⟩ := go S.card le_rfl
    exact ranked_of_no_return ok' nr'
  classical
  let _ : Countable V := countable_connected G con loc
  let e : ℕ ≃ V := Classical.choice inferInstance
  let J := G.comap e
  let iso : J ≃g G := SimpleGraph.Iso.comap e G
  have jl (n : ℕ) : (J.neighborSet n).Finite := by
    let _ : Finite (G.neighborSet (iso n)) := (loc (iso n)).to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (iso.mapNeighborSet n).symm)
  have jt (x y : ℕ) : ∃ f : J ≃g J, f x = y := by
    obtain ⟨a,ha⟩ := trans (e x) (e y)
    refine ⟨(iso.trans a).trans iso.symm,?_⟩
    change e.symm (a (e x)) = y
    simp [ha]
  have ds : Doubles G := by
    apply (finite_routes_iff G loc).mp
    intro S
    let U := S.map e.symm.toEmbedding
    obtain ⟨p,q,h,ab,l,r⟩ := ranked J (iso.connected_iff.mpr con) jl jt U
    have m (v : V) (hv : v ∈ S) : e.symm v ∈ U := mem_map_of_mem _ hv
    refine ⟨fun v => e (p (e.symm v)),fun v => e (q (e.symm v)),fun v => h (e.symm v),?_,?_,?_⟩
    · intro v hv
      have a := ab _ (m v hv)
      exact ⟨by simpa [J,SimpleGraph.comap] using a.1,by simpa [J,SimpleGraph.comap] using a.2.1,
        fun eq => a.2.2 (e.injective eq)⟩
    · intro v hv w hw
      simpa only [← Equiv.eq_symm_apply] using l _ (m v hv) _ (m w hw)
    · intro v hv w hw eq
      exact r _ (m v hv) _ (m w hw) (e.eq_symm_apply.mpr eq)
  obtain ⟨tree,rays⟩ := consequences G con ds
  exact ⟨tree,rays,ds⟩

end OMA.R_mo_440608_R1
