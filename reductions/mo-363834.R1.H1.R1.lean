import OMAReductions.R_mo_363834_R1

/-! Distinct adjacent sums for cyclic subsets. Alternate between the lower and upper
halves of a sorted list of residues. The numerical interval containing every edge
sum has length smaller than the modulus, including the closing edge. -/
namespace OMA.R_mo_363834_R1_H1_R1
open Finset
private def pos (n i : ℕ) : ℕ := if i%2=0 then i/2 else (n+1)/2+i/2
private def undo (n j : ℕ) : ℕ := if j<(n+1)/2 then 2*j else 2*(j-(n+1)/2)+1
private theorem pos_lt {n i : ℕ} (hi : i<n) : pos n i<n := by
  unfold pos
  split <;> omega
private def shuffle (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨pos n i.val,pos_lt i.isLt⟩
  invFun j := ⟨undo n j.val,by have := j.isLt; unfold undo; split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change undo n (pos n i.val) = i.val
    have := i.isLt
    unfold undo pos
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    change pos n (undo n j.val) = j.val
    have := j.isLt
    unfold pos undo
    split_ifs <;> omega

private def Sorted (n M : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i j, i<j → j<n → p i<p j) ∧ ∀ i, i<n → p i<M
private def edge (p : ℕ → ℕ) (n i : ℕ) := p (pos n i)+p (pos n (i+1))
private def close (p : ℕ → ℕ) (n : ℕ) := p (pos n (n-1))+p 0
private def cyc (p : ℕ → ℕ) (n i : ℕ) := if i+1<n then edge p n i else close p n

private theorem next_index {n : ℕ} (i : Fin n) : (finRotate n i).val =
    if i.val+1<n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [coe_finRotate]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem edge_mono {n M : ℕ} {p : ℕ → ℕ} (hp : Sorted n M p) :
    StrictMono (fun i : Fin (n-1) => edge p n i.val) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ m =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hi := i.isLt
      have b : pos (m+2) i.val < pos (m+2) (i.val+2) := by unfold pos; split_ifs <;> omega
      have val := hp.1 _ _ b (pos_lt (by omega))
      change p (pos (m+2) i.val) + p (pos (m+2) (i.val+1)) <
        p (pos (m+2) (i.val+1)) + p (pos (m+2) (i.val+1+1))
      rw [show i.val+1+1=i.val+2 by omega]
      omega

private theorem sorted_le {n M : ℕ} {p : ℕ → ℕ} (hp : Sorted n M p) {i j : ℕ}
    (h : i≤j) (hj : j<n) : p i≤p j :=
  (lt_or_eq_of_le h).elim (fun h => (hp.1 _ _ h hj).le) (fun e => e ▸ le_rfl)

private theorem interval {n M : ℕ} {p : ℕ → ℕ} (hn : 3≤n) (hp : Sorted n M p)
    {i : ℕ} (hi : i<n) : p 0+p (n/2) ≤ cyc p n i ∧ cyc p n i ≤ p (n-1)+p (n/2) := by
  have half : n/2<n := by omega
  have last : n-1<n := by omega
  have pair (a b : ℕ) (ha : a≤n/2) (hb : n/2≤b) (hc : b<n) :
      p 0+p (n/2) ≤ p a+p b ∧ p a+p b ≤ p (n-1)+p (n/2) := by
    have := sorted_le hp (Nat.zero_le a) (ha.trans_lt half)
    have := sorted_le hp ha half
    have := sorted_le hp hb hc
    have := sorted_le hp (show b≤n-1 by omega) last
    omega
  unfold cyc
  split
  next h =>
    unfold edge
    by_cases he : i%2=0
    · exact pair _ _ (by simp [pos,he]; omega)
        (by simp [pos,show (i+1)%2≠0 by omega]; omega) (pos_lt h)
    · rw [Nat.add_comm (p (pos n i))]
      exact pair (pos n (i+1)) (pos n i) (by simp [pos,show (i+1)%2=0 by omega]; omega)
        (by simp [pos,he]; omega) (pos_lt hi)
  next _ =>
    simp only [close, Nat.add_comm (p (pos n (n-1))) (p 0)]
    exact pair 0 (pos n (n-1)) (by omega) (by unfold pos; split_ifs <;> omega) (pos_lt last)

private theorem exact_sum {n M : ℕ} {p : ℕ → ℕ} (hn : 3≤n) (hp : Sorted n M p)
    {i j : Fin n} (h : cyc p n i.val ≡ cyc p n j.val [MOD M]) :
    cyc p n i.val = cyc p n j.val := by
  have h1 := interval hn hp i.isLt
  have h2 := interval hn hp j.isLt
  have h3 := hp.2 (n-1) (by omega)
  exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

private theorem no_collision_odd {n M : ℕ} {p : ℕ → ℕ} (hn : 3≤n) (hp : Sorted n M p)
    (ho : Odd n) {i : ℕ} (hi : i+1<n) : close p n < edge p n i := by
  obtain ⟨k,hk⟩ := ho
  have hc : pos n (n-1)=k := by unfold pos; split_ifs <;> omega
  have small := sorted_le hp (Nat.zero_le (pos n i)) (pos_lt (show i<n by omega))
  have small' := sorted_le hp (Nat.zero_le (pos n (i+1))) (pos_lt hi)
  unfold close edge
  rw [hc]
  by_cases h : i%2=0
  · have := hp.1 k (pos n (i+1)) (by unfold pos; split_ifs <;> omega) (pos_lt hi)
    omega
  · have := hp.1 k (pos n i) (by unfold pos; split_ifs <;> omega) (pos_lt (show i<n by omega))
    omega

private theorem collide_iff {n M : ℕ} {p : ℕ → ℕ} (hn : 3≤n) (hp : Sorted n M p) :
    Function.Injective (fun i : Fin n => cyc p n i.val % M) ↔
      ∀ i, i+1<n → edge p n i ≠ close p n := by
  constructor
  · intro hinj i hi he
    have e : (⟨i,by omega⟩ : Fin n) = ⟨n-1,by omega⟩ := hinj
      (by change cyc p n i % M = cyc p n (n-1) % M
          simp [cyc,hi,show ¬(n-1+1<n) by omega,he])
    have := congrArg Fin.val e
    dsimp at this
    omega
  · intro ok i j he
    have e := exact_sum (i:=i) (j:=j) hn hp he
    have hi := i.isLt
    have hj := j.isLt
    unfold cyc at e
    split_ifs at e with h1 h2 h2
    · have eq : (⟨i.val,by omega⟩ : Fin (n-1)) = ⟨j.val,by omega⟩ := (edge_mono hp).injective e
      exact Fin.ext (congrArg (fun x : Fin (n-1) => x.val) eq)
    · exact (ok _ h1 e).elim
    · exact (ok _ h2 e.symm).elim
    · apply Fin.ext; omega

private def Respect {G : Type} [AddCommGroup G] {A : Finset G} (e : Fin A.card ≃ A)
    (p : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
    p i.val+p j.val ≡ p k.val+p l.val [MOD M]

private theorem pair_index {n : ℕ} (hn : 3≤n) (p : ℕ → ℕ) (i : Fin n) :
    p ((shuffle n) i).val + p ((shuffle n) (finRotate n i)).val = cyc p n i.val := by
  change p (pos n i.val)+p (pos n (finRotate n i).val)=_
  rw [next_index]
  by_cases h : i.val+1<n
  · simp [cyc,edge,h]
  · have e : i.val=n-1 := by have := i.isLt; omega
    simp [cyc,e,close,pos,show ¬(n-1+1<n) by omega]

private theorem lift_order {G : Type} [AddCommGroup G] {A : Finset G}
    (hn : 3≤A.card) {M : ℕ} {p : ℕ → ℕ} {e : Fin A.card ≃ A}
    (hr : Respect e p M) (hi : Function.Injective (fun i : Fin A.card => cyc p A.card i.val % M)) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  refine ⟨(shuffle A.card).trans e,?_⟩
  intro i j h
  have key := hr _ _ _ _ h
  rw [pair_index hn p i,pair_index hn p j] at key
  exact hi key

private theorem canonical {G : Type} [AddCommGroup G] [Fintype G] (hg : IsAddCyclic G)
    (A : Finset G) : ∃ (M : ℕ) (e : Fin A.card ≃ A) (p : ℕ → ℕ),
      M=Nat.card G ∧ Sorted A.card M p ∧ Respect e p M := by
  classical
  let M := Nat.card G
  letI : NeZero M := ⟨by dsimp [M]; exact Nat.card_pos.ne'⟩
  let z := (zmodAddCyclicAddEquiv hg).symm
  let lab (x : A) := (z x.val).val
  have inj : Function.Injective lab := fun x y h => Subtype.ext (z.injective (ZMod.val_injective M h))
  letI := LinearOrder.lift' lab inj
  let order := monoEquivOfFin A (Fintype.card_coe A)
  let e := order.toEquiv
  let p (i : ℕ) := if hi : i<A.card then lab (e ⟨i,hi⟩) else 0
  have val (i : Fin A.card) : p i.val=lab (e i) := dif_pos i.isLt
  refine ⟨M,e,p,rfl,⟨?_,?_⟩,?_⟩
  · intro i j hij hj
    have h := order.strictMono (show (⟨i,by omega⟩ : Fin A.card)<⟨j,hj⟩ from hij)
    change lab (e ⟨i,by omega⟩) < lab (e ⟨j,hj⟩) at h
    simpa only [p,dif_pos (show i<A.card by omega),dif_pos hj] using h
  · intro i hi
    simp only [p,dif_pos hi]
    exact ZMod.val_lt _
  · intro i j k l h
    rw [val,val,val,val]
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    simpa only [Nat.cast_add,lab,ZMod.natCast_zmod_val,map_add] using congrArg z h

/-- All odd-cardinality subsets of a finite cyclic group have a rainbow cycle.
The order of the ambient group is unrestricted. -/
theorem cyclic_odd {G : Type} [AddCommGroup G] [Fintype G] (hg : IsAddCyclic G)
    (A : Finset G) (hn : 3≤A.card) (ho : Odd A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  obtain ⟨M,e,p,_,hp,hr⟩ := canonical hg A
  exact lift_order hn hr ((collide_iff hn hp).2 (fun _ hi => (no_collision_odd hn hp ho hi).ne'))

private def extVal (p : ℕ → ℕ) (n M i : ℕ) := p (i%n)+(i/n)*M
private theorem ext_period {p : ℕ → ℕ} {n M : ℕ} (hn : 0<n) (i : ℕ) :
    extVal p n M (i+n) = extVal p n M i + M := by
  simp [extVal,Nat.add_div_right _ hn,Nat.add_mul,Nat.add_assoc]

private theorem ext_mono {p : ℕ → ℕ} {n M : ℕ} (hn : 0<n) (hp : Sorted n M p) :
    StrictMono (extVal p n M) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hm := Nat.mod_lt i hn
  have de := Nat.mod_add_div i n
  by_cases h : i%n+1<n
  · have eq : i+1=(i%n+1)+n*(i/n) := by omega
    rw [eq]; unfold extVal
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt h,zero_add]
    have := hp.1 (i%n) (i%n+1) (by omega) h
    omega
  · have eq : i+1=n*(i/n+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    rw [eq]; unfold extVal
    simp only [Nat.mul_mod_right,Nat.mul_div_cancel_left _ hn, Nat.add_mul,one_mul]
    have := hp.2 _ hm
    omega

private def Sums (n M : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ f : Equiv.Perm (Fin n),
    Function.Injective (fun i => (p (f i).val+p (f (finRotate n i)).val)%M)

private theorem anti_stride {n M h : ℕ} (hn : n=2*h) (hh : 1≤h) {p : ℕ → ℕ}
    (hp : Sorted n M p) (cop : n.Coprime (h+1))
    (different : ∀ i<h, extVal p n M (i+1)-extVal p n M i ≠
      extVal p n M (i+h+1)-extVal p n M (i+h)) : Sums n M p := by
  have npos : 0<n := by omega
  let v := extVal p n M
  have inc : StrictMono v := ext_mono npos hp
  have per (i : ℕ) : v (i+n)=v i+M := ext_period npos i
  let w (i : ℕ) := v i+v (i+(h+1))
  have iw : StrictMono w := fun i j he => Nat.add_lt_add (inc he) (inc (by omega))
  have wp (i : ℕ) : w (i+n)=w i+2*M := by
    dsimp [w]; rw [show i+n+(h+1)=i+(h+1)+n by omega,per,per]; omega
  have steps {i j : ℕ} (lt : i<j) (jb : j<n) (same : w i ≡ w j [MOD M]) : False := by
    have low := iw lt
    have high := iw (show j < i + n by omega)
    rw [wp] at high
    have low' := same.add_le_of_lt low
    have congr : w j ≡ w i+M [MOD M] := same.symm.trans Nat.add_modEq_right.symm
    have exact' := congr.le_of_lt_add (by omega)
    have eq : w j=w i+M := by omega
    have pre : w (i+h-1)<w i+M := by
      dsimp [w]
      rw [show i+h-1+(h+1)=i+n by omega,per]
      have := inc (show i + h - 1 < i + (h+1) by omega)
      omega
    have post : w i+M<w (i+h+1) := by
      dsimp [w]
      rw [show i+h+1+(h+1)=(i+2)+n by omega,per]
      rw [show i+h+1=i+(h+1) by omega]
      have := inc (show i < i + 2 by omega)
      omega
    have pin : j=i+h := by
      have p1 := iw.lt_iff_lt.mp (show w (i+h-1)<w j by omega)
      have p2 := iw.lt_iff_lt.mp (show w j<w (i+h+1) by omega)
      omega
    subst j
    dsimp [w] at eq
    rw [show i+h+(h+1)=(i+1)+n by omega,per] at eq
    apply different i (by omega)
    change v (i+1)-v i=v (i+h+1)-v (i+h)
    rw [show i+h+1=i+(h+1) by omega]
    omega
  let f (i : Fin n) : Fin n := ⟨((h+1)*i.val)%n,Nat.mod_lt _ npos⟩
  have fi : Function.Injective f := by
    intro i j he
    have same : (h+1)*i.val ≡ (h+1)*j.val [MOD n] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop same).eq_of_lt_of_lt i.isLt j.isLt)
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi)
  have vn (k : ℕ) : v k ≡ p (k%n) [MOD M] := by simp [v,extVal,Nat.ModEq]
  have next (i : Fin n) : (f (finRotate n i)).val=((f i).val+(h+1))%n := by
    change ((h+1)*(finRotate n i).val)%n=(((h+1)*i.val)%n+(h+1))%n
    rw [Nat.mod_add_mod]
    have hr : (finRotate n i).val ≡ i.val+1 [MOD n] := by
      rw [next_index]; split
      · exact Nat.ModEq.rfl
      · have : i.val+1=n := by have := i.isLt; omega
        rw [this]; exact Nat.modulus_modEq_zero.symm
    simpa only [Nat.ModEq,Nat.mul_add,Nat.mul_one] using hr.mul_left (h+1)
  have represent (i : Fin n) : w (f i).val ≡ p (f i).val+p (f (finRotate n i)).val [MOD M] := by
    simpa only [w,Nat.mod_eq_of_lt (f i).isLt,next] using (vn (f i).val).add (vn ((f i).val+(h+1)))
  refine ⟨e,?_⟩
  intro i j he
  have same := (represent i).trans ((show p (f i).val+p (f (finRotate n i)).val ≡
      p (f j).val+p (f (finRotate n j)).val [MOD M] from he).trans (represent j).symm)
  apply fi
  apply Fin.ext
  exact le_antisymm (le_of_not_gt (fun h => steps h (f i).isLt same.symm))
    (le_of_not_gt (fun h => steps h (f j).isLt same))

private theorem warp {n M N : ℕ} {p q : ℕ → ℕ} (e : Equiv.Perm (Fin n))
    (h : ∀ i j k l : Fin n,
      p (e i).val+p (e j).val ≡ p (e k).val+p (e l).val [MOD M] →
      q i.val+q j.val ≡ q k.val+q l.val [MOD N]) (H : Sums n N q) : Sums n M p := by
  obtain ⟨g,hg⟩ := H
  exact ⟨g.trans e,fun _ _ he => hg (h _ _ _ _ he)⟩

private theorem close_block {n M : ℕ} {p : ℕ → ℕ} (hn : 3≤n) (hp : Sorted n M p)
    (h : ¬ Sums n M p) : ∃ i, i+1<n ∧ edge p n i=close p n := by
  by_contra! hno
  apply h
  refine ⟨shuffle n,?_⟩
  intro i j eq
  apply (collide_iff hn hp).2 hno
  simpa only [pair_index hn] using eq

private theorem gap_block {n M : ℕ} {p : ℕ → ℕ} (hn : 5≤n) (hz : n%4=0)
    (hp : Sorted n M p) (h : ¬ Sums n M p) :
    ∃ i<n/2, extVal p n M (i+1)-extVal p n M i =
      extVal p n M (i+n/2+1)-extVal p n M (i+n/2) := by
  by_contra! diff
  have eq : n=2*(n/2) := by omega
  have hc : n.Coprime (n/2+1) := by
    conv_lhs => rw [eq]
    apply Nat.Coprime.mul_left
    · exact Nat.coprime_two_left.mpr ⟨n/4,by omega⟩
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact h (anti_stride eq (by omega) hp hc diff)

/-- In an even list the alternating construction gives a rainbow Hamilton path
whose endpoints are the two extremes in the chosen circular cut. -/
theorem rainbow_path {G : Type} [AddCommGroup G] {A : Finset G}
    (hn : 4≤A.card) (he : Even A.card) {M : ℕ} {e : Fin A.card ≃ A} {p : ℕ → ℕ}
    (hp : Sorted A.card M p) (hr : Respect e p M) :
    ∃ f : Fin A.card ≃ A, (f ⟨0,by omega⟩ = e ⟨0,by omega⟩) ∧
      (f ⟨A.card-1,by omega⟩ = e ⟨A.card-1,by omega⟩) ∧
      ∀ i j : Fin A.card, i.val+1<A.card → j.val+1<A.card →
      (f i : G)+(f (finRotate _ i) : G)=(f j : G)+(f (finRotate _ j) : G) → i=j := by
  refine ⟨(shuffle A.card).trans e,?_,?_,?_⟩
  · apply congrArg e; apply Fin.ext; simp [shuffle,pos]
  · apply congrArg e; apply Fin.ext
    obtain ⟨k,hk⟩ := he
    change pos A.card (A.card-1)=A.card-1
    unfold pos; split <;> omega
  · intro i j hi hj eq
    have hh := hr _ _ _ _ eq
    rw [pair_index (by omega) p i,pair_index (by omega) p j] at hh
    have ee := exact_sum (i:=i) (j:=j) (by omega) hp hh
    simp only [cyc,if_pos hi,if_pos hj] at ee
    have eq' : (⟨i.val,by omega⟩ : Fin (A.card-1))=⟨j.val,by omega⟩ := (edge_mono hp).injective ee
    exact Fin.ext (congrArg (fun x : Fin (A.card-1) => x.val) eq')

/-- Divisible-by-four case. Every sorted sum-preserving model must obstruct both explicit orderings. -/
def H1 : Prop := ∀ (n M : ℕ), 5≤n → n%4=0 → Odd M → ∀ p : ℕ → ℕ,
    (∀ i j, i<j → j<n → p i<p j) → (∀ i, i<n → p i<M) →
    (∀ (N : ℕ) (q : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
      (∀ i j, i<j → j<n → q i<q j) → (∀ i, i<n → q i<N) →
      (∀ i j k l : Fin n,
        p (e i).val+p (e j).val ≡ p (e k).val+p (e l).val [MOD M] →
        q i.val+q j.val ≡ q k.val+q l.val [MOD N]) →
      let f (i : ℕ) := if i%2=0 then i/2 else (n+1)/2+i/2
      (∃ i, i+1<n ∧ q (f i)+q (f (i+1))=q (f (n-1))+q 0) ∧
      (let x (j : ℕ) := q (j%n)+(j/n)*N
       ∃ i<n/2, x (i+1)-x i = x (i+n/2+1)-x (i+n/2))) →
    ∃ f : Equiv.Perm (Fin n),
      Function.Injective (fun i => (p (f i).val+p (f (finRotate n i)).val)%M)

/-- Twice-odd case. Every sorted sum-preserving model must have a closing-edge collision. -/
def H2 : Prop := ∀ (n M : ℕ), 5≤n → n%4=2 → Odd M → ∀ p : ℕ → ℕ,
    (∀ i j, i<j → j<n → p i<p j) → (∀ i, i<n → p i<M) →
    (∀ (N : ℕ) (q : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
      (∀ i j, i<j → j<n → q i<q j) → (∀ i, i<n → q i<N) →
      (∀ i j k l : Fin n,
        p (e i).val+p (e j).val ≡ p (e k).val+p (e l).val [MOD M] →
        q i.val+q j.val ≡ q k.val+q l.val [MOD N]) →
      let f (i : ℕ) := if i%2=0 then i/2 else (n+1)/2+i/2
      (∃ i, i+1<n ∧ q (f i)+q (f (i+1))=q (f (n-1))+q 0)) →
    ∃ f : Equiv.Perm (Fin n),
      Function.Injective (fun i => (p (f i).val+p (f (finRotate n i)).val)%M)

theorem main : H1 → H2 → OMA.R_mo_363834_R1.H1 := by
  intro H K G _ _ oddG cyclicG A hn
  by_cases oddA : Odd A.card
  · exact cyclic_odd cyclicG A (by omega) oddA
  obtain ⟨M,e,p,hM,hp,hr⟩ := canonical cyclicG A
  have oddM : Odd M := by simpa [hM,Nat.card_eq_fintype_card] using oddG
  have evenN : A.card%2=0 := by
    rw [Nat.odd_iff] at oddA
    omega
  suffices h : Sums A.card M p by
    obtain ⟨f,hf⟩ := h
    exact ⟨f.trans e,fun i j he => hf (hr _ _ _ _ he)⟩
  by_contra neg
  by_cases z : A.card%4=0
  · apply neg
    apply H A.card M hn z oddM p hp.1 hp.2
    intro N q u hm hb hu
    have hs : Sorted A.card N q := ⟨hm,hb⟩
    have no := fun Hq => neg (warp u hu Hq)
    exact ⟨close_block (by omega) hs no,gap_block hn z hs no⟩
  · apply neg
    apply K A.card M hn (by omega) oddM p hp.1 hp.2
    intro N q u hm hb hu
    exact close_block (by omega) (show Sorted A.card N q from ⟨hm,hb⟩)
      (fun Hq => neg (warp u hu Hq))

end OMA.R_mo_363834_R1_H1_R1
