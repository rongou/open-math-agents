import OMAReductions.R_erdos_451_R2_H2_R1

/-! CRT chains for consecutive integers free of prime divisors between k and 2k. -/
open Finset
namespace Erdos451Chains

/-- Fill coordinates successively. Every rank up to the sum of widths occurs. -/
theorem box_chain (S : Finset ℕ) (w : ℕ → ℕ) :
    ∃ g : ℕ → ℕ → ℕ, (∀ i p, g i p≤w p) ∧ (∀ p, Monotone (fun i => g i p)) ∧
      ∀ i, ∑ p ∈ S, g i p = min i (∑ p ∈ S, w p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp,fun _ => monotone_const,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g,bound,incr,total⟩ := ih
    let h := fun i p => if p=a then min i (w a) else g (i-w a) p
    refine ⟨h,?_,?_,?_⟩
    · intro i p
      by_cases eq : p=a
      · subst p; simp [h]
      · simpa [h,eq] using bound (i-w a) p
    · intro p i j hij
      by_cases eq : p=a
      · simp [h,eq]; omega
      · simpa [h,eq] using incr p (Nat.sub_le_sub_right hij (w a))
    · intro i
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      have he : ∑ p ∈ S, h i p = ∑ p ∈ S, g (i-w a) p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [h,show p≠a by rintro rfl; exact ha hp]
      rw [he,total]
      simp [h]
      omega

/-- Two of W+1 representatives lie in a common bin of width ceil(P/W). -/
theorem spacing {P W : ℕ} (pp : 0<P) (ww : 0<W) (x : Fin (W+1) → ℕ) (bound : ∀ i, x i<P) :
    ∃ i j : Fin (W+1), i<j ∧ x i ≤ x j + (P-1)/W ∧ x j ≤ x i + (P-1)/W := by
  let d := (P-1)/W+1
  have large : P ≤ W*d := by
    have rr := Nat.mod_lt (P-1) ww
    have div := Nat.div_add_mod (P-1) W
    dsimp [d]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  let bin : Fin (W+1) → Fin W := fun i => ⟨x i/d, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ((bound i).trans_le large)⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  have he : x i/d=x j/d := congrArg Fin.val e
  have a := Nat.div_add_mod (x i) d
  have b := Nat.div_add_mod (x j) d
  have r1 := Nat.mod_lt (x i) (show 0<d from Nat.succ_pos _)
  have r2 := Nat.mod_lt (x j) (show 0<d from Nat.succ_pos _)
  rw [he] at a
  have r1' : x i % d ≤ (P-1)/W := Nat.le_of_lt_succ r1
  have r2' : x j % d ≤ (P-1)/W := Nat.le_of_lt_succ r2
  have clos : x i ≤ x j + (P-1)/W ∧ x j ≤ x i + (P-1)/W := by omega
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i,j,h,clos⟩
  · exact ⟨j,i,h,clos.2,clos.1⟩

/-- Divisibility of a preceding factor is equivalent to membership of its residue in [1,k]. -/
theorem good_iff {k n : ℕ} (big : 2*k<n) : OMA.S_erdos_451.good k n ↔
    ∀ p : ℕ, p.Prime → k<p → p<2*k → n%p=0 ∨ k<n%p := by
  constructor
  · rintro ⟨_,hg⟩ p hp low high
    by_contra! h
    let i := n%p
    have ii : i∈Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by dsimp [i]; omega,h.2⟩
    have div : p ∣ n-i := (Nat.modEq_iff_dvd' (Nat.mod_le n p)).mp (Nat.mod_modEq n p)
    exact hg p hp low high (div.trans (Finset.dvd_prod_of_mem (fun j => n-j) ii))
  · intro test
    refine ⟨big,?_⟩
    intro p hp low high hd
    obtain ⟨i,hi,div⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨ipos,icap⟩ := Finset.mem_Icc.mp hi
    have he := (Nat.modEq_iff_dvd' (show i≤n by omega)).mpr div
    have val : i=n%p := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show i<p by omega)] using he
    rcases test p hp low high with h | h <;> omega
/-- Small nonnegative coordinate differences give a good endpoint after a common shift. -/
private lemma small_diffs {k n : ℕ} (big : 2*k<n)
    (tiny : ∀ p : ℕ, p.Prime → k<p → p<2*k → n%p ≤ p-k-1) :
    OMA.S_erdos_451.good k (n+k+1) := by
  apply (good_iff (by omega)).mpr
  intro p hp lo hi
  have h := tiny p hp lo hi
  have pos := hp.pos
  have lift : n+k+1 ≡ n%p+k+1 [MOD p] := ((Nat.mod_modEq n p).symm.add_right k).add_right 1
  have cap : n%p+k+1≤p := by omega
  rcases eq_or_lt_of_le cap with eq | lt
  · left
    rw [eq] at lift
    exact lift.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
  · right
    change (n+k+1)%p=(n%p+k+1)%p at lift
    rw [Nat.mod_eq_of_lt lt] at lift
    omega

/-- If the upward residue movement opposes the integer difference, that difference is already good. -/
private lemma negative_diffs {k n : ℕ} (big : 2*k<n)
    (tiny : ∀ p : ℕ, p.Prime → k<p → p<2*k → ∃ z, z≤p-k-1 ∧ p ∣ n+z) :
    OMA.S_erdos_451.good k n := by
  apply (good_iff big).mpr
  intro p hp lo hi
  obtain ⟨z,cap,div⟩ := tiny p hp lo hi
  have lt : z<p := by omega
  by_contra! h
  have pos : 0<n%p+z := by omega
  have small : n%p+z<p := by omega
  have he := Nat.mod_eq_zero_of_dvd div
  rw [Nat.add_mod, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt small] at he
  omega

/-- A close pair of integers with coordinatewise increasing residues suffices, in either orientation. -/
theorem from_pair {k X Y D : ℕ} (forward : ∀ p : ℕ, p.Prime → k<p → p<2*k →
      X%p ≤ Y%p ∧ Y%p-X%p ≤ p-k-1)
    (sep : 2*k < X-Y ∨ 2*k < Y-X) (closeX : X≤Y+D) (closeY : Y≤X+D) :
    ∃ n : ℕ, OMA.S_erdos_451.good k n ∧ n≤D+k+1 := by
  rcases sep with h | h
  · refine ⟨X-Y,negative_diffs h ?_,by omega⟩
    intro p hp lo hi
    obtain ⟨fwd,cap⟩ := forward p hp lo hi
    refine ⟨Y%p-X%p,cap,?_⟩
    have le : Y≤X := by omega
    have eq1 : X ≡ X%p [MOD p] := (Nat.mod_modEq X p).symm
    have eq2 : Y ≡ Y%p [MOD p] := (Nat.mod_modEq Y p).symm
    have step : Y + ((X-Y)+(Y%p-X%p)) ≡ Y%p [MOD p] := by
      have rewrite : Y+((X-Y)+(Y%p-X%p)) = X+(Y%p-X%p) := by omega
      rw [rewrite]
      have tmp := eq1.add_right (Y%p-X%p)
      simpa only [Nat.add_sub_of_le fwd] using tmp
    have he := eq2.add_left_cancel (d := 0) (by simpa only [Nat.add_zero] using step)
    exact Nat.modEq_zero_iff_dvd.mp he
  · refine ⟨Y-X+k+1,small_diffs h ?_,by omega⟩
    intro p hp lo hi
    obtain ⟨fwd,cap⟩ := forward p hp lo hi
    have he := Nat.ModEq.sub (show X≤Y by omega) fwd (Nat.mod_modEq Y p).symm (Nat.mod_modEq X p).symm
    have small : Y%p-X%p<p := by have := hp.pos; omega
    change (Y-X)%p=(Y%p-X%p)%p at he
    rw [Nat.mod_eq_of_lt small] at he
    exact he ▸ cap
/-- The CRT period divided by the total free residue width controls the first good block.
Two fixed prime coordinates ensure that distinct representatives differ by more than 2k. -/
theorem period_bound {k a b : ℕ} (aPrime : a.Prime) (bPrime : b.Prime) (ne : a≠b)
    (aLo : k<a) (aHi : a<2*k) (bLo : k<b) (bHi : b<2*k) :
    let S := (Ioo k (2*k)).filter Nat.Prime
    let w := fun p : ℕ => if p=a ∨ p=b then 0 else p-k-1
    let W := ∑ p ∈ S, w p
    let P := ∏ p ∈ S, p
    0<W → ∃ n : ℕ, OMA.S_erdos_451.good k n ∧ n ≤ (P-1)/W + k+1 := by
  classical
  intro S w W P wpos
  have smem {p : ℕ} (h : p∈S) : p.Prime ∧ k<p ∧ p<2*k := by
    obtain ⟨hl,pr⟩ := Finset.mem_filter.mp h
    exact ⟨pr,Finset.mem_Ioo.mp hl⟩
  have amem : a∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨aLo,aHi⟩,aPrime⟩
  have bmem : b∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨bLo,bHi⟩,bPrime⟩
  have ppos : 0<P := Finset.prod_pos fun p hv => (smem hv).1.pos
  have nz : ∀ p∈S, id p≠0 := fun p hp => (smem hp).1.ne_zero
  have cop : Set.Pairwise (↑S : Set ℕ) (fun u v : ℕ => (id u).Coprime (id v)) :=
    fun u hu v hv hne => (Nat.coprime_primes (smem hu).1 (smem hv).1).mpr hne
  obtain ⟨g,limits,incr,ranks⟩ := box_chain S w
  let crt := fun i : Fin (W+1) => Nat.chineseRemainderOfFinset (g i) id S nz cop
  let x := fun i : Fin (W+1) => (crt i).val
  have xb (i : Fin (W+1)) : x i<P := Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop
  have slim (p : ℕ) (hp : p∈S) : w p ≤ p-k-1 := by dsimp [w]; split_ifs <;> omega
  have residues (i : Fin (W+1)) (p : ℕ) (hp : p∈S) : x i%p=g i p := by
    have rel := (crt i).property p hp
    have less : g i p<p := by
      have := limits i p
      have := slim p hp
      have := (smem hp).2.1
      omega
    change x i%p=g i p%p at rel
    exact rel.trans (Nat.mod_eq_of_lt less)
  have distinct : Function.Injective x := by
    intro i j eq
    have same : ∑ p ∈ S, g i p = ∑ p ∈ S, g j p := Finset.sum_congr rfl
      (fun p hp => by rw [←residues i p hp, ←residues j p hp, eq])
    rw [ranks,ranks] at same
    change min (i:ℕ) W = min (j:ℕ) W at same
    exact Fin.ext (by simpa only [min_eq_left (Nat.le_of_lt_succ i.isLt), min_eq_left (Nat.le_of_lt_succ j.isLt)] using same)
  have anch (i : Fin (W+1)) : a*b ∣ x i := by
    apply ((Nat.coprime_primes aPrime bPrime).mpr ne).mul_dvd_of_dvd_of_dvd
    · apply Nat.dvd_of_mod_eq_zero
      rw [residues i a amem]
      exact Nat.eq_zero_of_le_zero (by simpa [w] using limits i a)
    · apply Nat.dvd_of_mod_eq_zero
      rw [residues i b bmem]
      exact Nat.eq_zero_of_le_zero (by simpa [w] using limits i b)
  have huge : 2*k<a*b := by
    have ba := Nat.mul_le_mul_right a bPrime.two_le
    rw [Nat.mul_comm b a] at ba
    omega
  obtain ⟨i,j,lt,hi,hj⟩ := spacing ppos wpos x xb
  have apart := distinct.ne lt.ne
  apply from_pair (X:=x i) (Y:=x j) _ _ hi hj
  · intro p hp lp up
    have hv : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lp,up⟩,hp⟩
    rw [residues i p hv,residues j p hv]
    exact ⟨incr p (Nat.le_of_lt lt), (Nat.sub_le _ _).trans ((limits j p).trans (slim p hv))⟩
  · rcases lt_or_gt_of_ne apart with h | h
    · exact Or.inr (huge.trans_le (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub (anch j) (anch i))))
    · exact Or.inl (huge.trans_le (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub (anch i) (anch j))))
private lemma shifted_overlap {P : ℕ} (pos : 0<P) (A : Finset ℕ) (sub : A⊆range P)
    (many : P<2*A.card) (t : ℕ) : ∃ s∈A, (s+t)%P∈A := by
  classical
  let f := fun s : ℕ => (s+t)%P
  have inj : Set.InjOn f (↑A : Set ℕ) := by
    intro x hx y hy he
    have e : x+t≡y+t [MOD P] := he
    have h := Nat.ModEq.add_right_cancel' t e
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (sub hx)),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (sub hy))] using h
  by_contra! none
  have dis : Disjoint A (A.image f) := Finset.disjoint_left.mpr (by
    intro v hv him
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp him
    exact none s hs hv)
  have incl : A ∪ A.image f ⊆ range P := Finset.union_subset sub (by
    intro v hv
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (Nat.mod_lt _ pos))
  have card := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,Finset.card_range] at card
  omega

private lemma many_visits (P : ℕ) (T : ℕ → ℕ)
    (variance : P*(∑ s ∈ range P,(T s)^2) < 2*(∑ s ∈ range P,T s)^2) :
    P < 2*((range P).filter (fun s => 0<T s)).card := by
  classical
  let A := (range P).filter (fun s => 0<T s)
  have erase_zero (j : ℕ) (pos : 0<j) : (∑ s ∈ A, (T s)^j) = ∑ s ∈ range P, (T s)^j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs no
    have z : T s=0 := by
      by_contra! h
      exact no (Finset.mem_filter.mpr ⟨hs, by omega⟩)
    simp [z,pos.ne']
  have cs := sq_sum_le_card_mul_sum_sq (s:=A) (f:=T)
  have first : (∑ s ∈ A, T s) = ∑ s ∈ range P, T s := by simpa using erase_zero 1 (by decide)
  rw [first,erase_zero 2 (by decide)] at cs
  by_contra! h
  have down := Nat.mul_le_mul_right (∑ s ∈ range P, (T s)^2) h
  change (2*A.card)*(∑ s ∈ range P,(T s)^2) ≤ _ at down
  nlinarith only [cs,variance,down]

/-- If low-residue boxes occupy over half the translated intervals, two suitably separated
visits give a good endpoint near the origin. A second-moment bound implies that occupancy. -/
theorem moment_transfer (k L : ℕ) :
    let S := (Ioo k (2*k)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let T := fun s : ℕ => ((range (L+1)).filter (fun j => ∀ p∈S, (s+j)%p ≤ (p-k-1)/2)).card
    P*(∑ s ∈ range P,(T s)^2) < 2*(∑ s ∈ range P, T s)^2 →
      ∃ n : ℕ, OMA.S_erdos_451.good k n ∧ n≤2*L+3*k+2 := by
  classical
  intro S P T variance
  let A := (range P).filter (fun s => 0<T s)
  let h := fun p : ℕ => (p-k-1)/2
  have smem {p : ℕ} (hv : p∈S) := (Finset.mem_filter.mp hv).2
  have pos : 0<P := Finset.prod_pos fun p hv => (smem hv).pos
  have nz : ∀ p∈S, id p≠0 := fun p hp => (smem hp).ne_zero
  have cop : Set.Pairwise (↑S : Set ℕ) (fun u v : ℕ => (id u).Coprime (id v)) :=
    fun u hu v hv hne => (Nat.coprime_primes (smem hu) (smem hv)).mpr hne
  let c := Nat.chineseRemainderOfFinset h id S nz cop
  have cb : (c:ℕ)<P := Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop
  let offset := L+2*k+1
  let t := offset+P-c.val
  obtain ⟨s,hs,hs'⟩ := shifted_overlap pos A (Finset.filter_subset _ _) (many_visits P T variance) t
  have visit {v : ℕ} (hv : v∈A) : ∃ u≤L, ∀ p∈S, (v+u)%p≤h p := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hv).2
    obtain ⟨small,condition⟩ := Finset.mem_filter.mp hu
    exact ⟨u,by have := Finset.mem_range.mp small; omega,condition⟩
  obtain ⟨u,ul,ulo⟩ := visit hs
  obtain ⟨v,vl,vlo⟩ := visit hs'
  let X := s+u
  let Y := s+offset+v
  have sep : 2*k<Y-X := by dsimp [X,Y,offset]; omega
  have lim : Y-X≤2*L+2*k+1 := by dsimp [X,Y,offset]; omega
  refine ⟨Y-X+k+1,small_diffs sep ?_,by omega⟩
  intro p hp lp up
  have mem : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lp,up⟩,hp⟩
  have dvd : p ∣ P := Finset.dvd_prod_of_mem (fun z : ℕ => z) mem
  let z := (s+t)%P+v
  have eq : z+c.val ≡ Y [MOD p] := by
    have direct := (((Nat.mod_modEq (s+t) P).add_right v).add_right c.val).of_dvd dvd
    have val : s+t+v+c.val = Y+P := by dsimp [Y,t]; omega
    rw [val] at direct
    exact direct.trans (by simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr dvd).add_left Y)
  have lowZ : z%p≤h p := vlo p mem
  have lowX : X%p≤h p := ulo p mem
  have hsum : z%p+h p < p := by dsimp [h] at lowZ ⊢; omega
  have target : Y%p=z%p+h p := by
    have r := eq.symm.trans ((Nat.mod_modEq z p).symm.add (c.property p mem))
    change Y%p=(z%p+h p)%p at r
    rwa [Nat.mod_eq_of_lt hsum] at r
  have order : X%p≤Y%p := by omega
  have r := Nat.ModEq.sub (show X≤Y by omega) order (Nat.mod_modEq Y p).symm (Nat.mod_modEq X p).symm
  have less : Y%p-X%p<p := by have := hp.pos; omega
  change (Y-X)%p=(Y%p-X%p)%p at r
  rw [Nat.mod_eq_of_lt less] at r
  dsimp [h] at lowZ target
  omega

end Erdos451Chains
open Finset
namespace Erdos451Moments

/-- Finite CRT gives independent choices of allowed residues, even when some boxes are empty. -/
theorem box_card (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) (Q : ℕ → ℕ → Prop) [∀ p, DecidablePred (Q p)] :
    ((range (∏ p ∈ S, p)).filter (fun s => ∀ p∈S, Q p (s%p))).card =
    ∏ p ∈ S, ((range p).filter (Q p)).card := by
  classical
  let P := ∏ p ∈ S, p
  let allRes := fun (x : Fin P) (p : S) => (⟨x.val%p.val,Nat.mod_lt _ (pr _ p.property).pos⟩ : Fin p.val)
  have nz : ∀ p∈S, id p≠0 := fun p hp => (pr p hp).ne_zero
  have cop : Set.Pairwise (↑S : Set ℕ) (fun u v : ℕ => (id u).Coprime (id v)) :=
    fun u hu v hv hne => (Nat.coprime_primes (pr u hu) (pr v hv)).mpr hne
  have onto : Function.Surjective allRes := by
    intro b
    let vals := fun p : ℕ => if hp : p∈S then (b ⟨p,hp⟩).val else 0
    let c := Nat.chineseRemainderOfFinset vals id S nz cop
    refine ⟨⟨c.val,Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop⟩,?_⟩
    funext p
    apply Fin.ext
    have e := c.property p.val p.property
    change c.val%p.val=vals p.val%p.val at e
    simpa only [vals,dif_pos p.property,Nat.mod_eq_of_lt (b p).isLt] using e
  have sizeEq : Fintype.card (Fin P) = Fintype.card (∀ p : S,Fin p.val) := by
    simp only [Fintype.card_fin,Fintype.card_pi,P]
    exact (Finset.prod_coe_sort S (f:=fun a : ℕ => a)).symm
  have bij := (Fintype.bijective_iff_surjective_and_card allRes).mpr ⟨onto,sizeEq⟩
  let A := (range P).filter (fun s => ∀ p∈S, Q p (s%p))
  let V := fun p : S => (range p.val).filter (Q p.val)
  let f := fun (x : A) (p : S) => (⟨x.val%p.val,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pr _ p.property).pos),(Finset.mem_filter.mp x.property).2 p.val p.property⟩⟩ : V p)
  have one : Function.Injective f := by
    intro x y he
    let x' : Fin P := ⟨x.val,Finset.mem_range.mp (Finset.mem_filter.mp x.property).1⟩
    let y' : Fin P := ⟨y.val,Finset.mem_range.mp (Finset.mem_filter.mp y.property).1⟩
    have eq : allRes x' = allRes y' := funext (fun p => Fin.ext (congrArg Subtype.val (congrFun he p)))
    exact Subtype.ext (congrArg Fin.val (bij.injective eq))
  have all : Function.Surjective f := by
    intro b
    let c := fun p : S => (⟨(b p).val, Finset.mem_range.mp (Finset.mem_filter.mp (b p).property).1⟩ : Fin p.val)
    obtain ⟨x,hx⟩ := onto c
    have loc (p : S) : x.val%p.val=(b p).val := congrArg Fin.val (congrFun hx p)
    have mem : x.val∈A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt,by
      intro p hp
      rw [loc ⟨p,hp⟩]
      exact (Finset.mem_filter.mp (b ⟨p,hp⟩).property).2⟩
    exact ⟨⟨x.val,mem⟩,funext (fun p => Subtype.ext (loc p))⟩
  have eq := Fintype.card_congr (Equiv.ofBijective f ⟨one,all⟩)
  simp only [Fintype.card_coe,Fintype.card_pi,V,A,P] at eq
  exact eq.trans (Finset.prod_coe_sort S (f:=fun p : ℕ => ((range p).filter (Q p)).card))

private lemma translate (p : ℕ) (hp : 0<p) (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) :
    ((range p).filter (fun x => Q ((x+i)%p))).card = ((range p).filter Q).card := by
  apply Finset.card_bij (fun x _ => (x+i)%p)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),(Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy he
    have h : x+i≡y+i [MOD p] := he
    have eq := Nat.ModEq.add_right_cancel' i h
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] using eq
  · intro y hy
    let x := (y+(p-i%p))%p
    have h := (Nat.mod_modEq (y+(p-i%p)) p).add (Nat.mod_modEq i p).symm
    have r := Nat.mod_lt i hp
    rw [show y+(p-i%p)+i%p=y+p by omega] at h
    have eq : (x+i)%p=y := by
      change (x+i)%p=(y+p)%p at h
      simpa only [Nat.add_mod_right,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] using h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),eq ▸ (Finset.mem_filter.mp hy).2⟩,eq⟩

theorem single_local {p H : ℕ} (h : H<p) (i : ℕ) :
    ((range p).filter (fun x => (x+i)%p≤H)).card= H+1 := by
  rw [translate p (by omega) (fun n => n≤H) i]
  have eq : ((range p).filter (fun x => x≤H)) = range (H+1) := by ext x; simp; omega
  rw [eq,Finset.card_range]

end Erdos451Moments

namespace Erdos451Moments
open Finset

private lemma count_sum (V : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (V.filter Q).card = ∑ i ∈ V, (if Q i then (1:ℕ) else 0) := by simp

private lemma first_count (U V : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ s, DecidablePred (Q s)] :
    (∑ s ∈ U,(V.filter (Q s)).card) =
      ∑ i ∈ V,(U.filter (fun s => Q s i)).card := by
  classical
  simp only [count_sum]
  exact Finset.sum_comm

private lemma second_count (U V : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ s, DecidablePred (Q s)] :
    (∑ s ∈ U,((V.filter (Q s)).card)^2) =
      ∑ i ∈ V, ∑ j ∈ V, (U.filter (fun s => Q s i ∧ Q s j)).card := by
  classical
  have sq (s : ℕ) : ((V.filter (Q s)).card)^2 =
      ∑ i ∈ V, ∑ j ∈ V, (if Q s i ∧ Q s j then (1:ℕ) else 0) := by
    rw [pow_two, count_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : Q s i <;> by_cases t : Q s j <;> simp [h,t]
  simp_rw [sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp

/-- Both moments of the translated box have exact product formulas. -/
theorem moment_factors (S : Finset ℕ) (pr : ∀ p∈S,p.Prime)
    (h : ℕ → ℕ) (small : ∀ p∈S, h p<p) (L : ℕ) :
    let P := ∏ p ∈ S, p
    let T := fun s : ℕ => ((range (L+1)).filter (fun j => ∀ p∈S, (s+j)%p≤h p)).card
    let C := fun p i j : ℕ => ((range p).filter (fun x => (x+i)%p≤h p ∧ (x+j)%p≤h p)).card
    (∑ s ∈ range P,T s) = (L+1)*(∏ p ∈ S,(h p+1)) ∧
    (∑ s ∈ range P,(T s)^2) = ∑ i ∈ range (L+1),∑ j ∈ range (L+1),∏ p ∈ S,C p i j := by
  classical
  intro P T C
  let Q := fun s i : ℕ => ∀ p∈S,(s+i)%p≤h p
  have row (i : ℕ) : ((range P).filter (fun s => Q s i)).card = ∏ p ∈ S,(h p+1) := by
    have eq := box_card S pr (fun p x => (x+i)%p≤h p)
    simp only [Nat.mod_add_mod] at eq
    exact eq.trans (Finset.prod_congr rfl (fun p hp => single_local (small p hp) i))
  have pair (i j : ℕ) : ((range P).filter (fun s => Q s i ∧ Q s j)).card = ∏ p ∈ S,C p i j := by
    have eq := box_card S pr (fun p x => (x+i)%p≤h p ∧ (x+j)%p≤h p)
    simpa only [Q,C,P,Nat.mod_add_mod,forall_and] using eq
  constructor
  · change (∑ s ∈ range P,((range (L+1)).filter (Q s)).card) = _
    rw [first_count]
    simp only [row,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  · change (∑ s ∈ range P,((range (L+1)).filter (Q s)).card^2) = _
    rw [second_count]
    simp only [pair]

end Erdos451Moments


namespace Erdos451Moments
open Finset

/-- Count the intersection of two cyclic intervals of the same length.
The two terms count the ordinary and wraparound pieces, respectively. -/
theorem local_overlap {p H : ℕ} (small : H<p) (i j : ℕ) :
    let r := (Nat.dist i j)%p
    ((range p).filter (fun x => (x+i)%p≤H ∧ (x+j)%p≤H)).card =
      (H+1-r) + (H+1-(p-r)) := by
  classical
  have oriented (a b : ℕ) (ab : a≤b) :
      let r := (b-a)%p
      ((range p).filter (fun x => (x+a)%p≤H ∧ (x+b)%p≤H)).card =
        (H+1-r) + (H+1-(p-r)) := by
    intro r
    have pos : 0<p := by omega
    have rr : r<p := Nat.mod_lt _ pos
    let Q := fun x : ℕ => x≤H ∧ (x+r)%p≤H
    have convert (x : ℕ) : ((x+a)%p+r)%p=(x+b)%p := by
      dsimp [r]
      rw [← Nat.add_mod,show x+a+(b-a)=x+b by omega]
    have shift : ((range p).filter (fun x => (x+a)%p≤H ∧ (x+b)%p≤H)) =
        (range p).filter (fun x => Q ((x+a)%p)) := by
      ext x
      simp only [Finset.mem_filter,Q,convert]
    rw [shift,translate p pos Q a]
    have splitBox : (range p).filter Q = range (H+1-r) ∪ Ico (p-r) (H+1) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_range,Q,Finset.mem_union,Finset.mem_Ico]
      by_cases xh : x≤H
      · by_cases lo : x+r<p
        · rw [Nat.mod_eq_of_lt lo]
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : p≤x+r),Nat.mod_eq_of_lt (by omega : x+r-p<p)]
          omega
      · omega
    have dis : Disjoint (range (H+1-r)) (Ico (p-r) (H+1)) :=
      Finset.disjoint_left.mpr (by intro x hx hy; simp only [Finset.mem_range,Finset.mem_Ico] at hx hy; omega)
    rw [splitBox,Finset.card_union_of_disjoint dis,Finset.card_range,Nat.card_Ico]
  intro r
  by_cases ij : i≤j
  · simpa only [r,Nat.dist_eq_sub_of_le ij] using oriented i j ij
  · have ji : j ≤ i := by omega
    simpa only [r,Nat.dist_eq_sub_of_le_right ji,and_comm] using oriented j i ji

end Erdos451Moments


namespace Erdos451Moments
open Finset

/-- Collapse all pairs of positions to their distance, counting both orientations. -/
theorem sum_dist (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f (Nat.dist i j)) =
      n*f 0 + 2*∑ d ∈ range n,(n-(d+1))*f (d+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have reverse : (∑ i ∈ range n,f (n-i)) = ∑ d ∈ range n,f (d+1) := by
      rw [← Finset.sum_range_reflect (fun d => f (d+1)) n]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      congr 1
      omega
    have row : (∑ j ∈ range n,f (Nat.dist n j)) = ∑ d ∈ range n,f (d+1) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) reverse
      intro i hi
      rw [Nat.dist_eq_sub_of_le_right (Finset.mem_range.mp hi).le]
    have col : (∑ i ∈ range n,f (Nat.dist i n)) = ∑ d ∈ range n,f (d+1) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) reverse
      intro i hi
      rw [Nat.dist_eq_sub_of_le (Finset.mem_range.mp hi).le]
    have weights : (∑ d ∈ range n,(n+1-(d+1))*f (d+1)) =
        (∑ d ∈ range n,(n-(d+1))*f (d+1)) + ∑ d ∈ range n,f (d+1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have := Finset.mem_range.mp hd
      rw [show n+1-(d+1)=(n-(d+1))+1 by omega,add_mul,one_mul]
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (n:=n) (f:=fun j => f (Nat.dist _ j))]
    rw [Finset.sum_add_distrib,ih,row,col,Finset.sum_range_succ,weights]
    simp [Nat.dist_self,Nat.succ_mul]
    ring

end Erdos451Moments

namespace OMA.R_erdos_451_R2_H2_R1
open Finset

/-- Local intersections of two half-width residue intervals at distance t. -/
def kernel (k t : ℕ) : ℕ :=
  ∏ p ∈ (Ioo k (2*k)).filter Nat.Prime,
    (let w := (p-k-1)/2+1
     let r := t%p
     (w-r)+(w-(p-r)))

/-- Exact evaluation of both moments via a triangular sum of explicit local correlations. -/
theorem half_box_moments (k L : ℕ) :
    let S := (Ioo k (2*k)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let T := fun s : ℕ => ((range (L+1)).filter (fun j => ∀ p∈S, (s+j)%p≤(p-k-1)/2)).card
    (∑ s ∈ range P,T s) = (L+1)*kernel k 0 ∧
    (∑ s ∈ range P,(T s)^2) = (L+1)*kernel k 0 + 2*(∑ d ∈ range L,(L-d)*kernel k (d+1)) := by
  classical
  intro S P T
  let h := fun p : ℕ => (p-k-1)/2
  have pr : ∀ p∈S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have small : ∀ p∈S,h p<p := by
    intro p hp
    have := (pr p hp).pos
    dsimp [h]
    omega
  have zero : kernel k 0 = ∏ p ∈ S,(h p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have less := small p hp
    simp only [Nat.zero_mod,Nat.sub_zero,h]
    dsimp [h] at less
    omega
  obtain ⟨one,two⟩ := Erdos451Moments.moment_factors S pr h small L
  refine ⟨by simpa only [zero] using one,?_⟩
  let C := fun p i j : ℕ => ((range p).filter (fun x => (x+i)%p≤h p ∧ (x+j)%p≤h p)).card
  have product (i j : ℕ) : (∏ p ∈ S,C p i j) = kernel k (Nat.dist i j) := by
    exact Finset.prod_congr rfl (fun p hp => Erdos451Moments.local_overlap (small p hp) i j)
  change (∑ s ∈ range P,(T s)^2) = ∑ i ∈ range (L+1),∑ j ∈ range (L+1),∏ p ∈ S,C p i j at two
  simp_rw [product] at two
  rw [two,Erdos451Moments.sum_dist,Finset.sum_range_succ (n:=L) (f:=fun d => ((L+1)-(d+1))*kernel k (d+1))]
  simp

end OMA.R_erdos_451_R2_H2_R1

theorem OMA.solution : OMA.R_erdos_451_R2_H2_R1.H1 := by
  intro k L S P K test
  obtain ⟨first,second⟩ := OMA.R_erdos_451_R2_H2_R1.half_box_moments k L
  apply Erdos451Chains.moment_transfer k L
  rw [first,second]
  exact test
