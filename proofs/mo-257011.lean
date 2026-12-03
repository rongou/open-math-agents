import OMAStatements.S_mo_257011

namespace CorePathProof
open OMA.S_mo_257011

private theorem posbase (n : ℕ) : 0 < n+1 := by omega

private theorem tile {n j : ℕ} (hj : j < n+1) (k : ℕ) (h : ℕ → ℕ) :
    j+(n+1)*k ∈ beta n h ↔ k < h j := by
  simp [beta, Nat.add_mul_div_left _ _ (posbase n), Nat.div_eq_of_lt hj,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem path_bound {n} {h : ℕ → ℕ} (p : OMA.S_mo_257011.Path n h) (j : ℕ) : h j ≤ j := by
  induction j with
  | zero => simp [p.1]
  | succ j ih => have := (p.2.2 j).2; omega

private theorem encode {n} {h : ℕ → ℕ} (p : OMA.S_mo_257011.Path n h) : Core n (beta n h) := by
  refine ⟨Set.Finite.subset (Set.finite_le_nat ((n+1)*(n+1))) ?_, ?_, ?_⟩
  · intro b hb
    change b / (n+1) < h (b % (n+1)) at hb
    have hm := Nat.mod_lt b (posbase n)
    have hh := path_bound p (b % (n+1))
    have hq : b/(n+1)+1 ≤ n+1 := by omega
    have hd := Nat.mod_add_div b (n+1)
    have := Nat.mul_le_mul_left (n+1) hq
    change b ≤ _
    rw [Nat.mul_add] at this
    omega
  · simp [beta,p.1]
  · intro b hb s hs ht hsb
    have step (j k : ℕ) (eqb : j+(n+1)*k=b) (hj : j<n+1) (hb : k<h j) : b-s ∈ beta n h := by
      have jpos : 0<j := by
        by_contra! hz
        have he : j=0 := by omega
        rw [he,p.1] at hb
        omega
      have jlt : j<n := by
        by_contra! hz
        rw [p.2.1 j hz] at hb
        omega
      cases k with
      | zero => simp only [Nat.mul_zero,Nat.add_zero] at eqb; omega
      | succ k =>
        rw [Nat.mul_succ] at eqb
        rcases (show s=n ∨ s=n+1 ∨ s=n+2 by omega) with es|es|es
        · rw [es,show b-n=(j+1)+(n+1)*k by omega, tile (by omega)]
          have := (p.2.2 j).1
          omega
        · rw [es,show b-(n+1)=j+(n+1)*k by omega, tile hj]
          omega
        · rw [es,show b-(n+2)=(j-1)+(n+1)*k by omega, tile (by omega)]
          have := (p.2.2 (j-1)).2
          rw [show j-1+1=j by omega] at this
          omega
    exact step _ _ (Nat.mod_add_div b (n+1)) (Nat.mod_lt b (posbase n)) hb

private theorem vertical {n B} (c : Core n B) (j k : ℕ)
    (h : j+(n+1)*(k+1) ∈ B) : j+(n+1)*k ∈ B := by
  rw [Nat.mul_succ] at h
  have := c.2.2 _ h (n+1) (by omega) (by omega) (by omega)
  rwa [show j+((n+1)*k+(n+1))-(n+1)=j+(n+1)*k by omega] at this

private theorem below {n B} (c : Core n B) (j : ℕ) {a k : ℕ} (hak : a≤k)
    (h : j+(n+1)*k ∈ B) : j+(n+1)*a ∈ B := by
  induction k,hak using Nat.le_induction with
  | base => exact h
  | succ k hak ih => exact ih (vertical c j k h)

private theorem missing {n B} (c : Core n B) (j : ℕ) :
    ∃ k, j+(n+1)*k ∉ B := by
  obtain ⟨M,hM⟩ := c.1.bddAbove
  refine ⟨M+1, fun hm => ?_⟩
  have := hM hm
  have hb : M+1 ≤ (n+1)*(M+1) := Nat.le_mul_of_pos_left _ (posbase n)
  omega

private noncomputable def height {n B} (c : Core n B) (j : ℕ) : ℕ := by
  classical
  exact if j≤n then Nat.find (missing c j) else 0

private theorem hit {n B} (c : Core n B) {j : ℕ} (hj : j≤n) (k : ℕ) :
    j+(n+1)*k ∈ B ↔ k < height c j := by
  classical
  simp only [height,if_pos hj]
  constructor
  · intro h
    by_contra! hh
    exact (Nat.find_spec (missing c j)) (below c j hh h)
  · intro h
    exact not_not.mp (Nat.find_min (missing c j) h)

private theorem endpoints {n B} (c : Core n B) :
    height c 0 = 0 ∧ height c n = 0 := by
  have hz := hit c (j:=0) (Nat.zero_le _) 0
  have hn := hit c (j:=n) (le_refl n) 0
  have h0 := c.2.1
  have hnn : n ∉ B := by
    intro hh
    exact h0 (by simpa using c.2.2 n hh n (le_refl _) (by omega) (le_refl _))
  simp only [Nat.mul_zero,Nat.add_zero] at hz hn
  exact ⟨Nat.eq_zero_of_not_pos (fun h => h0 (hz.mpr h)), Nat.eq_zero_of_not_pos (fun h => hnn (hn.mpr h))⟩

private theorem decode {n B} (c : Core n B) : OMA.S_mo_257011.Path n (height c) := by
  classical
  obtain ⟨h0,hn⟩ := endpoints c
  refine ⟨h0, ?_, ?_⟩
  · intro j hj
    by_cases he : j=n
    · simpa [he] using hn
    · simp [height,show ¬j≤n by omega]
  · intro j
    by_cases hj : j<n
    · have toRight (k : ℕ) (hk : k+1 < height c j) : k < height c (j+1) := by
        have h := (hit c (by omega : j≤n) _).mpr hk
        rw [Nat.mul_succ] at h
        apply (hit c (by omega) _).mp
        have := c.2.2 _ h n (by omega) (by omega) (by omega)
        rwa [show j+((n+1)*k+(n+1))-n=j+1+(n+1)*k by omega] at this
      have toLeft (k : ℕ) (hk : k+1 < height c (j+1)) : k < height c j := by
        have h := (hit c (by omega : j+1≤n) _).mpr hk
        rw [Nat.mul_succ] at h
        apply (hit c (by omega) _).mp
        have := c.2.2 _ h (n+2) (by omega) (by omega) (by omega)
        rwa [show j+1+((n+1)*k+(n+1))-(n+2)=j+(n+1)*k by omega] at this
      constructor
      · by_contra! hh
        have := toRight (height c (j+1)) (by omega)
        omega
      · by_contra! hh
        have := toLeft (height c j) (by omega)
        omega
    · have h1 : height c (j+1)=0 := by simp [height,show ¬ j+1≤n by omega]
      by_cases he : j=n
      · rw [h1,he,hn]; omega
      · have h2 : height c j = 0 := by simp [height,show ¬j≤n by omega]
        rw [h1,h2]; omega

theorem result (n : ℕ) (_hn : 0<n) :
    (∀ h, OMA.S_mo_257011.Path n h → Core n (beta n h)) ∧
    ∀ B, Core n B → ∃! h, OMA.S_mo_257011.Path n h ∧ beta n h = B := by
  refine ⟨fun _ p => encode p, ?_⟩
  intro B c
  refine ⟨height c, ⟨decode c, ?_⟩, ?_⟩
  · ext b
    have := hit c (j:=b%(n+1)) (by have := Nat.mod_lt b (posbase n); omega) (b/(n+1))
    rw [Nat.mod_add_div] at this
    exact this.symm
  · rintro h ⟨p,he⟩
    funext j
    by_cases hj : j ≤ n
    · have equivK (k : ℕ) : k<h j ↔ k<height c j := by
        rw [←tile (by omega : j<n+1) k h,he]
        exact hit c hj k
      have := equivK (h j)
      have := equivK (height c j)
      omega
    · rw [p.2.1 j (by omega),(decode c).2.1 j (by omega)]

end CorePathProof

namespace MotzkinMatching

def avoids (f : ℕ → ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → ¬(f d < f c ∧ f c < f b ∧ f b < f a)

def bounded (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, n ≤ i → f i=i

def represents (h f : ℕ → ℕ) : Prop := ∀ i,
  (i < f i ↔ h i < h (i+1)) ∧ (f i < i ↔ h (i+1) < h i)

def count (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | k+1 => count P k + if P k then 1 else 0

section
variable {P : ℕ → Prop} [DecidablePred P]

theorem monoCount : Monotone (count P) := by
  apply monotone_nat_of_le_succ
  intro k
  simp [count]
  
theorem strictCount {i j : ℕ} (hij : i < j) (hp : P i) :
    count P i < count P j := by
  have := @monoCount P _ (i+1) j (by omega)
  simpa [count,hp] using this

theorem beforeCount {n k : ℕ} (hk : k < count P n) :
    ∃ i, i < n ∧ P i ∧ count P i=k := by
  induction n with
  | zero => simp [count] at hk
  | succ n ih =>
    by_cases old : k < count P n
    · obtain ⟨i,hi,hp,he⟩ := ih old
      exact ⟨i,by omega,hp,he⟩
    · by_cases hp : P n
      · simp [count,hp] at hk
        exact ⟨n,by omega,hp,by omega⟩
      · simp [count,hp] at hk
        omega

theorem eqOfRank {i j : ℕ} (hi : P i) (hj : P j) (e : count P i=count P j) : i=j := by
  by_contra! h
  rcases lt_or_gt_of_ne h with hij|hji
  · have := strictCount hij hi; omega
  · have := strictCount hji hj; omega

end

abbrev up (h : ℕ → ℕ) := fun i => h i < h (i+1)
abbrev dn (h : ℕ → ℕ) := fun i => h (i+1) < h i

private theorem countsHeight {n h} (p : OMA.S_mo_257011.Path n h) (j : ℕ) :
    count (up h) j = count (dn h) j + h j := by
  induction j with
  | zero => simp [count,p.1]
  | succ j ih =>
    have ⟨e1,e2⟩ := p.2.2 j
    simp only [count,up,dn]
    split_ifs <;> omega

private theorem matchUp {n h} (p : OMA.S_mo_257011.Path n h) {i} (hi : up h i) :
    ∃ j, dn h j ∧ count (dn h) j = count (up h) i ∧ i < j := by
  have hin : i < n := by
    by_contra! hn
    have h1 := p.2.1 i hn
    have h2 := p.2.1 (i+1) (by omega)
    change h i < h (i+1) at hi
    omega
  have hn := countsHeight p n
  rw [p.2.1 n (by omega),Nat.add_zero] at hn
  obtain ⟨j,_,hj,he⟩ := beforeCount (P:=dn h) (n:=n) (k:=count (up h) i)
    (by rw [←hn]; exact strictCount hin hi)
  refine ⟨j,hj,he,?_⟩
  by_contra! hji
  have hne : j≠i := by intro hij; subst j; exact (not_lt_of_gt hi) hj
  have := strictCount (by omega : j < i) hj
  have := countsHeight p i
  omega

private theorem matchDn {n h} (p : OMA.S_mo_257011.Path n h) {j} (hj : dn h j) :
    ∃ i, up h i ∧ count (up h) i = count (dn h) j ∧ i < j := by
  have hpos : 0 < h j := by change h (j+1) < h j at hj; omega
  have := countsHeight p j
  obtain ⟨i,hi,hu,he⟩ := beforeCount (P:=up h) (n:=j) (k:=count (dn h) j) (by omega)
  exact ⟨i,hu,he,hi⟩

noncomputable def partner {n h} (p : OMA.S_mo_257011.Path n h) (i : ℕ) :=
  if hu : up h i then (matchUp p hu).choose
  else if hd : dn h i then (matchDn p hd).choose else i

private theorem specs {n h} (p : OMA.S_mo_257011.Path n h) (i : ℕ) :
    (up h i → dn h (partner p i) ∧ count (dn h) (partner p i) = count (up h) i ∧ i < partner p i) ∧
    (dn h i → up h (partner p i) ∧ count (up h) (partner p i) = count (dn h) i ∧ partner p i < i) ∧
    (¬ up h i → ¬ dn h i → partner p i=i) := by
  refine ⟨fun hu => ?_,fun hd => ?_,fun hu hd => ?_⟩
  · simpa [partner,hu] using (matchUp p hu).choose_spec
  · have hu : ¬ up h i := not_lt_of_gt hd
    simpa [partner,hu,hd] using (matchDn p hd).choose_spec
  · simp [partner,hu,hd]

private theorem partnerInvol {n h} (p : OMA.S_mo_257011.Path n h) :
    Function.Involutive (partner p) := by
  intro i
  obtain ⟨u,d,f⟩ := specs p i
  by_cases hu : up h i
  · obtain ⟨hd,he,_⟩ := u hu
    obtain ⟨hu',he',_⟩ := (specs p _).2.1 hd
    exact eqOfRank hu' hu (he'.trans he)
  by_cases hd : dn h i
  · obtain ⟨hu',he,_⟩ := d hd
    obtain ⟨hd',he',_⟩ := (specs p _).1 hu'
    exact eqOfRank hd' hd (he'.trans he)
  · rw [f hu hd,f hu hd]

private theorem partnerMoves {n h} (p : OMA.S_mo_257011.Path n h) :
    represents h (partner p) := by
  intro i
  have ⟨u,d,f⟩ := specs p i
  by_cases hu : up h i
  · have := (u hu).2.2
    exact ⟨iff_of_true this hu,iff_of_false (by omega) (not_lt_of_gt hu)⟩
  by_cases hd : dn h i
  · have := (d hd).2.2
    exact ⟨iff_of_false (by omega) hu,iff_of_true this hd⟩
  · rw [f hu hd]
    exact ⟨iff_of_false (by omega) hu,iff_of_false (by omega) hd⟩

def ordered (f : ℕ → ℕ) : Prop :=
  ∀ i j, i < j → i < f i → j < f j → f i < f j

private theorem partnerOrdered {n h} (p : OMA.S_mo_257011.Path n h) : ordered (partner p) := by
  intro i j hij hi hj
  have u := ((partnerMoves p i).1).mp hi
  have v := ((partnerMoves p j).1).mp hj
  obtain ⟨_,e,_⟩ := (specs p i).1 u
  obtain ⟨_,e',_⟩ := (specs p j).1 v
  have hlt := strictCount (P:=up h) hij u
  by_contra! bad
  have := @monoCount (dn h) _ _ _ bad
  omega

theorem ordered_iff {f : ℕ→ℕ} (inv : Function.Involutive f) :
    ordered f ↔ avoids f := by
  constructor
  · intro ord a b c d hab hbc hcd ⟨ed,ec,eb⟩
    have pair {i j : ℕ} (hij : i < j) (hrev : f j < f i) :
        (i < f i → ¬j < f j) ∧ (f i < i → ¬f j < j) ∧ (f i=i → f j≠j) := by
      refine ⟨fun hi hj => ?_,fun hi hj => ?_,fun hi hj => ?_⟩
      · exact (not_lt_of_gt hrev) (ord i j hij hi hj)
      · have hx := ord (f j) (f i) hrev (by rwa [inv]) (by rwa [inv])
        rw [inv i,inv j] at hx
        omega
      · omega
    have h1 := pair hab eb
    have h2 := pair hbc ec
    have h3 := pair hcd ed
    have h4 := pair (by omega : a < c) (by omega)
    have h5 := pair (by omega : a < d) (by omega)
    have h6 := pair (by omega : b < d) (by omega)
    rcases lt_trichotomy a (f a) with ha|ha|ha <;>
      rcases lt_trichotomy b (f b) with hb|hb|hb <;>
      rcases lt_trichotomy c (f c) with hc|hc|hc <;> omega
  · intro av i j hij hi hj
    by_contra! bad
    have hne : f j≠f i := fun he => (ne_of_gt hij) (inv.injective he)
    exact (av i j (f j) (f i) hij hj (by omega)) (by rw [inv i,inv j]; omega)

end MotzkinMatching

namespace MotzkinMatching

abbrev opens (f : ℕ→ℕ) := fun i => i < f i
abbrev closes (f : ℕ→ℕ) := fun i => f i < i
def prefixSet (P : ℕ → Prop) [DecidablePred P] (k : ℕ) := (Finset.range k).filter P

theorem count_card (P : ℕ → Prop) [DecidablePred P] (k : ℕ) : count P k=(prefixSet P k).card := by
  induction k with
  | zero => simp [count,prefixSet]
  | succ k ih =>
    by_cases hp : P k <;> simp [count,prefixSet,Finset.range_add_one,Finset.filter_insert,ih,prefixSet,hp]

private theorem inPf {P : ℕ → Prop} [DecidablePred P] {k i : ℕ} : i ∈ prefixSet P k ↔ i < k ∧ P i := by
  simp [prefixSet]

private theorem balances {f : ℕ → ℕ} (inv : Function.Involutive f) (k : ℕ) :
    count (closes f) k ≤ count (opens f) k := by
  rw [count_card,count_card]
  apply Finset.card_le_card_of_injOn f _ inv.injective.injOn
  intro i hi
  obtain ⟨hik,hd⟩ := inPf.mp hi
  apply inPf.mpr
  change f i < i at hd
  exact ⟨by omega,by change f i < f (f i); rw [inv i]; exact hd⟩

private theorem finished {f : ℕ → ℕ} {n} (inv : Function.Involutive f) (hb : bounded n f)
    {k : ℕ} (hk : n ≤ k) : count (closes f) k = count (opens f) k := by
  have stays {i : ℕ} (hi : i < k) : f i < k := by
    by_contra! h
    have := hb (f i) (by omega)
    rw [inv i] at this
    omega
  rw [count_card,count_card]
  apply Finset.card_bij' (fun i _ => f i) (fun i _ => f i)
  · intro i hi
    obtain ⟨hl,hd⟩ := inPf.mp hi
    exact inPf.mpr ⟨stays hl,by change f i < f (f i); rwa [inv i]⟩
  · intro i hi
    obtain ⟨hl,hu⟩ := inPf.mp hi
    exact inPf.mpr ⟨stays hl,by change f (f i) < f i; rwa [inv i]⟩
  · exact fun i _ => inv i
  · exact fun i _ => inv i

def pathOf (f : ℕ → ℕ) (k : ℕ) := count (opens f) k - count (closes f) k

private theorem moves {f : ℕ → ℕ} (inv : Function.Involutive f) (i : ℕ) :
    (i < f i → pathOf f (i+1)=pathOf f i+1) ∧
    (f i < i → pathOf f (i+1)+1=pathOf f i) ∧
    (f i=i → pathOf f (i+1)=pathOf f i) := by
  have h := balances inv i
  have h' := balances inv (i+1)
  unfold pathOf
  simp only [count,closes,opens] at h h' ⊢
  split_ifs at h' ⊢ <;> omega

theorem pathOfCorrect {f : ℕ → ℕ} {n} (inv : Function.Involutive f) (hb : bounded n f) :
    OMA.S_mo_257011.Path n (pathOf f) ∧ represents (pathOf f) f := by
  refine ⟨⟨by simp [pathOf,count],fun i hi => ?_,fun i => ?_⟩,fun i => ?_⟩
  · simp [pathOf,finished inv hb hi]
  · have ⟨a,b,c⟩ := moves inv i
    rcases lt_trichotomy i (f i) with hi|hi|hi <;> (first | specialize a hi | specialize b hi | specialize c hi.symm) <;> omega
  · have ⟨a,b,c⟩ := moves inv i
    rcases lt_trichotomy i (f i) with hi|hi|hi <;> (first | specialize a hi | specialize b hi | specialize c hi.symm) <;> omega

private theorem sameCount {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (eq : ∀ x, P x ↔ Q x) (k : ℕ) : count P k=count Q k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [count,ih,eq k]

theorem uniqueHeight {n f h} (p : OMA.S_mo_257011.Path n h) (rep : represents h f) :
    h=pathOf f := by
  funext i
  have e := countsHeight p i
  rw [←sameCount (P:=opens f) (Q:=up h) (fun x => (rep x).1) i,
      ←sameCount (P:=closes f) (Q:=dn h) (fun x => (rep x).2) i] at e
  unfold pathOf
  omega

private theorem orderedRank {f : ℕ → ℕ} (inv : Function.Involutive f) (ord : ordered f)
    {i : ℕ} (hu : i < f i) : count (opens f) i=count (closes f) (f i) := by
  rw [count_card,count_card]
  apply Finset.card_bij' (fun a _ => f a) (fun a _ => f a)
  · intro j hj
    obtain ⟨hji,hj⟩ := inPf.mp hj
    exact inPf.mpr ⟨ord _ _ hji hj hu,by change f (f j) < f j; rwa [inv j]⟩
  · intro j hj
    obtain ⟨hji,hj⟩ := inPf.mp hj
    have hh : opens f (f j) := by change f j < f (f j); rwa [inv j]
    apply inPf.mpr
    refine ⟨?_,hh⟩
    by_contra! bad
    rcases eq_or_lt_of_le bad with he|hh'
    · have he' := congrArg f he
      rw [inv j] at he'
      omega
    · have ha := ord _ _ hh' hu hh
      rw [inv j] at ha
      omega
  · exact fun j _ => inv j
  · exact fun j _ => inv j

theorem uniquePartner {n h f} (p : OMA.S_mo_257011.Path n h)
    (inv : Function.Involutive f) (av : avoids f) (rep : represents h f) :
    f=partner p := by
  have ord := (ordered_iff inv).2 av
  have cu := sameCount (P:=opens f) (Q:=up h) (fun x => (rep x).1)
  have cd := sameCount (P:=closes f) (Q:=dn h) (fun x => (rep x).2)
  have firstMatch (i : ℕ) (hu : i < f i) : f i = partner p i := by
    have eq := orderedRank inv ord hu
    rw [cu,cd] at eq
    obtain ⟨hd,hc,_⟩ := (specs p i).1 ((rep i).1.mp hu)
    apply eqOfRank (P:=dn h) _ hd (eq.symm.trans hc.symm)
    apply (rep _).2.mp
    rwa [inv i]
  funext i
  rcases lt_trichotomy i (f i) with hu|he|hd
  · exact firstMatch i hu
  · have hw := (specs p i).2.2 (fun h1 => (by omega : ¬i < f i) ((rep i).1.mpr h1))
        (fun h1 => (by omega : ¬f i < i) ((rep i).2.mpr h1))
    omega
  · have hu : f i < f (f i) := by rwa [inv i]
    have hw := firstMatch (f i) hu
    rw [inv i] at hw
    exact ((congrArg (partner p) hw).trans (partnerInvol p (f i))).symm

theorem partnerCorrect {n h} (p : OMA.S_mo_257011.Path n h) :
    Function.Involutive (partner p) ∧ bounded n (partner p) ∧ avoids (partner p) ∧ represents h (partner p) := by
  refine ⟨partnerInvol p,?_,(ordered_iff (partnerInvol p)).1 (partnerOrdered p),partnerMoves p⟩
  intro i hi
  have a := p.2.1 i hi
  have b := p.2.1 (i+1) (by omega)
  apply (specs p i).2.2 <;> simp [up,dn,a,b]

end MotzkinMatching

namespace DirectBijection
open OMA.S_mo_257011 MotzkinMatching

private theorem extendBound {n} (f : Equiv.Perm (Fin n)) : bounded n (extended f) := by
  intro i hi
  simp [extended,show ¬i < n by omega]

private theorem cut {n} (f : Equiv.Perm (Fin n)) {i} (hi : i < n) :
    extended f i = (f ⟨i,hi⟩).val := dif_pos hi

private theorem extendFacts {n f} (a : f ∈ admissible n) :
    Function.Involutive (extended f) ∧ avoids (extended f) := by
  obtain ⟨inv,av⟩ := a
  constructor
  · intro i
    by_cases hi : i < n
    · rw [cut f hi,cut f (f ⟨i,hi⟩).isLt]
      exact congrArg Fin.val (inv ⟨i,hi⟩)
    · rw [extendBound f i (by omega),extendBound f i (by omega)]
  · intro i j k l hij hjk hkl ⟨el,ek,ej⟩
    have rev {x y : ℕ} (hy : n ≤ y) (hxy : x < y) : extended f x < extended f y := by
      rw [extendBound f _ hy]
      by_cases hx : x < n
      · rw [cut f hx]
        exact lt_of_lt_of_le (f ⟨x,hx⟩).isLt hy
      · rwa [extendBound f _ (by omega)]
    have hl : l < n := by by_contra! h; exact (not_lt_of_gt el) (rev h hkl)
    have hk : k < n := by omega
    have hj : j < n := by omega
    have hi : i < n := by omega
    rw [cut f hl,cut f hk] at el
    rw [cut f hk,cut f hj] at ek
    rw [cut f hj,cut f hi] at ej
    exact av ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ hij hjk hkl ⟨el,ek,ej⟩

private theorem restrictPartner {n h} (p : OMA.S_mo_257011.Path n h) :
    ∃ f ∈ admissible n, extended f=partner p := by
  obtain ⟨inv,hb,av,_⟩ := partnerCorrect p
  let g (i : Fin n) : Fin n := ⟨partner p i, by
    by_contra! high
    have a := hb (partner p i.val) high
    rw [inv i.val] at a
    have := i.isLt
    omega⟩
  have gi : Function.Involutive g := fun i => Fin.ext (inv i.val)
  let f : Equiv.Perm (Fin n) := ⟨g,g,gi,gi⟩
  refine ⟨f,⟨gi,?_⟩,?_⟩
  · intro i j k l hij hjk hkl he
    exact av i.val j.val k.val l.val hij hjk hkl he
  · funext i
    by_cases hi : i < n
    · exact cut f hi
    · rw [extendBound f i (by omega),hb i (by omega)]

private theorem ofCount {n} (f : Equiv.Perm (Fin n)) : heightOf f=pathOf (extended f) := by
  funext j
  simp [heightOf,pathOf,count_card,prefixSet,opens,closes]

private theorem core_iff {n B} (hn : 0 < n) : Core n B ↔ B ∈ simultaneous n := by
  classical
  have hval (b t : ℕ) (hlt : t < b) : hook B b t=b-t := by
    unfold hook
    rw [Finset.card_filter_add_card_filter_not,Nat.card_Ioo]
    omega
  constructor
  · rintro ⟨hf,hz,hc⟩
    refine ⟨hf,hz,?_⟩
    intro b hb t ht hmiss hr
    rw [hval b t ht] at hr
    exact hmiss (by have mem := hc b hb (b-t) hr.1 hr.2 (by omega); rwa [show b-(b-t)=t by omega] at mem)
  · rintro ⟨hf,hz,hc⟩
    refine ⟨hf,hz,?_⟩
    intro b hb s hs ht hsb
    by_contra h
    have he := hc b hb (b-s) (by omega) h
    rw [hval b (b-s) (by omega)] at he
    exact he ⟨by omega,by omega⟩

theorem finalResult (n : ℕ) (hn : 0 < n) :
    Set.BijOn (fun f : Equiv.Perm (Fin n) => beta n (heightOf f)) (admissible n) (simultaneous n) := by
  obtain ⟨enc,dec⟩ := CorePathProof.result n hn
  have facts (f : Equiv.Perm (Fin n)) (a : f ∈ admissible n) :
      OMA.S_mo_257011.Path n (heightOf f) ∧ represents (heightOf f) (extended f) := by
    rw [ofCount]
    exact pathOfCorrect (extendFacts a).1 (extendBound f)
  refine ⟨fun f a => (core_iff hn).mp (enc _ (facts f a).1),?_,?_⟩
  · intro f af g ag he
    obtain ⟨h,_,uniq⟩ := dec _ (enc _ (facts g ag).1)
    have e1 := uniq _ ⟨(facts f af).1,he⟩
    have e2 := uniq _ ⟨(facts g ag).1,rfl⟩
    have hh := e1.trans e2.symm
    have pf := facts f af
    have pg := facts g ag
    have hu := uniquePartner pg.1 (extendFacts af).1 (extendFacts af).2 (hh ▸ pf.2)
    have hv := uniquePartner pg.1 (extendFacts ag).1 (extendFacts ag).2 pg.2
    have eq := hu.trans hv.symm
    apply Equiv.ext
    intro i
    exact Fin.ext (by simpa only [cut f i.isLt,cut g i.isLt] using congrFun eq i.val)
  · intro B c
    obtain ⟨h,⟨p,he⟩,_⟩ := dec B ((core_iff hn).mpr c)
    obtain ⟨f,af,eq⟩ := restrictPartner p
    have rep := (partnerCorrect p).2.2.2
    rw [←eq] at rep
    refine ⟨f,af,?_⟩
    change beta n (heightOf f)=B
    rw [ofCount,←uniqueHeight p rep,he]

end DirectBijection


theorem OMA.solution : type_of% @OMA.S_mo_257011.main := DirectBijection.finalResult
