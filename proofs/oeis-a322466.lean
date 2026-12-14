import OMAStatements.S_oeis_a322466

/-! Each term reserves one later digit position. A missing value would have to be
blocked by a different reservation at every late step. Greedy digit lengths are
logarithmically bounded, so a long block can reserve all its positions beyond
the block, leaving too few earlier reservations to block the missing value. -/

namespace DelayedParity

private def word {L : ℕ} (p b : Fin L → Fin 2) : List ℕ :=
  List.ofFn (fun j => 2 + (p j).val + 2*(b j).val)

private def number {L : ℕ} (p b : Fin L → Fin 2) : ℕ :=
  Nat.ofDigits 10 (word p b).reverse

private theorem recover {L : ℕ} (p b : Fin L → Fin 2) :
    (Nat.digits 10 (number p b)).reverse = word p b := by
  have dig (x : ℕ) (hx : x ∈ (word p b).reverse) : 0 < x ∧ x < 10 := by
    simp only [List.mem_reverse, word, List.mem_ofFn] at hx
    obtain ⟨j,rfl⟩ := hx
    have := (p j).isLt
    have := (b j).isLt
    omega
  rw [number, Nat.digits_ofDigits 10 (by decide) _ (fun x hx => (dig x hx).2)
    (fun h => Nat.ne_of_gt ((dig _ (List.getLast_mem h)).1)), List.reverse_reverse]

private theorem number_inj {L : ℕ} (p : Fin L → Fin 2) : Function.Injective (number p) := by
  intro b c e
  have w : word p b = word p c := (recover p b).symm.trans ((congrArg (fun x => (Nat.digits 10 x).reverse) e).trans (recover p c))
  have w' := List.ofFn_injective (show List.ofFn (fun j => 2 + (p j).val + 2*(b j).val) = List.ofFn (fun j => 2 + (p j).val + 2*(c j).val) from w)
  funext j
  have := congrFun w' j
  apply Fin.ext
  omega

/-- Avoid any set of fewer than 2^L excluded candidates while meeting all L digit parities. -/
theorem possible_digits {L : ℕ} (positive : 0 < L) (p : Fin L → Fin 2) (S : Finset ℕ)
    (size : S.card < 2^L) : ∃ n : ℕ, 0 < n ∧ n ∉ S ∧
      ∃ w : Fin L → ℕ, (Nat.digits 10 n).reverse = List.ofFn w ∧ ∀ j, w j % 2 = p j := by
  classical
  have ex : ∃ b : Fin L → Fin 2, number p b ∉ S := by
    by_contra! h
    let f (b : Fin L → Fin 2) : ↥S := ⟨number p b, h b⟩
    have fi : Function.Injective f := fun _ _ he => number_inj p (congrArg Subtype.val he)
    have cc := Fintype.card_le_of_injective f fi
    simp at cc
    omega
  obtain ⟨b,hb⟩ := ex
  refine ⟨number p b, ?_, hb, _, recover p b, ?_⟩
  · by_contra! hz
    have z := recover p b
    have zn : number p b = 0 := by omega
    have len := congrArg List.length z
    simp [zn, word] at len
    omega
  · intro j
    have := (p j).isLt
    omega

/-- A legal append writes the parities at old assigned sites and agrees with any
    old assignment at its newly selected site. The latter is beyond its own digits. -/
def Legal (used sites : Finset ℕ) (parity : ℕ → Fin 2) (s n : ℕ) : Prop :=
  0 < n ∧ n ∉ used ∧
  (∀ j : Fin (Nat.digits 10 n).reverse.length, s+j.val ∈ sites →
    ((Nat.digits 10 n).reverse.get j) % 2 = (parity (s+j.val)).val) ∧
  (s+(Nat.digits 10 n).length+n-1 ∈ sites →
    n % 2 = (parity (s+(Nat.digits 10 n).length+n-1)).val)

theorem legal_at_length (used sites : Finset ℕ) (parity : ℕ → Fin 2)
    (s L : ℕ) (pos : 0 < L) (size : used.card+sites.card < 2^L) :
    ∃ n, Legal used sites parity s n ∧ (Nat.digits 10 n).length = L := by
  classical
  let avoid := used ∪ sites.image (fun z => z+1-(s+L))
  have cap : avoid.card < 2^L := by
    dsimp [avoid]
    have hu := Finset.card_union_le used (sites.image (fun z => z+1-(s+L)))
    have hi := Finset.card_image_le (s:=sites) (f:=fun z => z+1-(s+L))
    omega
  obtain ⟨n,hn,free,w,eq,marks⟩ := possible_digits pos (fun j => parity (s+j.val)) avoid cap
  have ln := congrArg List.length eq
  simp only [List.length_reverse, List.length_ofFn] at ln
  refine ⟨n, ⟨hn, ?_, ?_, ?_⟩, ln⟩
  · intro hm
    exact free (Finset.mem_union_left _ hm)
  · intro j _
    let jj : Fin L := ⟨j.val, by have := j.isLt; simpa [ln] using this⟩
    have he : (Nat.digits 10 n).reverse.get j = w jj := by
      change (Nat.digits 10 n).reverse[j.val] = w jj
      simp [eq, jj]
    rw [he]
    exact marks jj
  · intro hm
    have hin : n ∈ sites.image (fun z => z+1-(s+L)) := by
      refine Finset.mem_image.mpr ⟨_,hm,?_⟩
      omega
    exact False.elim (free (Finset.mem_union_right _ hin))

end DelayedParity

namespace DelayedParity

private theorem goodBlock {a : ℕ → ℕ} (inj : Function.Injective a)
    {J h K B : ℕ} (hK : B + 1 < K) :
    ∃ t, J ≤ t ∧ t+h ≤ J+K*h ∧ ∀ u, t ≤ u → u < t+h → B < a u := by
  classical
  by_contra! hbad
  have bad (j : Fin K) : ∃ u, J+j.val*h ≤ u ∧ u < J+(j.val+1)*h ∧ a u ≤ B := by
    have bound := Nat.mul_le_mul_right h (Nat.succ_le_of_lt j.isLt)
    obtain ⟨u, h1, h2, h3⟩ := hbad (J+j.val*h) (by omega) (by simpa [Nat.add_mul, Nat.add_assoc] using Nat.add_le_add_left bound J)
    exact ⟨u, h1, by simpa [Nat.add_mul, Nat.add_assoc] using h2, h3⟩
  choose u hu hv hw using bad
  let f (j : Fin K) : Fin (B+1) := ⟨a (u j), by have := hw j; omega⟩
  have disjoint {i j : Fin K} (lt : i.val < j.val) : u i < u j := by
    have step : (i.val+1)*h ≤ j.val*h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt lt)
    have := hv i
    have := hu j
    omega
  have fi : Function.Injective f := by
    intro i j e
    have v := inj (show a (u i) = a (u j) from congrArg Fin.val e)
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := disjoint lt; omega
    · have := disjoint lt; omega
  have hc := Fintype.card_le_of_injective f fi
  simp at hc
  omega

private theorem cubic (n : ℕ) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have e : n = (n-10)+10 := by omega
    calc (n+1)^3 ≤ 2*n^3 := by rw [e]; ring_nf; omega
         _ ≤ _ := by omega

/-- A distinct sequence of origins in the preceding, disjoint windows cannot block
    every step. A constraint created at i is a(i)-1 digits beyond its term. -/
theorem no_blocking {a s q : ℕ → ℕ} (inj : Function.Injective a)
    (sm : Monotone s) (hq : ∀ i, s (i+1) + a i ≤ q i + 1)
    (lengthBound : ∀ i L : ℕ, 0 < L → 2*i < 2^L → s (i+1) ≤ s i + L)
    {J W : ℕ} (g : ℕ → ℕ) (gi : Function.Injective g)
    (before : ∀ k, g k < J+k) (hit : ∀ k, q (g k) < s (J+k)+W) : False := by
  let h := J+1
  let L := 10 + J + W + (h+1)^2 * 4
  let B := h*L+W+1
  let K := B+2
  have cy := cubic L (by dsimp [L]; omega)
  have big : 2*(J+K*h) < 2^L := by
    apply lt_of_lt_of_le _ cy
    dsimp [K,B,L,h]
    ring_nf
    omega
  obtain ⟨t,tJ,tK,large⟩ := goodBlock (J:=J) (h:=h) (K:=K) (B:=B) inj (by dsimp [K]; omega)
  have spread (x d : ℕ) (hx : x+d ≤ J+K*h) : s (x+d) ≤ s x+d*L := by
    induction d with
    | zero => simp
    | succ d ih =>
      have t1 := ih (by omega)
      have t2 := lengthBound (x+d) L (by dsimp [L]; omega) (by omega)
      rw [Nat.succ_mul]
      simpa only [Nat.add_assoc] using (show s (x+d+1) ≤ s x+(d*L+L) by omega)
  have far (u : ℕ) (h1 : t ≤ u) (h2 : u < t+h) : s (t+h)+W ≤ q u := by
    have t1 := spread t h tK
    have t2 := sm (show t ≤ u+1 by omega)
    have t3 := large u h1 h2
    have t4 := hq u
    dsimp [B] at t3
    omega
  let f (k : Fin (t+1)) : Fin t := ⟨g k.val, by
    have a1 := before k.val
    have a2 := hit k.val
    have a3 := sm (show J+k.val ≤ t+h by dsimp [h]; omega)
    by_contra! hn
    have a4 := far (g k.val) hn (by dsimp [h]; omega)
    omega⟩
  have fi : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact gi (congrArg Fin.val eq)
  have hc := Fintype.card_le_of_injective f fi
  simp at hc

theorem no_disjoint_windows {a s q : ℕ → ℕ} (inj : Function.Injective a)
    (sm : Monotone s) (hq : ∀ i, s (i+1) + a i ≤ q i + 1)
    (lengthBound : ∀ i L : ℕ, 0 < L → 2*i < 2^L → s (i+1) ≤ s i + L)
    {J W : ℕ} (sep : ∀ i, J ≤ i → s i+W ≤ s (i+1))
    (blocked : ∀ i, J ≤ i → ∃ j < i, s i ≤ q j ∧ q j < s i+W) : False := by
  have h (k : ℕ) := blocked (J+k) (by omega)
  choose g before lo hi using h
  have strict {i j : ℕ} (hij : i < j) : q (g i) < q (g j) := by
    have hs := sep (J+i) (by omega)
    have ht := sm (show J+i+1 ≤ J+j by omega)
    have hl := lo j
    have hh := hi i
    omega
  apply no_blocking inj sm hq lengthBound g _ before hi
  intro i j eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := strict lt; simp [eq] at this
  · have := strict lt; simp [eq] at this

end DelayedParity

namespace DelayedParity
open OMA.S_oeis_a322466

private structure Prefix where
  used : Finset ℕ
  sites : Finset ℕ
  parity : ℕ → Fin 2
  pos : ℕ

private theorem existsLegal (p : Prefix) : ∃ n, Legal p.used p.sites p.parity p.pos n := by
  let C := p.used.card + p.sites.card
  obtain ⟨n,h,_⟩ := legal_at_length p.used p.sites p.parity p.pos (C+1) (by omega)
    (by have := (C+1).lt_two_pow_self; dsimp [C] at *; omega)
  exact ⟨n,h⟩

private noncomputable def pick (p : Prefix) : ℕ := by classical exact Nat.find (existsLegal p)
private theorem pick_ok (p : Prefix) : Legal p.used p.sites p.parity p.pos (pick p) := by
  classical exact Nat.find_spec (existsLegal p)
private theorem pick_le (p : Prefix) {n : ℕ} (h : Legal p.used p.sites p.parity p.pos n) : pick p ≤ n := by
  classical exact Nat.find_min' (existsLegal p) h

private def length10 (n : ℕ) := (digits n).length
private def target (s n : ℕ) := s+length10 n+n-1
private def bit (n : ℕ) : Fin 2 := ⟨n%2, Nat.mod_lt _ (by decide)⟩
private def extend (p : Prefix) (n : ℕ) : Prefix :=
  ⟨insert n p.used, insert (target p.pos n) p.sites,
    Function.update p.parity (target p.pos n) (bit n), p.pos+length10 n⟩
private noncomputable def state : ℕ → Prefix
  | 0 => ⟨∅,∅,fun _ => 0,0⟩
  | i+1 => extend (state i) (pick (state i))
private noncomputable def term (i : ℕ) := pick (state i)
private noncomputable def pos (i : ℕ) := (state i).pos
private noncomputable def site (i : ℕ) := target (pos i) (term i)
private theorem validAt (i : ℕ) : Legal (state i).used (state i).sites (state i).parity (pos i) (term i) := pick_ok _
private theorem stepPos (i : ℕ) : pos (i+1) = pos i+length10 (term i) := rfl
private theorem term_pos (i : ℕ) : 0 < term i := (validAt i).1
private theorem site_eq (i : ℕ) : site i = pos (i+1)+term i-1 := rfl
private theorem lens (n : ℕ) : length10 n = (Nat.digits 10 n).length := by simp [length10,digits]
private theorem used_iff (i x : ℕ) : x ∈ (state i).used ↔ ∃ j < i, term j=x := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    change x ∈ insert (term i) (state i).used ↔ _
    simp only [Finset.mem_insert, ih]
    constructor
    · rintro (eq|⟨j,hj,eq⟩)
      · exact ⟨i,by omega,eq.symm⟩
      · exact ⟨j,by omega,eq⟩
    · rintro ⟨j,hj,eq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact Or.inr ⟨j,lt,eq⟩
      · exact Or.inl eq.symm
private theorem sites_iff (i y : ℕ) : y ∈ (state i).sites ↔ ∃ j < i, site j=y := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    change y ∈ insert (site i) (state i).sites ↔ _
    simp only [Finset.mem_insert, ih]
    constructor
    · rintro (eq|⟨j,hj,eq⟩)
      · exact ⟨i,by omega,eq.symm⟩
      · exact ⟨j,by omega,eq⟩
    · rintro ⟨j,hj,eq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact Or.inr ⟨j,lt,eq⟩
      · exact Or.inl eq.symm
private theorem agree_site {j i : ℕ} (hj : j < i) : ((state i).parity (site j)).val = term j % 2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    change (Function.update (state i).parity (site i) (bit (term i)) (site j)).val = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · by_cases eq : site j=site i
      · simp only [eq, Function.update_self]
        have old := (sites_iff i (site i)).2 ⟨j,hj,eq⟩
        have keep := (validAt i).2.2.2
        have aux : term i % 2 = ((state i).parity (site i)).val := by
          simp only [site,target,lens] at old ⊢
          exact keep old
        change term i % 2 = _
        rw [aux,←eq]
        exact ih hj
      · rw [Function.update_of_ne eq]; exact ih hj
    · simp [bit]
private theorem inject_term : Function.Injective term := by
  have diff {i j : ℕ} (lt : i < j) : term i ≠ term j := fun e =>
    (validAt j).2.1 ((used_iff j _).2 ⟨i,lt,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (diff h e).elim
  · exact h
  · exact (diff h e.symm).elim
private theorem cards (i : ℕ) : (state i).used.card ≤ i ∧ (state i).sites.card ≤ i := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    change (insert _ (state i).used).card ≤ i+1 ∧ (insert _ (state i).sites).card ≤ i+1
    exact ⟨(Finset.card_insert_le _ _).trans (by omega), (Finset.card_insert_le _ _).trans (by omega)⟩
private theorem lenBound (i L : ℕ) (hL : 0 < L) (h : 2*i < 2^L) : pos (i+1) ≤ pos i+L := by
  obtain ⟨n,ok,ln⟩ := legal_at_length (state i).used (state i).sites (state i).parity (pos i) L hL (by have := cards i; omega)
  have le : term i ≤ n := pick_le _ ok
  have hl := Nat.le_length_digits_le 10 _ _ le
  rw [stepPos,lens]; omega

end DelayedParity

namespace DelayedParity
open OMA.S_oeis_a322466

private theorem start_succ (b : ℕ → ℕ) (i : ℕ) :
    startOf b (i+1) = startOf b i + length10 (b i) := by simp [startOf,length10,Finset.sum_range_succ]
private theorem starts_mono (b : ℕ → ℕ) : Monotone (startOf b) :=
  monotone_nat_of_le_succ (fun i => by rw [start_succ]; omega)
private theorem pos_eq (i : ℕ) : pos i = startOf term i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stepPos,start_succ,ih]
private theorem pos_mono : Monotone pos := fun i j h => by simpa only [pos_eq] using starts_mono term h
private theorem lg_pos {n : ℕ} (h : 0 < n) : 0 < length10 n := by
  rw [lens,List.length_pos_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
private theorem cover (y : ℕ) : ∃ i, pos i ≤ y ∧ y < pos (i+1) := by
  have grow (i : ℕ) : i ≤ pos i := by
    induction i with
    | zero => omega
    | succ i ih => rw [stepPos]; have := lg_pos (term_pos i); omega
  have he : ∃ i, y < pos (i+1) := ⟨y,by have := grow (y+1); omega⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases eq : Nat.find he with
  | zero => show pos 0 ≤ y; change 0 ≤ y; omega
  | succ k =>
    have hp : k < Nat.find he := by omega
    have hn := Nat.find_min he hp
    omega

private theorem digit_unique {b : ℕ → ℕ} {k d e : ℕ} (hd : DigitAt b k d) (he : DigitAt b k e) : d=e := by
  obtain ⟨i,u,hu,rfl⟩ := hd
  obtain ⟨j,v,hv,rfl⟩ := he
  have endU : startOf b i+u.val < startOf b (i+1) := by rw [start_succ]; have := u.isLt; change _ < _ + (digits (b i)).length; omega
  have endV : startOf b j+v.val < startOf b (j+1) := by rw [start_succ]; have := v.isLt; change _ < _ + (digits (b j)).length; omega
  have ij : i=j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · have h := starts_mono b (show i+1 ≤ j by omega); omega
    · exact hij
    · have h := starts_mono b (show j+1 ≤ i by omega); omega
  subst j
  congr 1
  apply Fin.ext
  omega

private theorem allowed_term : Allowed term := by
  refine ⟨inject_term,term_pos,?_⟩
  intro j
  obtain ⟨i,lo,hi⟩ := cover (site j)
  have origin : pos (j+1) ≤ site j := by rw [site_eq]; have := term_pos j; omega
  have ji : j < i := by
    by_contra! h
    have := pos_mono (show i+1 ≤ j+1 by omega)
    omega
  let u : Fin (digits (term i)).length := ⟨site j-pos i,by rw [stepPos] at hi; change _ < length10 _; omega⟩
  have coord : pos i+u.val=site j := by dsimp [u]; omega
  let d := (digits (term i)).get u
  refine ⟨d,⟨i,u,?_,rfl⟩,?_⟩
  · rw [← pos_eq,← pos_eq,coord,site_eq]
  · have hs : pos i + u.val ∈ (state i).sites := by rw [coord]; exact (sites_iff _ _).2 ⟨j,ji,rfl⟩
    have parity := (validAt i).2.2.1 u hs
    rw [coord,agree_site ji] at parity
    exact parity

private theorem starts_match {b : ℕ → ℕ} {i : ℕ} (same : ∀ j < i, term j=b j) {k : ℕ} (ki : k ≤ i) : pos k=startOf b k := by
  rw [pos_eq,startOf,startOf]
  apply Finset.sum_congr rfl
  intro j hj
  rw [same j (by have := Finset.mem_range.mp hj; omega)]

private theorem competitor {b : ℕ → ℕ} (hb : Allowed b) {i : ℕ} (same : ∀ j < i, term j=b j) :
    Legal (state i).used (state i).sites (state i).parity (pos i) (b i) := by
  have key (j : ℕ) (hj : j < i) : site j=startOf b (j+1)+b j-1 := by
    rw [site_eq,starts_match same (by omega),same j hj]
  have curr : pos i = startOf b i := starts_match same (by omega)
  refine ⟨hb.2.1 i, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨j,hj,e⟩ := (used_iff _ _).1 hm
    rw [same j hj] at e
    have := hb.1 e
    omega
  · intro u hm
    obtain ⟨j,hj,coord⟩ := (sites_iff _ _).1 hm
    obtain ⟨d,hd,hdp⟩ := hb.2.2 j
    have digit : DigitAt b (startOf b (j+1)+b j-1) ((digits (b i)).get u) :=
      ⟨i,u,by rw [←key j hj,coord,curr],rfl⟩
    have eq := digit_unique digit hd
    change (digits (b i)).get u % 2 = _
    rw [eq,hdp,←coord,agree_site hj,same j hj]
  · intro hm
    obtain ⟨j,hj,coord⟩ := (sites_iff _ _).1 hm
    have eq : startOf b (j+1)+b j-1 = startOf b (i+1)+b i-1 := by
      rw [←key j hj,coord,start_succ,curr,lens]
    obtain ⟨d,hd,pd⟩ := hb.2.2 j
    obtain ⟨e,he,pe⟩ := hb.2.2 i
    rw [eq] at hd
    have de := digit_unique hd he
    rw [←coord,agree_site hj,same j hj,←pd,←pe,de]

private theorem lex_term (b : ℕ → ℕ) (hb : Allowed b) : term=b ∨ Earlier term b := by
  classical
  by_cases eq : term = b
  · exact Or.inl eq
  · have ex : ∃ i, term i ≠ b i := by simpa [funext_iff] using eq
    let i := Nat.find ex
    have same : ∀ j < i, term j=b j := fun j hj => not_not.mp (Nat.find_min ex hj)
    have small : term i ≤ b i := pick_le _ (competitor hb same)
    exact Or.inr ⟨i,same,lt_of_le_of_ne small (Nat.find_spec ex)⟩

/-- A missing value must be rejected at every sufficiently late step. Its written
    digits and its new parity requirement occupy a window of fixed width. Once
    the actual terms exceed this width in digits, these windows are disjoint. -/
private theorem onto : ∀ m : ℕ, 0 < m → ∃ i, term i=m := by
  classical
  intro m pm
  by_contra! miss
  let W := length10 m + m
  have eventual := (Filter.tendsto_atTop.1 inject_term.nat_tendsto_atTop) (10^W+m+1)
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 eventual
  have sep (i : ℕ) (hi : J ≤ i) : pos i+W ≤ pos (i+1) := by
    have hbig := hJ i hi
    have lower := Nat.lt_base_pow_length_digits (b:=10) (m:=term i) (by decide)
    have hw : W ≤ (Nat.digits 10 (term i)).length := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 10) h.le
      omega
    rw [stepPos,lens]; omega
  apply no_disjoint_windows inject_term pos_mono (q:=site) (J:=J) (W:=W) _ lenBound sep
  · intro i hi
    have unused : m ∉ (state i).used := fun hm => by
      obtain ⟨j,_,hj⟩ := (used_iff i m).1 hm
      exact miss j hj
    have fail : ¬ Legal (state i).used (state i).sites (state i).parity (pos i) m := by
      intro ok
      have h := hJ i hi
      have le : term i ≤ m := pick_le _ ok
      have hm : m < 10^W+m+1 := Nat.lt_succ_of_le (Nat.le_add_left _ _)
      exact (Nat.not_lt_of_ge le) (hm.trans_le h)
    by_contra! noblock
    apply fail
    refine ⟨pm,unused,?_,?_⟩
    · intro u hs
      obtain ⟨j,hj,eq⟩ := (sites_iff _ _).1 hs
      have hh := noblock j hj (show pos i ≤ site j by omega)
      have hu := u.isLt
      change u.val < length10 m at hu
      dsimp [W] at hh
      omega
    · intro hs
      obtain ⟨j,hj,eq⟩ := (sites_iff _ _).1 hs
      rw [←lens] at eq
      have hh := noblock j hj (show pos i ≤ site j by omega)
      dsimp [W] at hh
      omega
  · intro i
    rw [site_eq]; have := term_pos i; omega

end DelayedParity

theorem OMA.solution : type_of% @OMA.S_oeis_a322466.main := by
  exact ⟨DelayedParity.term, DelayedParity.allowed_term, DelayedParity.lex_term, DelayedParity.onto⟩

