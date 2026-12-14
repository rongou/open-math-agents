import OMAStatements.S_mo_187854

namespace BinOptimize
open OMA.S_mo_187854 Polynomial
abbrev Shifts := List (ℕ × ℕ)

def sameSum (xs ys : Shifts) : Prop :=
  ∀ s r, boundsShifts (xs ++ ys) s r → binomialSum xs s r = binomialSum ys s r

lemma sameSum_iff (xs ys : Shifts) : sameSum xs ys ↔ equivalent xs ys := by
  constructor
  · intro h s r hx hy
    apply h s r
    intro p hp
    exact (List.mem_append.mp hp).elim (hx p) (hy p)
  · intro h s r hb
    exact h s r (fun p hp => hb p (List.mem_append_left _ hp))
      (fun p hp => hb p (List.mem_append_right _ hp))

def height : Shifts → ℕ
  | [] => 0
  | (a,b) :: xs => max (max a b) (height xs)

lemma height_iff {xs : Shifts} {n : ℕ} :
    height xs ≤ n ↔ ∀ p ∈ xs, p.1 ≤ n ∧ p.2 ≤ n := by
  induction xs with
  | nil => simp [height]
  | cons p xs ih => obtain ⟨a,b⟩ := p; simp [height, ih, and_assoc]

lemma offsets_iff {xs : Shifts} {s r : ℕ} :
    boundsShifts xs s r ↔ height xs ≤ s ∧ height xs ≤ r := by
  simp only [boundsShifts, height_iff]
  constructor
  · intro h
    exact ⟨fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩,
      fun p hp => ⟨(h p hp).2.2.1, (h p hp).2.2.2⟩⟩
  · intro ⟨hs,hr⟩ p hp
    exact ⟨(hs p hp).1, (hs p hp).2, (hr p hp).1, (hr p hp).2⟩

noncomputable def row (s : ℕ) : Shifts → ℤ[X]
  | [] => 0
  | p :: xs => (X+1) ^ (s-p.1) * X^p.2 + row s xs

lemma coeff_row (s r : ℕ) (xs : Shifts) (hr : ∀ p ∈ xs, p.2 ≤ r) :
    (row s xs).coeff r = (binomialSum xs s r : ℤ) := by
  induction xs with
  | nil => simp [row, binomialSum]
  | cons p xs ih =>
    have h := hr p (by simp)
    rw [row, coeff_add, coeff_mul_X_pow', if_pos h, coeff_X_add_one_pow,
      ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))]
    simp [binomialSum]

lemma one_deg : (X+1 : ℤ[X]).natDegree = 1 := by
  simpa using natDegree_X_add_C (1 : ℤ)

lemma one_nz : (X+1 : ℤ[X]) ≠ 0 := by
  intro h
  simpa [h] using one_deg

lemma degree_row (s B : ℕ) (xs : Shifts) (h : ∀ p ∈ xs, p.2 ≤ B) :
    (row s xs).natDegree ≤ s+B := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih =>
    rw [row]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp only [natDegree_pow, one_deg, natDegree_X, mul_one]
      have := h p (by simp)
      omega
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma row_factor {D s : ℕ} (h : D ≤ s) (xs : Shifts) (hd : ∀ p ∈ xs, p.1 ≤ D) :
    row s xs = (X+1)^(s-D) * row D xs := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih =>
    have := hd p (by simp)
    have hp : s-p.1 = s-D+(D-p.1) := by omega
    simp only [row, hp, pow_add, ih (fun q hq => hd q (List.mem_cons_of_mem _ hq)), mul_add, mul_assoc]

lemma row_ident {xs ys : Shifts} {D s B : ℕ}
    (hx : ∀ p ∈ xs, p.1 ≤ D ∧ p.2 ≤ B) (hy : ∀ p ∈ ys, p.1 ≤ D ∧ p.2 ≤ B)
    (hs : D+B ≤ s) (hh : ∀ r, B ≤ r → r ≤ s+B → binomialSum xs s r = binomialSum ys s r) :
    row D xs = row D ys := by
  by_contra h
  have hsub : row D xs - row D ys ≠ 0 := sub_ne_zero.mpr h
  let P := row s xs - row s ys
  have hfactor : P = (X+1)^(s-D) * (row D xs - row D ys) := by
    dsimp only [P]
    rw [row_factor (by omega : D ≤ s) xs (fun p hp => (hx p hp).1),
      row_factor (by omega : D ≤ s) ys (fun p hp => (hy p hp).1), mul_sub]
  have hn : P ≠ 0 := hfactor ▸ mul_ne_zero (pow_ne_zero _ one_nz) hsub
  have hlo : B ≤ P.natDegree := by
    rw [hfactor, natDegree_mul (pow_ne_zero _ one_nz) hsub, natDegree_pow, one_deg, mul_one]
    omega
  have hhi : P.natDegree ≤ s+B := (natDegree_sub_le _ _).trans <|
    max_le (degree_row s B xs (fun p hp => (hx p hp).2)) (degree_row s B ys (fun p hp => (hy p hp).2))
  have hz : P.coeff P.natDegree = 0 := by
    change (row s xs - row s ys).coeff P.natDegree = 0
    rw [coeff_sub, coeff_row _ _ _ (fun p hp => (hx p hp).2.trans hlo),
      coeff_row _ _ _ (fun p hp => (hy p hp).2.trans hlo), hh _ hlo hhi, sub_self]
  exact (leadingCoeff_ne_zero.mpr hn) hz

lemma row_implies {xs ys : Shifts} {D : ℕ} (hD : D ≤ height (xs++ys))
    (hx : ∀ p ∈ xs, p.1 ≤ D) (hy : ∀ p ∈ ys, p.1 ≤ D)
    (h : row D xs = row D ys) : sameSum xs ys := by
  intro s r hb
  have hs := hD.trans (offsets_iff.mp hb).1
  have he : row s xs = row s ys := by rw [row_factor hs xs hx, row_factor hs ys hy, h]
  have hc := congrArg (fun P : ℤ[X] => P.coeff r) he
  change (row s xs).coeff r = (row s ys).coeff r at hc
  rw [coeff_row _ _ _ (fun p hp => (hb p (List.mem_append_left _ hp)).2.2.2),
    coeff_row _ _ _ (fun p hp => (hb p (List.mem_append_right _ hp)).2.2.2)] at hc
  exact_mod_cast hc

lemma eq_row {xs ys : Shifts} (h : sameSum xs ys) :
    row (height (xs++ys)) xs = row (height (xs++ys)) ys := by
  let B := height (xs++ys)
  exact row_ident (s := 2*B) (B := B)
    (fun p hp => height_iff.mp (le_refl B) p (List.mem_append_left _ hp))
    (fun p hp => height_iff.mp (le_refl B) p (List.mem_append_right _ hp))
    (by omega) (fun r hr _ => h _ _ (offsets_iff.mpr ⟨by omega,hr⟩))

def test (xs ys : Shifts) : Bool :=
  let B := height (xs++ys)
  (List.range (2*B+1)).all fun i => decide (binomialSum xs (2*B) (B+i) = binomialSum ys (2*B) (B+i))

lemma test_iff (xs ys : Shifts) : test xs ys = true ↔ sameSum xs ys := by
  let B := height (xs++ys)
  simp only [test, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  change (∀ i, i < 2*B+1 → _) ↔ _
  constructor
  · intro h
    have hx p (hp : p ∈ xs) := height_iff.mp (le_refl B) p (List.mem_append_left _ hp)
    have hy p (hp : p ∈ ys) := height_iff.mp (le_refl B) p (List.mem_append_right _ hp)
    apply row_implies (D := B) le_rfl (fun p hp => (hx p hp).1) (fun p hp => (hy p hp).1)
    apply row_ident (B := B) (s := 2*B) hx hy (by omega)
    intro r hlo hhi
    have hh := h (r-B) (by omega)
    rwa [Nat.add_sub_of_le hlo] at hh
  · intro h i _
    exact h _ _ (offsets_iff.mpr ⟨by omega, by omega⟩)

def mass (D : ℕ) (xs : List ℕ) : ℕ := (xs.map fun a => 2^(D-a)).sum

def low (d : ℕ) (xs : List ℕ) : List ℕ := xs.filter (fun a => decide (a ≤ d))

lemma splitMass (d : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a ≤ d+1) :
    mass (d+1) xs = 2 * mass d (low d xs) + xs.count (d+1) ∧
    (low d xs).length + xs.count (d+1) = xs.length := by
  induction xs with
  | nil => simp [mass, low]
  | cons a xs ih =>
    obtain ⟨hm,hl⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a (by simp)
    by_cases h' : a ≤ d
    · have hne : a ≠ d+1 := by omega
      have hpow : d+1-a = d-a+1 := by omega
      rw [show low d (a::xs) = a :: low d xs by simp [low,h'], List.count_cons_of_ne hne]
      simp only [mass, List.map_cons, List.sum_cons, List.length_cons, hpow, pow_succ] at hm ⊢
      omega
    · obtain rfl : a = d+1 := by omega
      rw [show low d ((d+1)::xs) = low d xs by simp [low], List.count_cons_self]
      simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Nat.sub_self, pow_zero] at hm ⊢
      omega

lemma massBound {A D : ℕ} {xs ys : List ℕ} (hx : ∀ a ∈ xs, a ≤ A) (hy : ∀ a ∈ ys, a ≤ D)
    (he : mass D xs = mass D ys) : ∀ a ∈ ys, a ≤ A+ys.length := by
  induction D generalizing ys with
  | zero => exact fun a ha => (hy a ha).trans (Nat.zero_le _)
  | succ d ih =>
    by_cases hd : A ≤ d
    · obtain ⟨hm,_⟩ := splitMass d xs (fun a ha => by have := hx a ha; omega)
      have hxlow : low d xs = xs := List.filter_eq_self.mpr (fun a ha => by simpa using (hx a ha).trans hd)
      have hxcount : xs.count (d+1) = 0 := List.count_eq_zero.mpr fun ha => by
        have := hx (d+1) ha
        omega
      rw [hxlow,hxcount,add_zero] at hm
      obtain ⟨hn,hl⟩ := splitMass d ys hy
      let n := ys.count (d+1)/2
      have even : ys.count (d+1) = 2*n := by dsimp [n]; omega
      let zs := low d ys ++ List.replicate n d
      have hz : ∀ a ∈ zs, a ≤ d := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact of_decide_eq_true (List.mem_filter.mp ha).2
        · exact (List.eq_of_mem_replicate ha).le
      have hzMass : mass d zs = mass d (low d ys)+n := by simp [mass,zs]
      have eq : mass d xs = mass d zs := by omega
      have hrec := ih hz eq
      have len : zs.length = (low d ys).length+n := by simp [zs]
      intro a ha
      by_cases ha' : a ≤ d
      · have hmem : a ∈ zs := List.mem_append_left _ (List.mem_filter.mpr ⟨ha,by simpa using ha'⟩)
        have := hrec a hmem
        omega
      · obtain rfl : a = d+1 := by have := hy a ha; omega
        have hp := List.count_pos_iff.mpr ha
        have hn0 : n ≠ 0 := by omega
        have hmem : d ∈ zs := List.mem_append_right _ (by simp [hn0])
        have := hrec d hmem
        omega
    · intro a ha
      have := hy a ha
      omega

lemma eval_row (D : ℕ) (xs : Shifts) : (row D xs).eval 1 = (mass D (xs.map Prod.fst) : ℤ) := by
  induction xs with
  | nil => simp [row, mass]
  | cons p xs ih => simp [row, mass, ih]

lemma entry_le {α : Type} (xs : List α) (g : α → ℕ) {p : α} (hp : p ∈ xs) :
    g p ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | ht
    · omega
    · have := ih ht
      omega

lemma vanishes (xs : Shifts) {s r B : ℕ} (hb : height xs ≤ B) (hr : s+B < r) :
    binomialSum xs s r = 0 := by
  unfold binomialSum
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have := (height_iff.mp hb p hp).2
  exact Nat.choose_eq_zero_of_lt (by omega)

def bound (xs : Shifts) : ℕ := 2*height xs + xs.length

lemma coordinates {xs ys : Shifts} (he : sameSum xs ys) (hlen : ys.length ≤ xs.length) :
    ∀ p ∈ ys, p.1 ≤ bound xs ∧ p.2 ≤ bound xs := by
  let D := height (xs++ys)
  let A := height xs
  have hx : ∀ a ∈ xs.map Prod.fst, a ≤ A := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact (height_iff.mp (le_refl A) p hp).1
  have hy : ∀ a ∈ ys.map Prod.fst, a ≤ D := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact (height_iff.mp (le_refl D) p (List.mem_append_right _ hp)).1
  have hmass : mass D (xs.map Prod.fst) = mass D (ys.map Prod.fst) := by
    have hh := congrArg (fun P : ℤ[X] => P.eval 1) (eq_row he)
    change (row D xs).eval 1 = (row D ys).eval 1 at hh
    rw [eval_row,eval_row] at hh
    exact_mod_cast hh
  intro p hp
  have ha := massBound hx hy hmass p.1 (List.mem_map_of_mem hp)
  rw [List.length_map] at ha
  have hb : p.2 ≤ A+p.1 := by
    by_contra hn
    let r := D-p.1+p.2
    have hc := hy p.1 (List.mem_map_of_mem hp)
    have hr : D+A < r := by dsimp [r]; omega
    have h := he D r (offsets_iff.mpr ⟨le_rfl,by omega⟩)
    rw [vanishes xs (le_refl A) hr] at h
    have hpos := entry_le ys (fun q => Nat.choose (D-q.1) (r-q.2)) hp
    change (D-p.1).choose (r-p.2) ≤ binomialSum ys D r at hpos
    have hh : r-p.2 = D-p.1 := by simp [r]
    rw [hh,Nat.choose_self,←h] at hpos
    omega
  dsimp [bound,A] at *
  omega

lemma primHeight : Primrec height := by
  let T := Shifts × ((ℕ × ℕ) × ℕ)
  have p : Primrec (fun q : T => max (max q.2.1.1 q.2.1.2) q.2.2) :=
    Primrec.nat_max.comp (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0) p.to₂).of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons p xs ih => obtain ⟨a,b⟩ := p; simp [height, ← ih]

lemma primFactorial : Primrec Nat.factorial := by
  have step : Primrec₂ (fun k f : ℕ => (k+1)*f) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 1 step).of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((k+1)*·) ih

lemma primChoose : Primrec₂ Nat.choose := by
  have den : Primrec (fun q : ℕ × ℕ => q.2.factorial * (q.1-q.2).factorial) :=
    Primrec.nat_mul.comp (primFactorial.comp Primrec.snd) (primFactorial.comp Primrec.nat_sub)
  apply (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.nat_div.comp (primFactorial.comp Primrec.fst) den) (Primrec.const 0)).of_eq
  rintro ⟨n,k⟩
  by_cases h : k ≤ n
  · simp [h, Nat.choose_eq_factorial_div_factorial h]
  · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

lemma primSum : Primrec (fun q : Shifts × ℕ × ℕ => binomialSum q.1 q.2.1 q.2.2) := by
  let T := (Shifts × ℕ × ℕ) × (ℕ × ℕ)
  have s : Primrec (fun q : T => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have r : Primrec (fun q : T => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have terms := Primrec.list_map Primrec.fst (primChoose.comp
    (Primrec.nat_sub.comp s (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_sub.comp r (Primrec.snd.comp Primrec.snd))).to₂
  have sums : Primrec (fun l : List ℕ => l.sum) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.comp Primrec.nat_add Primrec.snd).to₂
  exact sums.comp terms

lemma allFold {α : Type} (f : α → Bool) (l : List α) :
    l.foldr (fun x b => f x && b) true = l.all f := by
  induction l <;> simp [*]

lemma primTest : Primrec₂ test := by
  let T := Shifts × Shifts
  let U := T × ℕ
  let H (q : T) := height (q.1++q.2)
  have hH : Primrec H := primHeight.comp Primrec.list_append
  have top : Primrec (fun q : T => 2*H q) := Primrec.nat_mul.comp (Primrec.const 2) hH
  have bot : Primrec (fun q : U => H q.1 + q.2) := Primrec.nat_add.comp (hH.comp Primrec.fst) Primrec.snd
  have coords := (top.comp (Primrec.fst : Primrec (Prod.fst : U → T))).pair bot
  have lhs : Primrec (fun q : U => binomialSum q.1.1 (2*H q.1) (H q.1+q.2)) :=
    primSum.comp ((Primrec.fst.comp Primrec.fst).pair coords)
  have rhs : Primrec (fun q : U => binomialSum q.1.2 (2*H q.1) (H q.1+q.2)) :=
    primSum.comp ((Primrec.snd.comp Primrec.fst).pair coords)
  have pb : Primrec (fun q : U => decide (binomialSum q.1.1 (2*H q.1) (H q.1+q.2) =
    binomialSum q.1.2 (2*H q.1) (H q.1+q.2))) := (Primrec.eq.comp lhs rhs).decide
  have ps : Primrec (fun q : T × (ℕ × Bool) =>
      decide (binomialSum q.1.1 (2*H q.1) (H q.1+q.2.1) =
        binomialSum q.1.2 (2*H q.1) (H q.1+q.2.1)) && q.2.2) :=
    Primrec.and.comp (pb.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp top)) (Primrec.const true) ps.to₂).of_eq
  rintro ⟨xs,ys⟩
  let B := H (xs,ys)
  exact allFold (fun i => decide (binomialSum xs (2*B) (B+i) = binomialSum ys (2*B) (B+i)))
    (List.range (2*B+1))

def alphabet (B : ℕ) : Shifts :=
  (List.range (B+1)).flatMap fun a => (List.range (B+1)).map fun b => (a,b)

lemma memAlphabet {B : ℕ} {p : ℕ × ℕ} : p ∈ alphabet B ↔ p.1 ≤ B ∧ p.2 ≤ B := by
  obtain ⟨a,b⟩ := p
  simp [alphabet, List.mem_flatMap]

def words (letters : Shifts) (n : ℕ) : List Shifts :=
  Nat.rec [[]] (fun _ ws => [] :: letters.flatMap (fun a => ws.map (List.cons a))) n

lemma memWords {letters : Shifts} {n : ℕ} {xs : Shifts} :
    xs ∈ words letters n ↔ xs.length ≤ n ∧ ∀ p ∈ xs, p ∈ letters := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons p xs =>
      change p :: xs ∈ [] :: letters.flatMap (fun a => (words letters n).map (List.cons a)) ↔ _
      simp [List.mem_flatMap, ih, and_assoc, and_left_comm, and_comm]

lemma primAlphabet : Primrec alphabet := by
  have rng : Primrec (fun n : ℕ => List.range (n+1)) := Primrec.list_range.comp Primrec.succ
  exact Primrec.list_flatMap rng
    (Primrec.list_map (rng.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

lemma primWords : Primrec₂ words := by
  let T := Shifts × (ℕ × List Shifts)
  have p : Primrec (fun q : T => q.1.flatMap fun a => q.2.2.map (List.cons a)) :=
    Primrec.list_flatMap Primrec.fst
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.nat_rec (Primrec.const [[]]) (Primrec.list_cons.comp (Primrec.const []) p).to₂

def step (xs alt best : Shifts) : Shifts :=
  if test xs alt = true ∧ alt.length < best.length then alt else best

def optimize (xs : Shifts) : Shifts :=
  (words (alphabet (bound xs)) xs.length).foldr (step xs) xs

lemma primOptimize : Primrec optimize := by
  let T := Shifts × (Shifts × Shifts)
  have b : Primrec bound := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) primHeight) Primrec.list_length
  have ws := primWords.comp (primAlphabet.comp b) Primrec.list_length
  have alt : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have best : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have ok : PrimrecPred (fun q : T => test q.1 q.2.1 = true) :=
    Primrec.eq.comp (primTest.comp Primrec.fst alt) (Primrec.const true)
  have short : PrimrecPred (fun q : T => q.2.1.length < q.2.2.length) :=
    Primrec.nat_lt.comp (Primrec.list_length.comp alt) (Primrec.list_length.comp best)
  exact Primrec.list_foldr ws Primrec.id (Primrec.ite (ok.and short) alt best).to₂

lemma foldSpec (xs : Shifts) (cs : List Shifts) (h : test xs xs = true) :
    let best := cs.foldr (step xs) xs
    test xs best = true ∧ best.length ≤ xs.length ∧
      ∀ alt ∈ cs, test xs alt = true → best.length ≤ alt.length := by
  induction cs with
  | nil => simp [h]
  | cons a cs ih =>
    dsimp only [List.foldr_cons] at ih ⊢
    let best := cs.foldr (step xs) xs
    change test xs best = true ∧ best.length ≤ xs.length ∧ _ at ih
    by_cases ha : test xs a = true ∧ a.length < best.length
    · rw [show step xs a best = a by simp [step, ha]]
      refine ⟨ha.1, ha.2.le.trans ih.2.1, ?_⟩
      intro alt hm ho
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact ha.2.le.trans (ih.2.2 alt hm ho)
    · rw [show step xs a best = best by simp [step, ha]]
      refine ⟨ih.1, ih.2.1, ?_⟩
      intro alt hm ho
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_of_not_gt (fun hh => ha ⟨ho,hh⟩)
      · exact ih.2.2 alt hm ho

lemma optimizeSpec (xs : Shifts) : sameSum xs (optimize xs) ∧
    ∀ ys, sameSum xs ys → (optimize xs).length ≤ ys.length := by
  have hs : test xs xs = true := (test_iff xs xs).mpr (fun _ _ _ => rfl)
  obtain ⟨h, hl, hmin⟩ := foldSpec xs (words (alphabet (bound xs)) xs.length) hs
  refine ⟨(test_iff _ _).mp h, ?_⟩
  intro ys hy
  by_cases hys : ys.length ≤ xs.length
  · exact hmin ys (memWords.mpr ⟨hys, fun p hp => memAlphabet.mpr (coordinates hy hys p hp)⟩)
      ((test_iff _ _).mpr hy)
  · exact hl.trans (le_of_not_ge hys)
end BinOptimize

open BinOptimize in
theorem OMA.solution : type_of% @OMA.S_mo_187854.main := by
  refine ⟨optimize, primOptimize.to_comp, ?_⟩
  intro xs
  refine ⟨(sameSum_iff _ _).mp (optimizeSpec xs).1, ?_⟩
  intro ys hy
  exact (optimizeSpec xs).2 ys ((sameSum_iff _ _).mpr hy)