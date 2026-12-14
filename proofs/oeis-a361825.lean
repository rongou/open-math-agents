import OMAStatements.S_oeis_a361825

namespace OMA.A361825

open OMA.S_oeis_a361825

def Pick (s p : ℕ) : Prop := IsLeast {q : ℕ | q.Prime ∧ ¬q ∣ s} p

def Used (a : ℕ → ℕ) (b m : ℕ) : Prop := ∃ i, i < b ∧ a i = m

def Best (a : ℕ → ℕ) (b p m : ℕ) : Prop :=
  IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ i, i < b → a i ≠ v} m

def Rule (a : ℕ → ℕ) : Prop := ∀ n : ℕ, ∃ p : ℕ,
  Pick (a n + a (n+1)) p ∧ Best a (n+2) p (a (n+2))

theorem listLength (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

theorem nextEq {b : ℕ → ℕ} (hr : Rule b) (k : ℕ) (l : List ℕ)
    (h0 : l.getD 0 0 = b (k+1)) (h1 : l.getD 1 0 = b k)
    (hm : ∀ m, m ∈ l ↔ Used b (k+2) m) : next l = b (k+2) := by
  obtain ⟨p,hp,hb⟩ := hr k
  have hpe : leastNonDivPrime (b k + b (k+1)) = p := hp.csInf_eq
  unfold next
  rw [h0,h1,add_comm (b (k+1)),hpe]
  apply IsLeast.csInf_eq
  have he (m : ℕ) : (0 < m ∧ m ∉ l ∧ p ∣ m) ↔
      (0 < m ∧ p ∣ m ∧ ∀ i, i < k+2 → b i ≠ m) := by
    rw [hm, Used]
    push Not
    tauto
  exact ⟨(he _).mpr hb.1, fun m h => hb.2 ((he _).mp h)⟩

theorem termsEq {b : ℕ → ℕ} (h0 : b 0 = 1) (h1 : b 1 = 2) (hr : Rule b) (k : ℕ) :
    (∀ i < k+2, (terms k).getD i 0 = b (k+1-i)) ∧
    (∀ m, m ∈ terms k ↔ Used b (k+2) m) := by
  induction k with
  | zero =>
    constructor
    · intro i hi
      interval_cases i
      · simpa [terms, List.getD_cons_zero] using h1.symm
      · simpa [terms, List.getD_cons_zero, List.getD_cons_succ] using h0.symm
    · intro m
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false, Used]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, h1⟩
        · exact ⟨0, by decide, h0⟩
      · rintro ⟨i,hi,he⟩
        interval_cases i <;> simp_all
  | succ k ih =>
    have e := nextEq hr k (terms k) (by simpa using ih.1 0 (by omega))
      (by simpa using ih.1 1 (by omega)) ih.2
    constructor
    · intro i hi
      rw [terms, e]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getD_cons_succ, ih.1 i (by omega)]
        congr 1 <;> omega
    · intro m
      rw [terms, e, List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨i,hi,he⟩)
        · exact ⟨k+2, by omega, rfl⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i,hi,he⟩
        by_cases ht : i = k+2
        · exact Or.inl (ht ▸ he.symm)
        · exact Or.inr ⟨i, by omega, he⟩

theorem seqEq {b : ℕ → ℕ} (h0 : b 0 = 1) (h1 : b 1 = 2) (hr : Rule b)
    (n : ℕ) (hn : 1 ≤ n) : a n = b (n-1) := by
  unfold a
  rw [List.getD_reverse _ (by rw [listLength]; omega)]
  rw [listLength, (termsEq h0 h1 hr n).1 _ (by omega)]
  congr 1
  omega

open Finset

theorem leastPrime (s : ℕ) (hs : 0 < s) : ∃ p : ℕ, Pick s p := by
  have h : ∃ q, Nat.Prime q ∧ ¬ q ∣ s := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (s + 1)
    exact ⟨q, hp, fun hd => by have := Nat.le_of_dvd hs hd; omega⟩
  exact ⟨Nat.find h, Nat.isLeast_find h⟩

theorem construct : ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ Rule a := by
  classical
  have step : ∀ n (f : (i : ℕ) → i < n + 2 → ℕ),
      ∃ m : ℕ, 0 < m ∧ (0 < f n (by omega) + f (n+1) (by omega) →
        ∃ p : ℕ, Pick (f n (by omega) + f (n+1) (by omega)) p ∧
        IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ i (hi : i < n+2), f i hi ≠ v} m) := by
    intro n f
    by_cases h : 0 < f n (by omega) + f (n+1) (by omega)
    · obtain ⟨p, hp⟩ := leastPrime _ h
      let F : ℕ → ℕ := fun i => if hi : i < n+2 then f i hi else 0
      let M := (Finset.range (n+2)).sup F
      have hp' : Nat.Prime p := hp.1.1
      have hex : ∃ v, 0 < v ∧ p ∣ v ∧ ∀ i (hi : i < n+2), f i hi ≠ v := by
        refine ⟨p * (M+1), Nat.mul_pos hp'.pos (by omega), dvd_mul_right _ _, ?_⟩
        intro i hi he
        have hb : F i ≤ M := Finset.le_sup (f := F) (Finset.mem_range.mpr hi)
        change (if ht : i < n+2 then f i ht else 0) ≤ M at hb
        rw [dif_pos hi, he] at hb
        have hc : M+1 ≤ p * (M+1) := by simpa using Nat.mul_le_mul_right (M+1) hp'.one_lt.le
        omega
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, fun _ => ⟨p, hp, Nat.isLeast_find hex⟩⟩
    · exact ⟨1, by decide, fun h' => (h h').elim⟩
  let F : (n : ℕ) → ((i : ℕ) → i < n → ℕ) → ℕ
    | 0, _ => 1
    | 1, _ => 2
    | n+2, f => (step n f).choose
  let a : ℕ → ℕ := Nat.strongRec (motive := fun _ => ℕ) F
  have ha0 : a 0 = 1 := (Nat.strongRec_eq F 0).trans rfl
  have ha1 : a 1 = 2 := (Nat.strongRec_eq F 1).trans rfl
  have ha (n : ℕ) : a (n+2) = (step n (fun i _ => a i)).choose :=
    (Nat.strongRec_eq F (n+2)).trans rfl
  have pos (n : ℕ) : 0 < a n := by
    rcases n with _ | _ | n
    · simp [ha0]
    · simp [ha1]
    · rw [ha n]; exact (step n (fun i _ => a i)).choose_spec.1
  refine ⟨a, ha0, ha1, fun n => ?_⟩
  rw [ha n]
  exact (step n (fun i _ => a i)).choose_spec.2 (by have := pos n; omega)

theorem inj (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 2) (hr : Rule a) :
    Function.Injective a := by
  have h (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    rcases j with _ | _ | j
    · omega
    · have : i = 0 := by omega
      simp [this, h0, h1]
    · obtain ⟨p, hp, hm⟩ := hr j
      exact hm.1.2.2 i hij
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact h i j hij he
  · exact h j i hij he.symm

theorem smaller {s p q : ℕ} (hp : Pick s p) (hq : q.Prime) (hlt : q < p) : q ∣ s := by
  by_contra hn
  exact (not_le_of_gt hlt) (hp.2 (show q.Prime ∧ ¬q ∣ s from ⟨hq,hn⟩))

theorem bestLe {a : ℕ → ℕ} {b p m t : ℕ} (h : Best a b p m) (ht : 0 < t)
    (hd : p ∣ t) (hu : ¬ Used a b t) : m ≤ t :=
  h.2 (show 0 < t ∧ p ∣ t ∧ ∀ i, i < b → a i≠t from ⟨ht, hd, fun i hi ei => hu ⟨i,hi,ei⟩⟩)

theorem bestFresh {a : ℕ → ℕ} {b p m : ℕ} (h : Best a b p m) : ¬ Used a b m := by
  rintro ⟨i,hi,he⟩
  exact h.1.2.2 i hi he

theorem leastEven {a : ℕ → ℕ} (hr : Rule a) {n m : ℕ}
    (hs : ¬2 ∣ a n + a (n+1))
    (hc : ∀ t : ℕ, 0 < t → (Used a (n+2) (2*t) ↔ t ≤ m)) :
    a (n+2) = 2*(m+1) := by
  obtain ⟨p, hp, he⟩ := hr n
  have h : p ≤ 2 := hp.2 (show Nat.Prime 2 ∧ ¬2 ∣ a n + a (n+1) from ⟨Nat.prime_two, hs⟩)
  have hl : 2 ≤ p := (show Nat.Prime p from hp.1.1).two_le
  have e : p=2 := by omega
  subst p
  have b := bestLe he (show 0 < 2*(m+1) by omega) (dvd_mul_right _ _) (by
    intro hu
    have := (hc (m+1) (by omega)).mp hu
    omega)
  obtain ⟨pos, ⟨t, ht⟩, fresh⟩ := he.1
  by_contra hn
  have hu := (hc t (by omega)).mpr (by omega)
  rw [← ht] at hu
  exact bestFresh he hu

theorem usedSucc {a : ℕ → ℕ} {n m : ℕ} : Used a (n+1) m ↔ Used a n m ∨ a n = m := by
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases e : i=n
    · exact Or.inr (e ▸ h)
    · exact Or.inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, h⟩

def ParityBlock (a : ℕ → ℕ) (k : ℕ) : Prop :=
  a (3*k+1) = 4*k+2 ∧ a (3*k+2) = 4*k+4 ∧ ¬2 ∣ a (3*k+3)

theorem oldEven {a : ℕ → ℕ} (h0 : a 0=1) {k : ℕ}
    (prev : ∀ j < k, ParityBlock a j)
    (t : ℕ) (ht : 0 < t) : Used a (3*k+1) (2*t) ↔ t ≤ 2*k := by
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases hz : i=0
    · rw [hz,h0] at he; omega
    let j := (i-1)/3
    have hj : j < k := by dsimp [j]; omega
    obtain ⟨e1,e2,e3⟩ := prev j hj
    have hh : i=3*j+1 ∨ i=3*j+2 ∨ i=3*j+3 := by dsimp [j]; omega
    rcases hh with hh|hh|hh
    · rw [hh,e1] at he; omega
    · rw [hh,e2] at he; omega
    · rw [← hh,he] at e3; omega
  · intro h
    let j := (t-1)/2
    have hj : j < k := by dsimp [j]; omega
    obtain ⟨e1,e2,_⟩ := prev j hj
    have hh : t=2*j+1 ∨ t=2*j+2 := by dsimp [j]; omega
    rcases hh with hh|hh
    · exact ⟨3*j+1, by omega, by omega⟩
    · exact ⟨3*j+2, by omega, by omega⟩

theorem blockEvens {a : ℕ → ℕ} (h0 : a 0=1) (h1 : a 1=2) (hr : Rule a) (k : ℕ)
    (prev : ∀ j < k, ParityBlock a j) : a (3*k+1) = 4*k+2 ∧ a (3*k+2) = 4*k+4 := by
  have he : a (3*k+1)=4*k+2 := by
    by_cases h : k=0
    · simpa [h] using h1
    let n := 3*k-1
    have hn : n+2=3*k+1 := by dsimp [n]; omega
    obtain ⟨_,e2,e3⟩ := prev (k-1) (by omega)
    have hs : ¬2 ∣ a n + a (n+1) := by
      rw [show n=3*(k-1)+2 by dsimp [n]; omega,
          show 3*(k-1)+2+1=3*(k-1)+3 by omega, e2]
      omega
    have hh := leastEven hr (m := 2*k) hs (by rw [hn]; exact oldEven h0 prev)
    rw [hn] at hh
    omega
  refine ⟨he, ?_⟩
  have ho : ¬2 ∣ a (3*k) := by
    by_cases h : k=0
    · simp [h,h0]
    · rw [show 3*k=3*(k-1)+3 by omega]
      exact (prev (k-1) (by omega)).2.2
  have hs : ¬2 ∣ a (3*k) + a (3*k+1) := by rw [he]; omega
  have hh := leastEven hr (m := 2*k+1) hs (by
    intro t ht
    rw [show 3*k+2=3*k+1+1 by omega, usedSucc, oldEven h0 prev t ht, he]
    omega)
  omega

theorem oldEvenFull {a : ℕ → ℕ} (h0 : a 0=1) {k : ℕ}
    (prev : ∀ j < k, ParityBlock a j)
    (e1 : a (3*k+1)=4*k+2) (e2 : a (3*k+2)=4*k+4) {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) :
    Used a (3*k+3) m ↔ m < 4*k+6 := by
  obtain ⟨t,rfl⟩ := he
  rw [show 3*k+3=3*k+1+1+1 by omega, usedSucc, usedSucc, oldEven h0 prev t (by omega),
    show 3*k+1+1=3*k+2 by omega, e1,e2]
  omega

theorem oldOdd {a : ℕ → ℕ} (h0 : a 0=1) {k m : ℕ}
    (ev : ∀ j ≤ k, a (3*j+1)=4*j+2 ∧ a (3*j+2)=4*j+4) (ho : ¬2 ∣ m) :
    Used a (3*k+3) m ↔ m=1 ∨ ∃ j, j < k ∧ a (3*j+3)=m := by
  constructor
  · rintro ⟨i,hi,he⟩
    by_cases h : i=0
    · exact Or.inl (he.symm.trans (h ▸ h0))
    let j := (i-1)/3
    have hj : j≤k := by dsimp [j]; omega
    have hh : i=3*j+1 ∨ i=3*j+2 ∨ i=3*j+3 := by dsimp [j]; omega
    rcases hh with hh|hh|hh
    · rw [hh,(ev j hj).1] at he; omega
    · rw [hh,(ev j hj).2] at he; omega
    · exact Or.inr ⟨j,by omega,hh ▸ he⟩
  · rintro (rfl | ⟨j,hj,he⟩)
    · exact ⟨0,by omega,h0⟩
    · exact ⟨3*j+3,by omega,he⟩

theorem blockRule {a : ℕ → ℕ} (hr : Rule a) {k : ℕ}
    (e1 : a (3*k+1)=4*k+2) (e2 : a (3*k+2)=4*k+4) :
    ∃ p, Pick (2*(4*k+3)) p ∧ Best a (3*k+3) p (a (3*k+3)) := by
  obtain ⟨p,hp,hm⟩ := hr (3*k+1)
  rw [show 3*k+1+1=3*k+2 by omega, e1,e2, show 4*k+2+(4*k+4)=2*(4*k+3) by omega] at hp
  exact ⟨p,hp,hm⟩

def T3 (k : ℕ) : Prop := ¬3 ∣ 4*k+3
def T5 (k : ℕ) : Prop := 3 ∣ 4*k+3 ∧ ¬5 ∣ 4*k+3
def v3 (k : ℕ) : ℕ := 12*(k/3) + if k%3=1 then 3 else 9
def v5 (k : ℕ) : ℕ := 60*(k/15) + if k%15=0 then 5 else if k%15=6 then 25 else if k%15=9 then 35 else 55

theorem values3 (k : ℕ) (h : T3 k) : 1 < v3 k ∧ ¬2 ∣ v3 k ∧ 3 ∣ v3 k ∧ v3 k < 4*k+6 := by
  unfold T3 at h
  unfold v3
  split <;> omega

theorem values5 (k : ℕ) (h : T5 k) : 1 < v5 k ∧ ¬2 ∣ v5 k ∧ ¬3 ∣ v5 k ∧ 5 ∣ v5 k ∧
    (∀ m : ℕ, 2 ∣ m → 5 ∣ m → m ≤ v5 k → m < 4*k+6) := by
  rcases h with ⟨h3,h5⟩
  unfold v5
  repeat' split
  all_goals
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro m hm hm' hb
    omega

theorem at3 (m : ℕ) (ho : ¬2 ∣ m) (h3 : 3 ∣ m) : ∃ j, T3 j ∧ v3 j = m := by
  by_cases h : m%12=3
  · refine ⟨3*(m/12)+1, ?_⟩
    unfold T3 v3
    split <;> omega
  · refine ⟨3*(m/12)+2, ?_⟩
    unfold T3 v3
    split <;> omega

theorem at5 (m : ℕ) (ho : ¬2 ∣ m) (h3 : ¬3 ∣ m) (h5 : 5 ∣ m) : ∃ j, T5 j ∧ v5 j = m := by
  by_cases h : m%60=5
  · refine ⟨15*(m/60), ?_⟩
    unfold T5 v5
    split <;> omega
  by_cases h' : m%60=25
  · refine ⟨15*(m/60)+6, ?_⟩
    unfold T5 v5
    repeat' split
    all_goals omega
  by_cases h'' : m%60=35
  · refine ⟨15*(m/60)+9, ?_⟩
    unfold T5 v5
    repeat' split
    all_goals omega
  · refine ⟨15*(m/60)+12, ?_⟩
    unfold T5 v5
    repeat' split
    all_goals omega

theorem mono3 {j k : ℕ} (hj : T3 j) (hk : T3 k) (h : j < k) : v3 j < v3 k := by
  unfold T3 at hj hk
  unfold v3
  split <;> split <;> omega

theorem mono5 {j k : ℕ} (hj : T5 j) (hk : T5 k) (h : j < k) : v5 j < v5 k := by
  rcases hj with ⟨hj3,hj5⟩
  rcases hk with ⟨hk3,hk5⟩
  unfold v5
  repeat' split
  all_goals omega

theorem cross35 {j k : ℕ} (_hj : T3 j) (hk : T5 k) (hm : 5 ∣ v3 j) (hb : v3 j ≤ v5 k) : j < k := by
  rcases hk with ⟨hk3,hk5⟩
  by_cases h : j%3=1 <;> simp only [v3,h,if_true,if_false] at hm hb
  all_goals unfold v5 at hb
  all_goals repeat' split at hb
  all_goals omega

theorem high3 {j k : ℕ} (_hj : T3 j) (hk : 3 ∣ 4*k+3) (hb : v3 j < 4*k+3) : j < k := by
  unfold v3 at hb
  split at hb <;> omega

theorem high5 {j k : ℕ} (hj : T5 j) (hk : 3 ∣ 4*k+3) (hk' : 5 ∣ 4*k+3) (hb : v5 j < 4*k+3) : j < k := by
  rcases hj with ⟨hj3,hj5⟩
  unfold v5 at hb
  repeat' split at hb
  all_goals omega

def Small (p : ℕ) : Finset ℕ := (range p).filter (fun q => 2 < q ∧ q.Prime)
def P (p : ℕ) : ℕ := ∏ q ∈ Small p, q

theorem smallMem {q p : ℕ} : q ∈ Small p ↔ q < p ∧ 2 < q ∧ q.Prime := by
  simp [Small]

theorem primeCoprime {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)

theorem productDvd {p s : ℕ} (h : ∀ q, q.Prime → 2 < q → q < p → q ∣ s) : P p ∣ s := by
  unfold P
  apply Finset.prod_dvd_of_isRelPrime (s := id)
  · intro x hx y hy hne
    exact Nat.coprime_iff_isRelPrime.mp (primeCoprime (smallMem.mp hx).2.2 (smallMem.mp hy).2.2 hne)
  · intro q hq
    exact h q (smallMem.mp hq).2.2 (smallMem.mp hq).2.1 (smallMem.mp hq).1

theorem productOdd (p : ℕ) : (P p).Coprime 2 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  exact primeCoprime (smallMem.mp hq).2.2 Nat.prime_two (by have := (smallMem.mp hq).2.1; omega)

theorem productPos (p : ℕ) : 0 < P p := by
  have h := Nat.coprime_two_right.mp (productOdd p)
  obtain ⟨v, hv⟩ := h
  omega

theorem productNotDvd {p : ℕ} (hp : p.Prime) : ¬p ∣ P p := by
  apply hp.coprime_iff_not_dvd.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (primeCoprime (smallMem.mp hq).2.2 hp (by have := (smallMem.mp hq).1; omega)).symm

theorem splitProduct {p : ℕ} (hp : 7 ≤ p) : ∃ q D : ℕ, q.Prime ∧ 5 ≤ q ∧ 3 ≤ D ∧ p ≤ 2*q ∧
    P p = q*D ∧ ∀ r, r ∈ Small p → r ≠ q → r ∣ D := by
  have h5 : 5 ∈ Small p := smallMem.mpr ⟨by omega, by decide, Nat.prime_five⟩
  let q := (Small p).max' ⟨5,h5⟩
  have hq : q ∈ Small p := Finset.max'_mem _ _
  have hqb : 5 ≤ q := Finset.le_max' _ _ h5
  let D := ∏ r ∈ (Small p).erase q, r
  have eq : P p = q*D := (Finset.mul_prod_erase (Small p) id hq).symm
  obtain ⟨r, hrp, hqr, hrq⟩ := Nat.bertrand q (by omega)
  have hpb : p ≤ 2*q := by
    by_contra hh
    have hr : r ∈ Small p := smallMem.mpr ⟨by omega, by omega, hrp⟩
    exact (not_le_of_gt hqr) (Finset.le_max' _ _ hr)
  have hD (r : ℕ) (hr : r ∈ Small p) (hne : r ≠ q) : r ∣ D :=
    Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hdpos : 0 < D := by
    have h := productPos p
    rw [eq] at h
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)
  have h3 : 3 ∈ Small p := smallMem.mpr ⟨by omega, by decide, Nat.prime_three⟩
  exact ⟨q, D, (smallMem.mp hq).2.2, hqb, Nat.le_of_dvd hdpos (hD 3 h3 (by omega)), hpb, eq, hD⟩

-- Each pair of multipliers adjacent to 2*D*j supplies one candidate.
theorem candidates {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk : P p ∣ 4*k+3) :
    ∃ f : Fin (k / P p + 1) → ℕ, Function.Injective f ∧ ∀ i,
      1 < f i ∧ f i < 4*k+3 ∧ p ∣ f i ∧ ∀ r, r.Prime → r < p → ¬r ∣ f i := by
  obtain ⟨q,D,hqp,hq,hD,hpq,heq,hds⟩ := splitProduct hp7
  let N := P p
  let l := k/N
  have hN : 0 < N := productPos p
  have hpn : p < N := by change p < P p; rw [heq]; nlinarith
  have hlo : N*l ≤ k := Nat.mul_div_le k N
  have hNdiv : N ∣ (4*k+3) - 4*(N*l) := Nat.dvd_sub hk (by exact ⟨4*l, by ring⟩)
  have hgap : N ≤ (4*k+3) - 4*(N*l) := Nat.le_of_dvd (by omega) hNdiv
  have hle : 2*D*p ≤ 4*N := by
    change 2*D*p ≤ 4*P p
    rw [heq]
    nlinarith
  let c : ℕ → ℕ := fun j => if q ∣ 2*(D*j)+1 then 2*(D*j)-1 else 2*(D*j)+1
  have cb (j : ℕ) : 1 ≤ c j ∧ 2*(D*j)-1 ≤ c j ∧ c j ≤ 2*(D*j)+1 ∧ ¬2 ∣ c j := by
    dsimp [c]
    split
    · rename_i h
      have hn : j ≠ 0 := by rintro rfl; simpa using hqp.not_dvd_one h
      have : 0 < D*j := Nat.mul_pos (by omega) (by omega)
      omega
    · omega
  have cq (j : ℕ) : ¬q ∣ c j := by
    dsimp [c]
    split
    · rename_i h
      intro h'
      have hn : j ≠ 0 := by rintro rfl; simpa using hqp.not_dvd_one h
      have : 0 < D*j := Nat.mul_pos (by omega) (by omega)
      have hh := Nat.dvd_sub h h'
      rw [show 2*(D*j)+1-(2*(D*j)-1)=2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · assumption
  have cr (j r : ℕ) (hr : r.Prime) (hrp : r < p) : ¬r ∣ c j := by
    by_cases hr2 : r=2
    · simpa [hr2] using (cb j).2.2.2
    by_cases hrq : r=q
    · simpa [hrq] using cq j
    have hrD := hds r (smallMem.mpr ⟨hrp, by have := hr.two_le; omega, hr⟩) hrq
    have hd : r ∣ 2*(D*j) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hrD _) _
    dsimp [c]
    split
    · rename_i h
      intro h'
      have hn : j ≠ 0 := by rintro rfl; simpa using hqp.not_dvd_one h
      have : 0 < D*j := Nat.mul_pos (by omega) (by omega)
      have hh := Nat.dvd_sub hd h'
      rw [show 2*(D*j)-(2*(D*j)-1)=1 by omega] at hh
      exact hr.not_dvd_one hh
    · intro hd'
      have hh := Nat.dvd_sub hd' hd
      rw [show 2*(D*j)+1-2*(D*j)=1 by omega] at hh
      exact hr.not_dvd_one hh
  refine ⟨fun i => p*c i, ?_, ?_⟩
  · apply StrictMono.injective
    intro i j hij
    have hij' : (i : ℕ)+1 ≤ j := hij
    have hmul := Nat.mul_le_mul_left D hij'
    have hs : c i < c j := by
      have h1 := (cb i).2.2.1
      have h2 := (cb j).2.1
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    exact Nat.mul_lt_mul_of_pos_left hs hp.pos
  · intro i
    change 1 < p*c i ∧ p*c i < 4*k+3 ∧ p ∣ p*c i ∧ ∀ r, r.Prime → r < p → ¬r ∣ p*c i
    have hi : (i : ℕ) ≤ l := Nat.le_of_lt_succ i.isLt
    have hh := Nat.mul_le_mul_right l hle
    rw [show (4*N)*l=4*(N*l) by ring] at hh
    have hbound : p*c i ≤ 4*(N*l) + p := calc
      p*c i ≤ p*(2*(D*i)+1) := Nat.mul_le_mul_left p (cb i).2.2.1
      _ ≤ p*(2*(D*l)+1) := by gcongr
      _ = (2*D*p)*l+p := by ring
      _ ≤ _ := by omega
    refine ⟨by have := Nat.mul_le_mul_left p (cb i).1; simp only [Nat.mul_one] at this; omega,
      by omega, dvd_mul_right _ _, fun r hr hrp => ?_⟩
    exact hr.not_dvd_mul (fun hd => (ne_of_lt hrp) ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)) (cr i r hr hrp)

theorem pickProduct {p q j : ℕ} (hq : Pick (2*(4*j+3)) q) (h : p≤q) : P p ∣ 4*j+3 := by
  apply productDvd
  intro r hr h2 hlt
  exact (primeCoprime hr Nat.prime_two (by omega)).dvd_of_dvd_mul_left (smaller hq hr (by omega))

-- Earlier blocks that can use these candidates lie in one residue class modulo P p.
theorem highFresh {a : ℕ → ℕ} (h0 : a 0=1) (hr : Rule a) {k p : ℕ}
    (ev : ∀ j ≤ k, a (3*j+1)=4*j+2 ∧ a (3*j+2)=4*j+4)
    (hp : Pick (2*(4*k+3)) p) (hp7 : 7 ≤ p) :
    ∃ m, 1 < m ∧ m < 4*k+3 ∧ p ∣ m ∧ ¬ Used a (3*k+3) m := by
  classical
  let N := P p
  have hk : N ∣ 4*k+3 := pickProduct hp le_rfl
  obtain ⟨f, hf, hf'⟩ := candidates hp.1.1 hp7 hk
  by_contra hn
  have ex (i : Fin (k/N+1)) : ∃ j, j < k ∧ a (3*j+3)=f i ∧ N ∣ 4*j+3 := by
    obtain ⟨hm, hb, hd, hnd⟩ := hf' i
    have hu : Used a (3*k+3) (f i) := by
      by_contra h
      exact hn ⟨f i,hm,hb,hd,h⟩
    obtain h | ⟨j,hj,he⟩ := (oldOdd h0 ev (hnd 2 Nat.prime_two (by omega))).mp hu
    · omega
    obtain ⟨q,hq,hqm⟩ := blockRule hr (ev j (by omega)).1 (ev j (by omega)).2
    have hq' : p ≤ q := by
      by_contra! hh
      exact hnd q hq.1.1 hh (he ▸ hqm.1.2.1)
    exact ⟨j,hj,he,pickProduct hq hq'⟩
  choose j hj ha hjd using ex
  have hc : N.Coprime 4 := by
    change (P p).Coprime 4
    simpa using (productOdd p).mul_right (productOdd p)
  have hdiv (i : Fin (k/N+1)) : N ∣ k-j i := hc.dvd_of_dvd_mul_left (by
    have hd := Nat.dvd_sub hk (hjd i)
    rw [show 4*k+3-(4*j i+3)=4*(k-j i) by have := hj i; omega] at hd
    exact hd)
  have hpos (i : Fin (k/N+1)) : 0 < (k-j i)/N := by
    have hd := Nat.mul_div_cancel' (hdiv i)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hd
    have := hj i
    omega
  let g : Fin (k/N+1) → Fin (k/N) := fun i => ⟨(k-j i)/N-1, by
    have hh : (k-j i)/N ≤ k/N := Nat.div_le_div_right (Nat.sub_le _ _)
    have := hpos i
    omega⟩
  have hg : Function.Injective g := by
    intro i i' he
    have he' : (k-j i)/N-1 = (k-j i')/N-1 := congrArg Fin.val he
    have e : (k-j i)/N=(k-j i')/N := by have := hpos i; have := hpos i'; omega
    have hd := Nat.mul_div_cancel' (hdiv i)
    rw [e, Nat.mul_div_cancel' (hdiv i')] at hd
    have hjj : j i=j i' := by have := hj i; have := hj i'; omega
    apply hf
    rw [← ha i, ← ha i', hjj]
  have hh : k/N+1 ≤ k/N := by simpa using Fintype.card_le_of_injective g hg
  omega

def Block (a : ℕ → ℕ) (k : ℕ) : Prop := ParityBlock a k ∧
  (T3 k → a (3*k+3)=v3 k) ∧ (¬ T3 k → ¬3 ∣ a (3*k+3)) ∧
  (T5 k → a (3*k+3)=v5 k) ∧ (¬ T5 k → 5 ∣ a (3*k+3) → 3 ∣ a (3*k+3))

theorem blocks {a : ℕ → ℕ} (h0 : a 0=1) (h1 : a 1=2) (hr : Rule a) (k : ℕ) : Block a k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev (j : ℕ) (hj : j < k) : ParityBlock a j := (ih j hj).1
    obtain ⟨e1,e2⟩ := blockEvens h0 h1 hr k prev
    have ev (j : ℕ) (hj : j≤k) : a (3*j+1)=4*j+2 ∧ a (3*j+2)=4*j+4 := by
      by_cases h : j=k
      · subst j; exact ⟨e1,e2⟩
      · obtain ⟨he1,he2,_⟩ := prev j (by omega)
        exact ⟨he1,he2⟩
    obtain ⟨p,hp,hm⟩ := blockRule hr e1 e2
    have hp2 : 2 < p := by
      have hb := (show Nat.Prime p from hp.1.1).two_le
      have hnd : ¬p ∣ 2*(4*k+3) := hp.1.2
      by_contra! h
      have e : p=2 := by omega
      subst p
      exact hnd (dvd_mul_right _ _)
    have coverEven {m : ℕ} (hm0 : 0 < m) (he : 2 ∣ m) (hb : m < 4*k+6) : Used a (3*k+3) m :=
      (oldEvenFull h0 prev e1 e2 hm0 he).mpr hb
    have cover3 {m : ℕ} (ho : ¬2 ∣ m) (hd : 3 ∣ m)
        (h : ∀ j, T3 j → v3 j=m → j < k) : Used a (3*k+3) m := by
      obtain ⟨j,hj,he⟩ := at3 m ho hd
      have hj' := h j hj he
      exact ⟨3*j+3,by omega,((ih j hj').2.1 hj).trans he⟩
    have cover5 {m : ℕ} (ho : ¬2 ∣ m) (hn3 : ¬3 ∣ m) (hd : 5 ∣ m)
        (h : ∀ j, T5 j → v5 j=m → j < k) : Used a (3*k+3) m := by
      obtain ⟨j,hj,he⟩ := at5 m ho hn3 hd
      have hj' := h j hj he
      exact ⟨3*j+3,by omega,((ih j hj').2.2.2.1 hj).trans he⟩
    by_cases h3 : T3 k
    · have hpp : p=3 := by
        have hnd : ¬3 ∣ 2*(4*k+3) := Nat.prime_three.not_dvd_mul (by decide) h3
        have hb : p≤3 := hp.2 (show Nat.Prime 3 ∧ ¬3 ∣ 2*(4*k+3) from ⟨Nat.prime_three,hnd⟩)
        omega
      subst p
      obtain ⟨hv,ho,hd,hb⟩ := values3 k h3
      have le := bestLe hm (lt_trans (by decide : 0 < 1) hv) hd (by
        intro hu
        obtain he | ⟨j,hj,he⟩ := (oldOdd h0 ev ho).mp hu
        · omega
        by_cases hj3 : T3 j
        · rw [(ih j hj).2.1 hj3] at he
          have := mono3 hj3 h3 hj
          omega
        · exact (ih j hj).2.2.1 hj3 (he ▸ hd))
      have eq : a (3*k+3)=v3 k := by
        by_contra hne
        have hb' : a (3*k+3) < v3 k := by omega
        apply bestFresh hm
        by_cases he : 2 ∣ a (3*k+3)
        · exact coverEven hm.1.1 he (by omega)
        · refine cover3 he hm.1.2.1 (fun j hj hEq => ?_)
          by_contra! hn
          rcases eq_or_lt_of_le hn with h | h
          · subst j; omega
          · have := mono3 h3 hj h; omega
      exact ⟨⟨e1,e2,eq ▸ ho⟩, fun _ => eq, fun hn => (hn h3).elim,
        fun ht => (h3 ht.1).elim, fun _ _ => eq ▸ hd⟩
    have h3d : 3 ∣ 4*k+3 := Classical.not_not.mp h3
    by_cases h5 : T5 k
    · have hpp : p=5 := by
        have hnd : ¬5 ∣ 2*(4*k+3) := Nat.prime_five.not_dvd_mul (by decide) h5.2
        have hb : p≤5 := hp.2 (show Nat.Prime 5 ∧ ¬5 ∣ 2*(4*k+3) from ⟨Nat.prime_five,hnd⟩)
        have hnp3 : p≠3 := fun he => hp.1.2 (he ▸ dvd_mul_of_dvd_right h3d 2)
        have hnp4 : p≠4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp.1.1)
        omega
      subst p
      obtain ⟨hv,ho,hn3,hd,hb⟩ := values5 k h5
      have le := bestLe hm (lt_trans (by decide : 0 < 1) hv) hd (by
        intro hu
        obtain he | ⟨j,hj,he⟩ := (oldOdd h0 ev ho).mp hu
        · omega
        by_cases hj5 : T5 j
        · rw [(ih j hj).2.2.2.1 hj5] at he
          have := mono5 hj5 h5 hj
          omega
        · exact hn3 (he ▸ (ih j hj).2.2.2.2 hj5 (he ▸ hd)))
      have eq : a (3*k+3)=v5 k := by
        by_contra hne
        have hb' : a (3*k+3) < v5 k := by omega
        have hd' : 5 ∣ a (3*k+3) := hm.1.2.1
        apply bestFresh hm
        by_cases he : 2 ∣ a (3*k+3)
        · exact coverEven hm.1.1 he (hb _ he hd' le)
        by_cases h3' : 3 ∣ a (3*k+3)
        · exact cover3 he h3' (fun j hj hEq => cross35 hj h5 (hEq ▸ hd') (by omega))
        · refine cover5 he h3' hd' (fun j hj hEq => ?_)
          by_contra! hn
          rcases eq_or_lt_of_le hn with h | h
          · subst j; omega
          · have := mono5 h5 hj h; omega
      exact ⟨⟨e1,e2,eq ▸ ho⟩, fun h => (h3 h).elim, fun _ => eq ▸ hn3,
        fun _ => eq, fun h => (h h5).elim⟩
    have h5d : 5 ∣ 4*k+3 := by by_contra hn; exact h5 ⟨h3d,hn⟩
    have hp7 : 7 ≤ p := by
      have hnp3 : p≠3 := fun he => hp.1.2 (he ▸ dvd_mul_of_dvd_right h3d 2)
      have hnp5 : p≠5 := fun he => hp.1.2 (he ▸ dvd_mul_of_dvd_right h5d 2)
      have hnp4 : p≠4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp.1.1)
      have hnp6 : p≠6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp.1.1)
      omega
    obtain ⟨m,hm1,hmb,hmd,hmu⟩ := highFresh h0 hr ev hp hp7
    have hb := bestLe hm (show 0 < m by omega) hmd hmu
    have hn2 : ¬2 ∣ a (3*k+3) := fun hd => bestFresh hm (coverEven hm.1.1 hd (by omega))
    have hn3 : ¬3 ∣ a (3*k+3) := fun hd => bestFresh hm
      (cover3 hn2 hd (fun j hj he => high3 hj h3d (by omega)))
    have hn5 : ¬5 ∣ a (3*k+3) := fun hd => bestFresh hm
      (cover5 hn2 hn3 hd (fun j hj he => high5 hj h3d h5d (by omega)))
    exact ⟨⟨e1,e2,hn2⟩, fun h => (h3 h).elim, fun _ => hn3, fun h => (h5 h).elim,
      fun _ h => (hn5 h).elim⟩

theorem repeatPrime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (b : ℕ) :
    ∃ k, b ≤ k ∧ Pick (2*(4*k+3)) p := by
  let N := P p
  let t := p*(b+1)
  let C := 4*(t-1)+3
  let s := (N*N)*C
  have ht : b+1 ≤ t := by simpa [t] using Nat.mul_le_mul_right (b+1) hp.one_lt.le
  have hc1 : C+1=4*t := by dsimp [C]; omega
  have hd1 : p ∣ C+1 := by rw [hc1]; exact dvd_mul_of_dvd_right (dvd_mul_right p (b+1)) 4
  have hnC : ¬p ∣ C := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hd1 h)
  have hN : 0 < N := productPos p
  have hCs : C ≤ s := by
    change C ≤ (N*N)*C
    simpa using Nat.mul_le_mul_right C (Nat.mul_pos hN hN)
  have hodd : Odd N := Nat.coprime_two_right.mp (productOdd p)
  obtain ⟨v,hv⟩ := hodd
  have hmodN : N%4=1 ∨ N%4=3 := by omega
  have hmodC : C%4=3 := by dsimp [C]; omega
  have hmodS : s%4=3 := by
    change ((N*N)*C)%4=3
    rw [Nat.mul_mod (N*N) C 4, Nat.mul_mod N N 4, hmodC]
    rcases hmodN with h|h <;> rw [h]
  have eq : 4*(s/4)+3=s := by omega
  refine ⟨s/4, by omega, ?_⟩
  rw [eq]
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · apply hp.not_dvd_mul (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
    exact hp.not_dvd_mul (hp.not_dvd_mul (productNotDvd hp) (productNotDvd hp)) hnC
  · intro q hq
    change q.Prime ∧ ¬q ∣ 2*s at hq
    by_contra! h
    by_cases h2 : q=2
    · subst q; exact hq.2 (dvd_mul_right _ _)
    have hd : q ∣ N := Finset.dvd_prod_of_mem id (smallMem.mpr ⟨h, by have := hq.1.two_le; omega, hq.1⟩)
    exact hq.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd N) C) 2)

theorem surj {a : ℕ → ℕ} (h0 : a 0=1) (hr : Rule a) (parity : ∀ k, ParityBlock a k)
    (m : ℕ) (hm0 : 0 < m) : ∃ i, a i=m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m=1
    · exact ⟨0,h0.trans h.symm⟩
    by_cases he : 2 ∣ m
    · obtain ⟨t,ht⟩ := he
      have hu := (oldEven h0 (k := t) (fun j _ => parity j) t (by omega)).mpr (by omega)
      obtain ⟨i,_,hi⟩ := hu
      exact ⟨i,hi.trans ht.symm⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    have hp2 : 2 < p := by
      have := hp.two_le
      by_contra! hb
      have e : p=2 := by omega
      exact he (e ▸ hpd)
    have ex (t : ℕ) : ∃ i, 0 < t → t < m → a i=t := by
      by_cases ht : 0 < t ∧ t < m
      · obtain ⟨i,hi⟩ := ih t ht.2 ht.1
        exact ⟨i,fun _ _ => hi⟩
      · exact ⟨0, fun h1 h2 => (ht ⟨h1,h2⟩).elim⟩
    choose f hf using ex
    let B := (range m).sup f
    obtain ⟨k,hk,hpk⟩ := repeatPrime hp hp2 B
    obtain ⟨q,hq,hm⟩ := blockRule hr (parity k).1 (parity k).2.1
    have eq : q=p := le_antisymm (hq.2 hpk.1) (hpk.2 hq.1)
    subst q
    by_contra hmiss
    have hle := bestLe hm hm0 hpd (by rintro ⟨i,_,e⟩; exact hmiss ⟨i,e⟩)
    have hlt : a (3*k+3) < m := lt_of_le_of_ne hle (fun e => hmiss ⟨_,e⟩)
    let t := a (3*k+3)
    have hfB : f t ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr hlt)
    exact bestFresh hm ⟨f t,by omega,hf t hm.1.1 hlt⟩

end OMA.A361825

open OMA.A361825 OMA.S_oeis_a361825

theorem OMA.solution : type_of% @OMA.S_oeis_a361825.main := by
  obtain ⟨b,h0,h1,hr⟩ := construct
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rw [seqEq h0 h1 hr n hn]
    generalize n-1 = i
    rcases i with _ | _ | i
    · simp [h0]
    · simp [h1]
    · obtain ⟨p,hp,hm⟩ := hr i
      exact hm.1.1
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [seqEq h0 h1 hr i hi, seqEq h0 h1 hr j hj] at he
    have e := inj b h0 h1 hr he
    omega
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨i,hi⟩ := surj h0 hr (fun k => (blocks h0 h1 hr k).1) m hm
    have h : 1 ≤ i+1 := by omega
    exact ⟨i+1, h, (seqEq h0 h1 hr (i+1) h).trans hi⟩
