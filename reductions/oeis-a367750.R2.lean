import OMAStatements.S_oeis_a367750

/-!
OEIS A367750 asks whether a prime-driven greedy sequence is a permutation
with the primes in increasing order. The proof below shows that increasing
prime occurrences already imply injectivity. This removes the independent
injectivity requirement of the componentwise reduction R1.
-/
namespace OMA.R_oeis_a367750_R2
open OMA.S_oeis_a367750

lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hle := ih h; simp only [List.sum_cons]; omega

lemma least_novel_spec (l : List ℕ) {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l := by
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
  refine ⟨p * (l.sum + 1), by positivity, dvd_mul_right _ _, ?_⟩
  intro h
  have hm := member_le_sum l h
  have hlt := Nat.mul_le_mul_right (l.sum + 1) hp
  omega

lemma least_novel_prior (l : List ℕ) {p m : ℕ}
    (hm : 0 < m) (hd : p ∣ m) (hlt : m < lnm l p) : m ∈ l := by
  by_contra habs
  have hmin : lnm l p ≤ m := Nat.sInf_le (show m ∈ {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l} from ⟨hm, hd, habs⟩)
  omega

lemma fresh_prime_spec {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let q := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}
    q.Prime ∧ ¬ q ∣ i*j := by
  apply Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ i*j})
  obtain ⟨p, hbig, hprime⟩ := Nat.exists_infinite_primes (i*j+1)
  refine ⟨p,hprime,?_⟩
  intro hd
  have := Nat.le_of_dvd (Nat.mul_pos hi hj) hd
  omega

lemma length_terms (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

lemma a_one : a 1 = 1 := by rfl

lemma next_eq_a (k : ℕ) : a (k+3) = next (terms k) := by
  unfold a
  rw [show k+3-1=k+2 by omega, terms, terms, List.reverse_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [length_terms])]
  rw [List.getElem?_append_right (by simp [length_terms])]
  simp [length_terms]

lemma head_eq_a (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (next_eq_a k).symm

lemma tail_head_eq_a (k : ℕ) : (terms k).tail.headD 0 = a (k+1) := by
  cases k with
  | zero => rfl
  | succ k => exact head_eq_a k

lemma mem_terms_iff {k x : ℕ} : x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+2 ∧ a j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hh : x=2 ∨ x=1 := by simpa [terms] using h
      rcases hh with rfl | rfl
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨j,hj,hj',h⟩
      interval_cases j <;> subst x <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← next_eq_a]
    constructor
    · rintro (rfl | ⟨j,hj,hk,h⟩)
      · exact ⟨k+3,by omega,by omega,rfl⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hk,h⟩
      by_cases he : j = k+3
      · subst j; exact Or.inl h.symm
      · exact Or.inr ⟨j,hj,by omega,h⟩

lemma lnm_composite {l : List ℕ} {p : ℕ} (hp : p.Prime) (hm : p ∈ l) : ¬ (lnm l p).Prime := by
  intro h
  have hx := least_novel_spec l hp.pos
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hx.2.1
  exact hx.2.2 (he ▸ hm)

lemma forced_composite {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) : ¬ (p*m).Prime := by
  have hl := (hp.two_le).trans (Nat.le_of_dvd hm hd)
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right _ _)
  nlinarith [Nat.mul_le_mul_left p hl, hp.two_le]

lemma local_transition {l : List ℕ} {i j : ℕ}
    (hi' : l.tail.headD 0 = i) (hj' : l.headD 0 = j) (hi : 0 < i) (hj : 0 < j)
    (hmi : i ∈ l) (hmj : j ∈ l) (hadj : ¬(i.Prime ∧ j.Prime)) :
    0 < next l ∧ ((next l).Prime → ¬ j.Prime ∧ ¬ (next l) ∣ j) := by
  simp only [next,hi',hj']
  by_cases hpi : i.Prime
  · have hpj : ¬j.Prime := fun h => hadj ⟨hpi,h⟩
    simp only [hpi,hpj,not_false_eq_true,and_self,if_true]
    by_cases hd : i ∣ j
    · simp [hd,Nat.mul_pos hi hj,forced_composite hpi hj hd]
    · simp [hd,(least_novel_spec l hpi.pos).1,lnm_composite hpi hmi]
  · by_cases hpj : j.Prime
    · simp only [hpi,hpj,false_and,if_false,not_false_eq_true,and_self,if_true]
      by_cases hd : j ∣ i
      · have hc : ¬ (i*j).Prime := by simpa only [Nat.mul_comm] using (forced_composite hpj hi hd)
        simp [hd,hc,hi,hj]
      · simp [hd,(least_novel_spec l hpj.pos).1,lnm_composite hpj hmj]
    · simp only [hpi,hpj,false_and,if_false]
      let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ i*j}
      change 0 < lnm l q ∧ ((lnm l q).Prime → ¬False ∧ ¬lnm l q ∣ j)
      have hq := fresh_prime_spec hi hj
      have hf := least_novel_spec l hq.1.pos
      refine ⟨hf.1,fun _ => ⟨by simp,?_⟩⟩
      intro hd
      exact hq.2 (dvd_mul_of_dvd_right (hf.2.1.trans hd) i)

lemma list_state (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧
    (((terms k).headD 0).Prime → ¬((terms k).tail.headD 0).Prime ∧ ¬((terms k).headD 0) ∣ ((terms k).tail.headD 0)) := by
  induction k with
  | zero =>
    constructor
    · simp [terms]
    · decide
  | succ k ih =>
    have hmj : (terms k).headD 0 ∈ terms k := by rw [head_eq_a]; exact mem_terms_iff.mpr ⟨k+2,by omega,by omega,rfl⟩
    have hmi : (terms k).tail.headD 0 ∈ terms k := by rw [tail_head_eq_a]; exact mem_terms_iff.mpr ⟨k+1,by omega,by omega,rfl⟩
    have hnew := local_transition (l := terms k) rfl rfl (ih.1 _ hmi) (ih.1 _ hmj) hmi hmj (fun h => (ih.2 h.2).1 h.1)
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnew.1
      · exact ih.1 _ hx
    · exact hnew.2

lemma a_pos {j : ℕ} (hj : 1 ≤ j) : 0 < a j :=
  (list_state j).1 _ (mem_terms_iff.mpr ⟨j,hj,by omega,rfl⟩)

lemma prime_guard (k : ℕ) (h : (a (k+2)).Prime) :
    ¬ (a (k+1)).Prime ∧ ¬ a (k+2) ∣ a (k+1) := by
  simpa only [head_eq_a,tail_head_eq_a] using (list_state k).2 (by simpa only [head_eq_a] using h)

lemma recurrence (k : ℕ) : a (k+3) =
    let i := a (k+1)
    let j := a (k+2)
    if i.Prime ∧ ¬j.Prime then (if i ∣ j then i*j else lnm (terms k) i)
    else if j.Prime ∧ ¬i.Prime then (if j ∣ i then i*j else lnm (terms k) j)
    else lnm (terms k) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}) := by
  rw [next_eq_a]
  simp only [next,head_eq_a,tail_head_eq_a]

lemma after_prime (k : ℕ) (h : (a (k+2)).Prime) :
    a (k+3) = lnm (terms k) (a (k+2)) := by
  have hg := prime_guard k h
  rw [recurrence]
  simp [hg.1,hg.2,h]

/-- Every term beyond the initial pair either enters as a least novel multiple
or is the forced product of a prime and its own preceding least novel multiple. -/
lemma classify (k : ℕ) :
    (∃ q : ℕ, q.Prime ∧ a (k+3) = lnm (terms k) q) ∨
    (1 ≤ k ∧ (a (k+1)).Prime ∧ a (k+1) ∣ a (k+2) ∧
      a (k+2) = lnm (terms (k-1)) (a (k+1)) ∧ a (k+3) = a (k+1) * a (k+2)) := by
  by_cases hj : (a (k+2)).Prime
  · exact Or.inl ⟨_,hj,after_prime k hj⟩
  by_cases hi : (a (k+1)).Prime
  · by_cases hd : a (k+1) ∣ a (k+2)
    · have hpos : 0 < k := by
        by_contra! h
        have hk : k=0 := by omega
        simp [hk,a_one] at hi
        exact Nat.not_prime_one hi
      refine Or.inr ⟨hpos,hi,hd,?_,?_⟩
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simpa using after_prime t hi
      · rw [recurrence]; simp [hi,hj,hd]
    · refine Or.inl ⟨_,hi,?_⟩
      rw [recurrence];simp [hi,hj,hd]
  · let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (k+1)*a (k+2)}
    have hf := fresh_prime_spec (a_pos (j:=k+1) (by omega)) (a_pos (j:=k+2) (by omega))
    refine Or.inl ⟨q,hf.1,?_⟩
    rw [recurrence];simp [q,hi,hj]

/-- Every positive integer occurs. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → ∃ n : ℕ, 1 ≤ n ∧ a n = x

/-- The primes which occur are strictly increasing in order of occurrence. -/
def H2 : Prop := ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m

lemma mem_prior_terms {u v x : ℕ} (huv : u ≤ v) (h : x ∈ terms u) : x ∈ terms v := by
  obtain ⟨j,hj,hju,he⟩ := mem_terms_iff.mp h
  exact mem_terms_iff.mpr ⟨j,hj,by omega,he⟩

/-- At a first putative collision with a forced product p*x, x is still absent
from the prefix preceding its selection. For an earlier ordinary choice q,
q divides x, so x would have blocked that choice. For an earlier forced
product q*y, prime order gives q < p and hence x < y, so x would have blocked
the choice of y as the least novel multiple of q. -/
lemma unequal_in_order (horder : H2) (n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) : a n ≠ a m := by
  intro he
  by_cases hm : m < 3
  · have hn' : n=1 := by omega
    have hm' : m=2 := by omega
    subst n; subst m; exact (by decide : a 1 ≠ a 2) he
  let k := m-3
  have hmk : m=k+3 := by dsimp [k]; omega
  have hpre : a n ∈ terms k := mem_terms_iff.mpr ⟨n,hn,by omega,rfl⟩
  rcases classify k with ⟨q,hq,hval⟩ | ⟨hk,hp,hdiv,hnovel,hforced⟩
  · have hx : a n = lnm (terms k) q := he.trans (hmk ▸ hval)
    exact (least_novel_spec _ hq.pos).2.2 (hx ▸ hpre)
  · let p := a (k+1)
    let x := a (k+2)
    have hpx : p ∣ x := hdiv
    have hxpos : 0 < x := a_pos (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    have hx2 : 2 ≤ x := hp2.trans (Nat.le_of_dvd hxpos hpx)
    have hvalue : a n = p*x := he.trans (hmk ▸ hforced)
    have hmiss : x ∉ terms (k-1) := by
      change a (k+2) ∉ terms (k-1)
      rw [hnovel]; exact (least_novel_spec _ hp.pos).2.2
    have hbig : 2 < p*x := by nlinarith [Nat.mul_le_mul hp2 hx2]
    have hn3 : 3 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num [a,terms] at hvalue <;> omega
    let j := n-3
    have hnj : n=j+3 := by dsimp [j];omega
    have hjk : j < k := by omega
    rcases classify j with ⟨q,hq,hordinary⟩ | ⟨hj,hq,hqdiv,hqnov,hqforced⟩
    · have hqM : q ∣ p*x := by
        rw [←hvalue,hnj,hordinary]
        exact (least_novel_spec _ hq.pos).2.1
      have hqx : q ∣ x := by
        rcases hq.dvd_mul.mp hqM with hd | hd
        · exact hd.trans hpx
        · exact hd
      have hless : x < lnm (terms j) q := by
        rw [←hordinary,←hnj,hvalue]
        nlinarith [Nat.mul_le_mul_right x hp2]
      exact hmiss (mem_prior_terms (by omega : j ≤ k-1) (least_novel_prior _ hxpos hqx hless))
    · let q := a (j+1)
      let y := a (j+2)
      have hqp : q < p := horder (j+1) (k+1) (by omega) (by omega) hq hp
      have heq : q*y=p*x := by rw [←hqforced,←hnj];exact hvalue
      have hqx : q ∣ x := by
        have hd : q ∣ p*x := heq ▸ dvd_mul_right q y
        rcases hq.dvd_mul.mp hd with h | h
        · exact h.trans hpx
        · exact h
      have hless : x < y := by
        by_contra! h
        have h1 := Nat.mul_le_mul_left q h
        have h2 := Nat.mul_lt_mul_of_pos_right hqp hxpos
        omega
      have hxold : x ∈ terms (j-1) := least_novel_prior _ hxpos hqx (by rw [← hqnov];exact hless)
      exact hmiss (mem_prior_terms (by omega : j-1 ≤ k-1) hxold)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367750.main := by
  intro hsurj horder
  refine ⟨?_,hsurj,horder⟩
  intro n m hn hm he
  rcases lt_trichotomy n m with h | h | h
  · exact (unequal_in_order horder n m hn h he).elim
  · exact h
  · exact (unequal_in_order horder m n hm h he.symm).elim

end OMA.R_oeis_a367750_R2
