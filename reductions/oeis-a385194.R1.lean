import OMAStatements.S_oeis_a385194

namespace OMA.R_oeis_a385194_R1

open OMA.S_oeis_a385194 Relation

/-- Odd palindromes that survive all padded reversal and halving tests. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ 3 ∣ n → ¬ 11 ∣ n → reverse n = n →
  (∀ t j b : ℕ, reverse (5^t*n) = 2^j*b → n ≤ b) →
  ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n

/-- Asymmetric odd targets are tested only when the odd part of their reversal
and all the second predecessors obtained by padding it are at least the target. -/
def H2 : Prop := ∀ n i u : ℕ, 1 < n → Odd n → ¬ 3 ∣ n → ¬ 11 ∣ n →
  n < reverse n → reverse n = 2^i*u → Odd u → n ≤ u →
  (∀ t j b : ℕ, reverse (5^t*u) = 2^j*b → n ≤ b) →
  ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n

lemma double_walk (a k : ℕ) : ReflTransGen Step a (2^k*a) := by
  induction k with
  | zero => simpa using (ReflTransGen.refl : ReflTransGen Step a a)
  | succ k ih => exact ih.tail (Or.inl (by rw [pow_succ']; ring))

lemma expand {a b : ℕ} (h : ReflTransGen (fun u v : ℕ => ∃ k : ℕ, v = reverse (2^k*u)) a b) :
    ReflTransGen Step a b := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨k,rfl⟩ := edge
    exact ih.trans ((double_walk _ k).tail (Or.inr rfl))

lemma compress {a b : ℕ} (walk : ReflTransGen Step a b) :
    ∃ k u : ℕ, b=2^k*u ∧
      ReflTransGen (fun v w : ℕ => ∃ j : ℕ, w=reverse (2^j*v)) a u := by
  induction walk with
  | refl => exact ⟨0,a,by simp,.refl⟩
  | tail h edge ih =>
    obtain ⟨k,u,eq,path⟩ := ih
    rcases edge with dbl | rev
    · exact ⟨k+1,u,by rw [dbl,eq,pow_succ']; ring,path⟩
    · exact ⟨0,reverse (2^k*u),by simp [rev,eq],path.tail ⟨k,rfl⟩⟩

lemma exponent_zero {n k u : ℕ} (h : Odd n) (eq : n=2^k*u) : k=0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [pow_succ',mul_assoc] at eq
    rw [Nat.odd_iff,eq] at h
    omega

lemma reverse_twice {n : ℕ} (h : Odd n) : reverse (reverse n)=n := by
  have odd := Nat.odd_iff.mp h
  have ne : n ≠ 0 := by omega
  have valid : Nat.digits 10 (reverse n)=(Nat.digits 10 n).reverse := by
    apply Nat.digits_ofDigits
    · decide
    · intro a ha
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
    · rw [Nat.digits_eq_cons_digits_div (by decide) ne,List.reverse_cons]
      intro _
      rw [List.getLast_append_singleton]
      omega
  unfold reverse
  change Nat.ofDigits 10 (Nat.digits 10 (reverse n)).reverse = n
  rw [valid,List.reverse_reverse,Nat.ofDigits_digits]

lemma rev_positive {n : ℕ} (h : Odd n) : 0 < reverse n := by
  have odd := Nat.odd_iff.mp h
  have twice := reverse_twice h
  by_contra! zero
  rw [show reverse n=0 by omega] at twice
  change 0=n at twice
  omega

lemma rev_pad (a t : ℕ) (ha : 0 < a) : reverse (10^t*a) = reverse a := by
  simp [reverse,Nat.digits_base_pow_mul (by decide : 1<10) ha]

lemma padded_back {n u i : ℕ} (hn : Odd n) (eq : reverse n=2^i*u) (t : ℕ) :
    ReflTransGen Step (5^t*u) n := by
  apply (double_walk (5^t*u) (i+t)).tail
  apply Or.inr
  rw [show 2^(i+t)*(5^t*u) = 10^t*reverse n by
    rw [eq,pow_add,show (10:ℕ)=2*5 by decide,mul_pow]; ring,
    rev_pad _ _ (rev_positive hn), reverse_twice hn]

/-- Reversal evaluated at a base whose square is one. The formula works
even with leading or trailing zeros. -/
lemma reverse_residue (q : ℕ) (unit : (10 : ZMod q)^2=1) (L : List ℕ) :
    10*((Nat.ofDigits 10 L.reverse : ℕ) : ZMod q) =
      10^L.length*((Nat.ofDigits 10 L : ℕ) : ZMod q) := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_reverse_cons,Nat.ofDigits_cons,List.length_cons,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linear_combination ih - 10^ds.length * (Nat.ofDigits 10 ds : ℕ) * unit

lemma reverse_div {q n : ℕ} (unit : (10 : ZMod q)^2=1) (div : q ∣ n) : q ∣ reverse n := by
  have h := reverse_residue q unit (Nat.digits 10 n)
  rw [Nat.ofDigits_digits,(ZMod.natCast_eq_zero_iff _ _).mpr div,mul_zero] at h
  change 10*(reverse n : ZMod q)=0 at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  linear_combination 10*h - (reverse n : ZMod q)*unit

lemma divides_along {q a b : ℕ} (unit : (10 : ZMod q)^2=1)
    (path : ReflTransGen Step a b) (div : q ∣ a) : q ∣ b := by
  induction path with
  | refl => exact div
  | tail _ edge ih =>
    rcases edge with rfl | rfl
    · exact dvd_mul_of_dvd_right ih 2
    · exact reverse_div unit ih

lemma necessary (sol : type_of% @OMA.S_oeis_a385194.main) : H1 ∧ H2 := by
  have prev {n : ℕ} (hn : 1<n) (odd : Odd n) (h3 : ¬ 3 ∣ n) (h11 : ¬ 11 ∣ n) :
      ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b=reverse (2^k*a)) m n := by
    obtain ⟨k,u,eq,h⟩ := compress (sol n (by omega) h3 h11)
    rw [exponent_zero odd eq,pow_zero,one_mul] at eq
    exact ⟨1,hn,eq ▸ h⟩
  exact ⟨fun _ hn odd a b _ _ => prev hn odd a b,
    fun _ _ _ hn odd a b _ _ _ _ _ => prev hn odd a b⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385194.main := by
  intro pal asym n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h3 h11
    by_cases one : n=1
    · subst n; exact .refl
    have smaller {m : ℕ} (lt : m<n) (path : ReflTransGen Step m n) : ReflTransGen Step 1 n := by
      have a := mt (divides_along (q:=3) (by decide) path) h3
      have b := mt (divides_along (q:=11) (by decide) path) h11
      have nz : m ≠ 0 := by intro eq; simp [eq] at a
      exact (ih m lt (by omega) a b).trans path
    by_cases odd : Odd n
    · obtain ⟨i,u,ou,eq⟩ := Nat.exists_eq_two_pow_mul_odd (rev_positive odd).ne'
      by_cases first : n ≤ u
      · by_cases localmin : ∀ t j b : ℕ, reverse (5^t*u)=2^j*b → n≤b
        · by_cases symm : reverse n=n
          · rw [symm] at eq
            rw [exponent_zero odd eq,pow_zero,one_mul] at eq
            subst u
            obtain ⟨m,lt,path⟩ := pal n (by omega) odd h3 h11 symm localmin
            exact smaller lt (expand path)
          · have le : u ≤ reverse n := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
            obtain ⟨m,lt,path⟩ := asym n i u (by omega) odd h3 h11 (by omega) eq ou first localmin
            exact smaller lt (expand path)
        · push Not at localmin
          obtain ⟨t,j,b,eqb,lt⟩ := localmin
          have odd_mid : Odd (5^t*u) := ((by decide : Odd (5:ℕ)).pow).mul ou
          have edge : ReflTransGen Step b (5^t*u) := by simpa using padded_back odd_mid eqb 0
          exact smaller lt (edge.trans (padded_back odd eq t))
      · apply smaller (m:=u) (by omega)
        simpa using padded_back odd eq 0
    · have ev := Nat.not_odd_iff.mp odd
      exact smaller (m:=n/2) (by omega) (.single (Or.inl (by omega)))

end OMA.R_oeis_a385194_R1
