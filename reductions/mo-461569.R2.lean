import OMAStatements.S_mo_461569

/-!
MathOverflow 461569 via monotone squares. Setting n=3m converts digit sum nine
into a borrow-free subtraction after the units column of 10m²-m².
H1 is a restricted form of Chai Wah Wu's A028819 monotonic-root conjecture,
using its last pre-threshold root 125167. H2 is the classical classification
of strongly sorted integers above the sporadic cases (Knuth et al.,
STAN-CS-85-1055, Problem 1, and Mathematics Magazine, Problem 1234).
Nat.digits lists the units first, hence chains use the decreasing relation.
-/
namespace OMA.R_mo_461569_R2

lemma weight_digit (a t : ℕ) (ht : t < 10) :
    (Nat.digits 10 (t + 10*a)).sum = t + (Nat.digits 10 a).sum := by
  by_cases h : t ≠ 0 ∨ a ≠ 0
  · rw [Nat.digits_add 10 (by decide) t a ht h, List.sum_cons]
  · push Not at h
    simp [h.1, h.2]

-- No borrow in 10a-a+t precisely when its digit list is ordered below t.
lemma borrow_free (a : ℕ) : ∀ t : ℕ, t < 10 →
    t ≤ (Nat.digits 10 (9*a+t)).sum ∧
    ((Nat.digits 10 (9*a+t)).sum = t ↔
      List.IsChain (· ≥ ·) (t :: Nat.digits 10 a)) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro t ht
    by_cases ha : a = 0
    · subst a
      have w := weight_digit 0 t ht
      have z : (Nat.digits 10 t).sum = t := by simpa using w
      simp [z]
    let d := a % 10
    let u := a / 10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have hau : d + 10*u = a := Nat.mod_add_div a 10
    have hu : u < a := Nat.div_lt_self (by omega) (by decide)
    have ds : Nat.digits 10 a = d :: Nat.digits 10 u :=
      Nat.digits_eq_cons_digits_div (by decide) ha
    rw [ds,List.isChain_cons_cons]
    by_cases hdle : d ≤ t
    · have decomp : 9*a+t = t-d+10*(9*u+d) := by omega
      rw [decomp,weight_digit _ _ (by omega)]
      obtain ⟨hl,he⟩ := ih u hu d hd
      constructor
      · omega
      · constructor
        · intro h
          exact ⟨hdle, he.mp (by omega)⟩
        · rintro ⟨_,hc⟩
          have := he.mpr hc
          omega
    · have decomp : 9*a+t = (10+t-d)+10*(9*u+(d-1)) := by omega
      rw [decomp,weight_digit _ _ (by omega)]
      have hl := (ih u hu (d-1) (by omega)).1
      constructor
      · omega
      · constructor
        · intro h
          omega
        · rintro ⟨bad,_⟩
          omega

theorem nine_weight_iff (m : ℕ) (h : m % 10 ≠ 0) :
    (Nat.digits 10 (9*m)).sum = 9 ↔
      List.IsChain (· ≥ ·) ((m%10-1) :: Nat.digits 10 (m/10)) := by
  let d := m % 10
  let u := m / 10
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  have hpos : d ≠ 0 := h
  have hu : d+10*u=m := Nat.mod_add_div m 10
  have decomp : 9*m = (10-d)+10*(9*u+(d-1)) := by omega
  rw [decomp,weight_digit _ _ (by omega)]
  have he := (borrow_free u (d-1) (by omega)).2
  change 10-d+(Nat.digits 10 (9*u+(d-1))).sum=9 ↔
    List.IsChain (· ≥ ·) ((d-1) :: Nat.digits 10 u)
  rw [← he]
  omega

/-- The remaining monotonic-root conjecture, restricted to a strict last
digit increase in the square. The cap m²%10-1 enforces that strict step. -/
def H1 : Prop := ∀ m : ℕ, 125167 < m → m % 10 ≠ 0 →
    List.IsChain (· ≥ ·) ((m^2 % 10 - 1) :: Nat.digits 10 (m^2 / 10)) →
    List.IsChain (· ≥ ·) (Nat.digits 10 m)

/-- Known strongly sorted classification above the finite sporadic list.
Each repeated digit denotes an arbitrary run, possibly empty. -/
def H2 : Prop := ∀ m : ℕ, 125167 < m →
    List.IsChain (· ≥ ·) (Nat.digits 10 m) →
    List.IsChain (· ≥ ·) (Nat.digits 10 (m^2)) →
    (∃ a, Nat.digits 10 m = 4 :: List.replicate a 3) ∨
    (∃ a, Nat.digits 10 m = 5 :: List.replicate a 3) ∨
    (∃ a, Nat.digits 10 m = 7 :: (List.replicate a 6 ++ [1])) ∨
    (∃ a b, Nat.digits 10 m = 7 :: (List.replicate b 6 ++ List.replicate a 3))

lemma rep_three (k : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate k 3) + 1 = (10 : ℕ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma rep_six (k : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate k 6) + 2 = 2 * (10 : ℕ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_461569.main := by
  intro h1 h2 n hn hw
  by_cases hten : 10 ∣ n
  · obtain ⟨k,rfl⟩ := hten
    exact Or.inl ⟨k, by omega, rfl⟩
  have hthree : 3 ∣ n^2 := (Nat.three_dvd_iff _).2 (by rw [hw]; decide)
  obtain ⟨m,rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hthree
  have hm : 125167 < m := by omega
  have last : m % 10 ≠ 0 := by omega
  have last_sq : m^2 % 10 ≠ 0 := by
    rw [Nat.pow_mod]
    generalize hh : m%10 = t at *
    have ht : t < 10 := hh ▸ Nat.mod_lt m (by decide)
    interval_cases t <;> first | contradiction | decide
  have weight : (Nat.digits 10 (9*m^2)).sum = 9 := by
    rwa [show (3*m)^2 = 9*m^2 by ring] at hw
  have rise := (nine_weight_iff (m^2) last_sq).1 weight
  have sorted := h1 m hm last rise
  have sorted_sq : List.IsChain (· ≥ ·) (Nat.digits 10 (m^2)) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by positivity)]
    cases eq : Nat.digits 10 (m^2/10) with
    | nil => exact .singleton _
    | cons x xs =>
      rw [eq, List.isChain_cons_cons] at rise
      exact List.isChain_cons_cons.2 ⟨by omega, rise.2⟩
  have value := Nat.ofDigits_digits 10 m
  rcases h2 m hm sorted sorted_sq with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,b,hab⟩
  · rw [ha,Nat.ofDigits_cons] at value
    exact Or.inr (Or.inl ⟨a+1,0, by omega, by
      have := rep_three a
      simp only [pow_zero,pow_succ]
      omega⟩)
  · rw [ha,Nat.ofDigits_cons] at value
    exact Or.inr (Or.inr (Or.inr ⟨a+1, by
      have := rep_three a
      rw [pow_succ]
      omega⟩))
  · rw [ha,Nat.ofDigits_cons,Nat.ofDigits_append] at value
    simp only [List.length_replicate,Nat.ofDigits_cons,Nat.ofDigits_nil] at value
    exact Or.inr (Or.inr (Or.inl ⟨a+1, by
      have := rep_six a
      rw [pow_succ]
      omega⟩))
  · rw [hab,Nat.ofDigits_cons,Nat.ofDigits_append,List.length_replicate] at value
    exact Or.inr (Or.inl ⟨b+a+1,b+1, by omega, by
      have ht := rep_three a
      have hs := rep_six b
      rw [pow_succ,pow_add,pow_succ]
      nlinarith only [value, hs, congrArg (fun t : ℕ => 10^b*t) ht]⟩)

end OMA.R_mo_461569_R2
