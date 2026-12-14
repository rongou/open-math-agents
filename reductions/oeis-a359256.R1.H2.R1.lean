import OMAReductions.R_oeis_a359256_R1

-- Credit: @Deldor14
namespace OMA.R_oeis_a359256_R1_H2_R1
open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)

private def Seen (m : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ a n=m
private def Allowed (x m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x+m → p ∣ m

private theorem from_mem {k v : ℕ} (h : v ∈ terms k) : Seen v := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have b : i < k+2 := by simpa only [length_terms] using hi
  refine ⟨i+1,by omega,?_⟩
  rw [a_eq k (i+1) (by omega) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

private theorem persist {u v x : ℕ} (hu : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  induction v,hu using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact List.mem_append_left _ ih

private theorem stable_prefix (m : ℕ) : ∃ K : ℕ, ∀ v ≤ m, Seen v → v ∈ terms K := by
  induction m with
  | zero =>
    by_cases h : Seen 0
    · obtain ⟨n,hn,he⟩ := h
      exact ⟨n,fun v hv _ => by
        obtain rfl : v=0 := by omega
        exact he ▸ mem_terms n n hn (by omega)⟩
    · refine ⟨0,fun v hv hs => ?_⟩
      obtain rfl : v=0 := by omega
      exact (h hs).elim
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : Seen (m+1)
    · obtain ⟨n,hn,he⟩ := h
      refine ⟨max K n,fun v hv hs => ?_⟩
      rcases eq_or_lt_of_le hv with eq|lt
      · subst v
        exact he ▸ mem_terms (max K n) n hn (by omega)
      · exact persist (le_max_left _ _) (hK v (by omega) hs)
    · refine ⟨K,fun v hv hs => hK v ?_ hs⟩
      by_contra! hh
      obtain rfl : v=m+1 := by omega
      exact h hs

private theorem last_eq (k : ℕ) : (terms k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => rw [show k+1+2=k+3 by omega, a_add_three, terms_succ]; simp

/-- An omitted positive value has only bounded admissible predecessors among all values ever seen. -/
theorem forcing {m : ℕ} (hm : 0 < m) (visits : ∀ B : ℕ, ∃ x : ℕ, B < x ∧ Seen x ∧ Allowed x m) :
    Seen m := by
  by_contra missing
  obtain ⟨K,hK⟩ := stable_prefix m
  obtain ⟨x,hx,⟨n,hn,he⟩,ok⟩ := visits ((terms K).toFinset.sup id)
  have late : K+2 < n := by
    by_contra! small
    have mem : x ∈ (terms K).toFinset := List.mem_toFinset.mpr (he ▸ mem_terms K n hn small)
    have le := Finset.le_sup (f:=id) mem
    change x ≤ _ at le
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have admissible : m ∈ {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Allowed ((terms k).getLastD 0) v} := by
    exact ⟨hm,fun h => missing (from_mem h), by rwa [last_eq,he]⟩
  have bound : next (terms k) ≤ m := Nat.sInf_le admissible
  have fresh : next (terms k) ∉ terms k :=
    (Nat.sInf_mem (Set.nonempty_of_mem admissible)).2.1
  have occurs : Seen (next (terms k)) := ⟨k+3,by omega,a_add_three k⟩
  exact fresh (persist (by omega : K ≤ k) (hK _ bound occurs))

/-- Multiplying m by q^e-1 gives an admissible predecessor whenever q divides m. -/
theorem powers_allowed {m q e : ℕ} (hq : 0 < q) (div : q ∣ m) :
    Allowed (m*(q^e-1)) m := by
  have pos : 1 ≤ q^e := Nat.pow_pos hq
  have sum : m*(q^e-1)+m=m*q^e := by
    conv_rhs => rw [← Nat.sub_add_cancel pos]
    rw [Nat.mul_add,Nat.mul_one]
  intro p hp h
  rw [sum] at h
  exact (hp.dvd_mul.mp h).elim id (fun d => dvd_trans (hp.dvd_of_dvd_pow d) div)

/-- Coverage of large multiples of d forces the appearance of every target m
having a divisor q > 1 coprime to d. -/
theorem lift_multiple {d T m q : ℕ} (hd : 0 < d) (hm : 0 < m) (hq : 1 < q)
    (div : q ∣ m) (cop : q.Coprime d)
    (cover : ∀ x : ℕ, T < x → d ∣ x → Seen x) : Seen m := by
  apply forcing hm
  intro B
  let k := T+B+2
  let e := d.totient*k
  have hp : 1 ≤ d.totient := Nat.totient_pos.mpr hd
  have high : k ≤ e := Nat.le_mul_of_pos_left k hp
  have bigger : e < q^e := Nat.lt_pow_self hq
  have hm1 : q^e-1 ≤ m*(q^e-1) := Nat.le_mul_of_pos_left _ hm
  have expmod : q^e ≡ 1 [MOD d] := by
    simpa only [e,pow_mul,one_pow] using (Nat.ModEq.pow_totient cop).pow k
  have dvd : d ∣ q^e-1 := expmod.symm.dvd'
  refine ⟨m*(q^e-1),?_,cover _ ?_ (dvd_mul_of_dvd_right dvd m),powers_allowed (by omega) div⟩ <;>
    dsimp [k] at high <;> omega

/-- It suffices to visit the tail of the multiples of any single positive d.
The auxiliary modulus d*m+1 allows every target m to be reached in two applications. -/
theorem cover_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_oeis_a359256_R1.H2 ↔ ∃ T : ℕ, ∀ x : ℕ, T < x → d ∣ x → Seen x := by
  constructor
  · intro all
    exact ⟨0,fun x hx _ => all x hx⟩
  rintro ⟨T,cover⟩ m hm
  rcases eq_or_lt_of_le hm with eq | big
  · subst m
    exact ⟨1,by omega,a_one⟩
  let r := d*m+1
  have hr : 1 < r := by dsimp [r]; nlinarith
  have rcop : r.Coprime d := (Nat.coprime_mul_left_add_left 1 d m).2 (Nat.coprime_one_left _)
  have mcop : m.Coprime r := (Nat.coprime_mul_right_add_right m 1 d).2 (Nat.coprime_one_right _)
  have second : ∀ y : ℕ, 0 < y → r ∣ y → Seen y :=
    fun y hy hdiv => lift_multiple hd hy hr hdiv rcop cover
  exact lift_multiple (by omega : 0 < r) hm big (dvd_refl m) mcop second

/-- For fixed m, these predecessors are admissible since adding m gives a power of m. -/
private def witness (m e : ℕ) := m*(m^e-1)

/-- The sequence hits the initial predecessor m*(m^m-1) for every positive multiple of 30. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 30 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ a n=m*(m^m-1)

/-- Once a member of the exponential family has appeared, another with a larger
exponent eventually appears in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 30 ∣ m → ∀ e : ℕ, m ≤ e →
    (∃ n : ℕ, 1 ≤ n ∧ a n=m*(m^e-1)) →
    ∃ j : ℕ, e < j ∧ ∃ n : ℕ, 1 ≤ n ∧ a n=m*(m^j-1)

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1.H2 := by
  intro initial advance
  apply (cover_iff 30 (by decide)).mpr
  refine ⟨0,fun m hm div => ?_⟩
  have two : 1 < m := lt_of_lt_of_le (by decide : 1 < 30) (Nat.le_of_dvd hm div)
  have hits (b : ℕ) : ∃ e : ℕ, b ≤ e ∧ m ≤ e ∧ Seen (witness m e) := by
    induction b with
    | zero => exact ⟨m,by omega,le_rfl,initial m hm div⟩
    | succ b ih =>
      obtain ⟨e,eb,em,seen⟩ := ih
      obtain ⟨j,ej,hj⟩ := advance m hm div e em seen
      exact ⟨j,by omega,by omega,hj⟩
  apply forcing hm
  intro B
  obtain ⟨e,high,_,seen⟩ := hits (B+2)
  have large : e < m^e := Nat.lt_pow_self two
  have bound := Nat.le_mul_of_pos_left (m^e-1) hm
  exact ⟨witness m e,by unfold witness; omega,seen,powers_allowed hm (dvd_refl m)⟩

/-- Each of the two new conditions is also necessary for the permutation conjecture. -/
theorem converse (full : OMA.R_oeis_a359256_R1.H2) : H1 ∧ H2 := by
  have pos (m e : ℕ) (hm : 0 < m) (div : 30 ∣ m) (he : m ≤ e) : 0 < witness m e := by
    have two : 1 < m := lt_of_lt_of_le (by decide : 1 < 30) (Nat.le_of_dvd hm div)
    have big : e < m^e := Nat.lt_pow_self two
    exact Nat.mul_pos hm (by omega)
  exact ⟨fun m hm div => full _ (pos m m hm div le_rfl),
    fun m hm div e he _ => ⟨e+1,by omega,full _ (pos m (e+1) hm div (by omega))⟩⟩

end OMA.R_oeis_a359256_R1_H2_R1
