import OMAStatements.S_oeis_a300362
import Mathlib

/-!
# A300362 by descent along square divisors

All four coordinates may be multiplied by any positive square. This
injects the entire representation set, so a(n) ≤ a(d² n). For a minimal
failure of multiplicity two, every smaller index obtained by removing a
prime square must therefore be a listed exception. Removing 4 first
leaves only eight isolated cases to check at their first multiples by 4.
An odd prime square can then be removed only from an index free of 4,
so only sixteen possible quotients remain.

H1 is a finite witness problem. H2, the unbounded part, remains open.
The desk analysis by @wzwzwz9394 considered exact scaling by four.
Here only an injection is needed and it works for every square.
-/

namespace OMA.R_oeis_a300362_R1

open OMA.S_oeis_a300362

/-- Seed representations and two witnesses above each isolated exception. -/
def H1 : Prop :=
  (∀ n ∈ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ), 0 < a n) ∧
  (∀ n ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ), 0 < a n) ∧
  (∀ n ∈ ({7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ), 1 < a (4*n))

/-- Two representations at squarefree indices and sixteen prime-square
families, excluding the listed seeds. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ))) → 1 < a n

theorem finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ h
  have he : x^2 + y^2 + z^2 + w^2 = n^2 := h.1
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma scale (n d x y z w : ℕ) (h : P n x y z w) :
    P (d*d*n) (d*d*x) (d*d*y) (d*d*z) (d*d*w) := by
  obtain ⟨he, ⟨i,hi⟩, hd, ⟨j,hj⟩, hw⟩ := h
  rw [P, show d*d*z + 2*(d*d*w) = d*d*(z+2*w) by ring, Nat.mul_div_assoc _ hd]
  refine ⟨?_, ⟨d*i, ?_⟩, dvd_mul_of_dvd_right hd _, ⟨d*j, ?_⟩, hw.mul_left _⟩
  · linear_combination (d*d)^2 * he
  · rw [show d*d*x + 2*(d*d*y) = d*d*(x+2*y) by ring, hi]
    ring
  · rw [hj]
    ring

theorem square_mono (n d : ℕ) (hd : 0 < d) : a n ≤ a (d*d*n) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun t => (d*d*t.1,d*d*t.2.1,d*d*t.2.2.1,d*d*t.2.2.2))
    (fun t ht => scale n d _ _ _ _ ht) ?_ (finite_reps _)
  rintro ⟨x,y,z,w⟩ _ ⟨u,v,b,c⟩ _ he
  simpa only [Prod.mk.injEq, mul_right_inj' (Nat.mul_pos hd hd).ne'] using he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300362.main := by
  rintro ⟨single, base, lift⟩ rest n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ∈ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ)
    · exact ⟨single n hs, fun _ => .inl hs⟩
    by_cases hb : n ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)
    · exact ⟨base n hb, fun _ => .inr ⟨0,n,hb,by simp⟩⟩
    have hn : n ≠ 0 := by intro e; exact hs (by simp [e])
    by_cases sq : Squarefree n
    · have := rest n hs hb (.inl sq)
      exact ⟨by omega, fun h => by omega⟩
    obtain ⟨p,hp,hd,hfirst⟩ : ∃ p : ℕ, p.Prime ∧ p*p ∣ n ∧ (4 ∣ n → p = 2) := by
      by_cases h4 : 4 ∣ n
      · exact ⟨2,Nat.prime_two,h4,fun _ => rfl⟩
      rw [Nat.squarefree_iff_prime_squarefree] at sq
      push Not at sq
      obtain ⟨p,hp,hd⟩ := sq
      exact ⟨p,hp,hd,fun h => (h4 h).elim⟩
    obtain ⟨m,hm⟩ := hd
    have hm0 : m ≠ 0 := by intro e; apply hn; rw [hm,e,mul_zero]
    have hlt : m < n := by
      rw [hm]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
    obtain ⟨pos, classify⟩ := ih m hlt
    have mono : a m ≤ a n := hm ▸ square_mono m p hp.pos
    refine ⟨pos.trans_le mono, ?_⟩
    intro he
    have oddcase (h : p ≠ 2) (hmemb :
        m ∈ ({7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
        m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) : False := by
      have := rest n hs hb (.inr ⟨p,m,hp,lt_of_le_of_ne hp.two_le (Ne.symm h),hm,hmemb⟩)
      omega
    rcases classify (by omega) with h | ⟨k,b,hb',e⟩
    · have ht := (Finset.mem_insert.mp h).resolve_left hm0
      by_cases h2 : p = 2
      · subst p
        have := lift m ht
        rw [hm] at he
        change a (4*m) = 1 at he
        omega
      exact (oddcase h2 (.inl ht)).elim
    · have h2 : p = 2 := by
        cases k with
        | zero =>
          simp only [pow_zero, one_mul] at e
          exact by_contra fun h => oddcase h (.inr (e.symm ▸ hb'))
        | succ k =>
          apply hfirst
          exact ⟨p*p*4^k*b, by rw [hm,e,pow_succ]; ring⟩
      exact .inr ⟨k+1,b,hb',by rw [hm,h2,e,pow_succ]; ring⟩

end OMA.R_oeis_a300362_R1
