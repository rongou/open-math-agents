import OMAStatements.S_oeis_a244266

/-!
Credit: @vick33, Codex. Source: https://oeis.org/A244266.
Squarefree sums in arbitrarily long runs of consecutive primes.
The finite pattern uses scaled powers of two as prime targets. Off-diagonal
midpoints form disjoint squarefree targets. Each unwanted prime position u is
excluded by choosing n+u congruent to a large q modulo q².

H1 is a fixed-local-data extension of estimates (2.19)–(2.23) in Baker and
Pollack, https://doi.org/10.4171/rmi/956. H2 is finite pattern construction.
A pinned companion proves the target using H1 alone, including all of H2's
arithmetic. The prime-index extraction below is by a parallel Codex GPT-6.2
Sol worker. The desk notes of @perturbedmuffin proposed the sieve approach.
-/

namespace OMA.R_oeis_a244266_R1

open Finset

/-- Prime and squarefree linear shifts with finitely prescribed local residues. -/
def H1 : Prop :=
  ∀ t : ℕ, 1 < t → ∃ k : ℕ, 0 < k ∧ ∀ H T : Finset ℕ, k ≤ H.card →
    Disjoint H T → ∀ v : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) →
    ∀ F X : ℕ, ∃ n : ℕ, X < n ∧ (∀ p : ℕ, p.Prime → p ≤ F → n ≡ v p [MOD p^2]) ∧
      t ≤ (H.filter (fun h => (n+h).Prime)).card ∧ ∀ z ∈ T, Squarefree (n+z)

/-- A finite family of prime offsets, test offsets, and intended local residues.
Away from the prime offsets the residue choice marks a proper divisor.
Every distinct pair of prime offsets has an even midpoint in T. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (H T : Finset ℕ) (D F : ℕ) (v : ℕ → ℕ),
    k ≤ H.card ∧ Disjoint H T ∧
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) ∧
    (∀ h ∈ H, h ≤ D ∧ 4 ∣ h) ∧
    (∀ u ≤ D, u ∉ H → ∃ q : ℕ, q.Prime ∧ q ≤ F ∧ q ∣ v q+u) ∧
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∃ z ∈ T, a+b=2*z ∧ 2 ∣ z)

private theorem count_window {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime (b+1) =
      Nat.count Nat.Prime a + ((Finset.Icc a b).filter Nat.Prime).card := by
  let L := (Finset.range a).filter Nat.Prime
  let R := (Finset.Icc a b).filter Nat.Prime
  have split : (Finset.range (b+1)).filter Nat.Prime = L ∪ R := by
    ext x
    simp only [L,R,Finset.mem_filter,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hp⟩
      rcases lt_or_ge x a with h|h
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨⟨h,by omega⟩,hp⟩
    · rintro (⟨hx,hp⟩|⟨⟨_,hx⟩,hp⟩) <;> exact ⟨by omega,hp⟩
  have disjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hL hR
    simp only [L,R,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hL hR
    omega
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,split,
    Finset.card_union_of_disjoint disjoint]

/-- At least `m+1` primes in the closed interval produce a consecutive block
of that many ranked primes, starting at rank `count Prime a + 1`. -/
theorem consecutive_primes_of_card {a b m : ℕ}
    (h : m+1 ≤ ((Finset.Icc a b).filter Nat.Prime).card) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ≤ m, a ≤ Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1) ≤ b) ∧
      ∀ L, Nat.nth Nat.Prime L < a → L < n := by
  have hab : a ≤ b := by
    by_contra! hbad
    have empty : Finset.Icc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := Finset.mem_Icc.mp hx
      omega
    simp [empty] at h
  have counted := count_window hab
  refine ⟨Nat.count Nat.Prime a+1,by omega,?_,?_⟩
  · intro i hi
    have leIndex : Nat.count Nat.Prime a ≤ (Nat.count Nat.Prime a+1)+i-1 := by omega
    have ltIndex : (Nat.count Nat.Prime a+1)+i-1 < Nat.count Nat.Prime (b+1) := by omega
    exact ⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp leIndex,
      Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count ltIndex)⟩
  · intro L hL
    have : L < Nat.count Nat.Prime a := by
      by_contra! hge
      exact (not_le_of_gt hL) ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hge)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244266.main := by
  intro sieve shape m hm
  obtain ⟨k,hk,hit⟩ := sieve (m+1) (by omega)
  obtain ⟨H,T,D,F,v,hkH,hdis,hv,hH,hmark,hmid⟩ := shape k hk
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨n,hn,hr,hcard,hs⟩ := hit H T hkH hdis v hv F (Nat.nth Nat.Prime L+F+3)
  let Q := H.filter (fun h => (n+h).Prime)
  have hsub : Q.image (fun h => n+h) ⊆ (Icc n (n+D)).filter Nat.Prime := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.add_le_add_left (hH h (mem_filter.mp hh).1).1 n⟩,(mem_filter.mp hh).2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (fun {_ _} hh => Nat.add_left_cancel hh)] at hc
  obtain ⟨l,hl,hrank,hL⟩ := consecutive_primes_of_card (hcard.trans hc)
  have locate (i : ℕ) (hi : i ≤ m) : ∃ h ∈ H, OMA.S_oeis_a244266.prime (l+i)=n+h := by
    let x := Nat.nth Nat.Prime (l+i-1)
    have hx : x.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hb : n ≤ x ∧ x ≤ n+D := hrank i hi
    let u := x-n
    have hu : n+u=x := by dsimp [u]; omega
    refine ⟨u,?_,hu.symm⟩
    by_contra hnH
    obtain ⟨q,hq,hqF,hd⟩ := hmark u (by dsimp [u]; omega) hnH
    have congr := ((hr q hq hqF).of_dvd (dvd_pow_self q (by decide : 2≠0))).add_right u
    have hh : q ∣ x := by rwa [← hu,Nat.ModEq.dvd_iff congr (dvd_refl q)]
    rcases (Nat.dvd_prime hx).mp hh with hh|hh
    · exact hq.ne_one hh
    · omega
  refine ⟨l,⟨hl,?_⟩,hL L (by omega)⟩
  intro i hi j hj
  obtain ⟨a,ha,e₁⟩ := locate i hi
  obtain ⟨b,hb,e₂⟩ := locate j hj
  have hp : (n+a).Prime := e₁ ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hnodd : ¬2 ∣ n+a := fun hd => (by omega : n+a≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  rw [e₁,e₂]
  by_cases he : a=b
  · subst b
    rw [← two_mul,squarefree_mul_iff]
    exact ⟨Nat.prime_two.prime.irreducible.isRelPrime_iff_not_dvd.mpr hnodd,Nat.prime_two.squarefree,hp.squarefree⟩
  · obtain ⟨z,hz,hzsum,hze⟩ := hmid a ha b hb he
    have hna := (hH a ha).2
    have hzodd : ¬2 ∣ n+z := by omega
    rw [show (n+a)+(n+b)=2*(n+z) by omega,squarefree_mul_iff]
    exact ⟨Nat.prime_two.prime.irreducible.isRelPrime_iff_not_dvd.mpr hzodd,Nat.prime_two.squarefree,hs z hz⟩

end OMA.R_oeis_a244266_R1
