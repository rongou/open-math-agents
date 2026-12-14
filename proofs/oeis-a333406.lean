import OMAStatements.S_oeis_a333406

/-!
A333406, proposed by Eric Angelini and Carole Dubois.
Daniel Zagaynov's first proof uses distinct predecessors and jump lengths to
exclude a covered tail. Reflecting the landing positions gives a third
family of distinct coordinates, bounding coverage in every finite prefix.
-/

open Finset OMA.S_oeis_a333406

namespace CommaPermutation

private lemma smallest_sum (s : Finset ℕ) :
    ∑ i ∈ range s.card, i ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have sub : s ⊆ range a := fun i hi => mem_range.mpr (h i hi)
    have bound := card_le_card sub
    have ne : a ∉ s := fun ha => (h a ha).false
    simp [ne, sum_range_succ] at bound ⊢
    omega

/-- Within the first N positions, at most (2N−1)/3 distinct positions
can be reached by forward jumps with distinct positive lengths. -/
theorem landing_bound (N : ℕ) (s : Finset ℕ) (b : ℕ → ℕ) (inj : Function.Injective b)
    (pos : ∀ i, 0 < b i) (inside : ∀ x ∈ s, x < N)
    (hit : ∀ x ∈ s, ∃ i, i+b i=x) (hne : s.Nonempty) :
    3*s.card+1 ≤ 2*N := by
  classical
  let g (x : ℕ) := if h : x ∈ s then (hit x h).choose else 0
  have eqn (x) (h : x ∈ s) : g x+b (g x)=x := by simpa [g,h] using (hit x h).choose_spec
  have gi : Set.InjOn g s := fun x hx y hy eq => by rw [← eqn x hx, ← eqn y hy, eq]
  have lower (f : ℕ → ℕ) (hf : Set.InjOn f s) :
      ∑ i ∈ range s.card, i ≤ ∑ i ∈ s, f i := by
    simpa [card_image_of_injOn hf,sum_image hf] using smallest_sum (s.image f)
  have A := lower g gi
  have B := lower (fun x => b (g x)-1) (by
    intro x hx y hy hxy
    apply gi hx hy; apply inj; have := pos (g x); have := pos (g y)
    dsimp at hxy; omega)
  have C := lower (fun x => N-1-x) (by
    intro x hx y hy hxy
    have := inside x hx; have := inside y hy
    dsimp at hxy; omega)
  have E : (∑ x ∈ s, g x) + (∑ x ∈ s, (b (g x)-1)) + (∑ x ∈ s, (N-1-x)) =
      s.card*(N-2) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ s, (N-2) := sum_congr rfl fun x hx => by
        have := eqn x hx; have := inside x hx; have := pos (g x); omega
      _ = _ := by simp
  have hs := Finset.card_pos.mpr hne
  obtain ⟨x,hx⟩ := hne
  have := inside x hx; have := eqn x hx; have := pos (g x)
  have NN : N-2+2=N := by omega
  have R := sum_range_id_mul_two s.card
  have sc : s.card-1+1=s.card := by omega
  apply Nat.le_of_mul_le_mul_left (c:=s.card) _ hs
  nlinarith [congrArg (fun z => z*s.card) NN, congrArg (fun z => s.card*z) sc]

/-- The finite coverage bound is attained for N=3q+2. The map permutes
the positive jump lengths and lands on exactly the consecutive final 2q+1 positions. -/
theorem sharp (q : ℕ) : ∃ b : ℕ → ℕ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
    ∀ x < 3*q+2, ((∃ i, i+b i=x) ↔ q+1 ≤ x) := by
  let b (i : ℕ) := if i ≤ q then i+q+1 else if i ≤ 2*q then i-q else i+1
  refine ⟨b,?_,?_,?_⟩
  · intro i j h
    dsimp [b] at h; split_ifs at h <;> omega
  · intro i; dsimp [b]; split_ifs <;> omega
  · intro x hx
    constructor
    · rintro ⟨i,eq⟩; dsimp [b] at eq; split_ifs at eq <;> omega
    · intro lo
      let t := (x-q-1)/2
      by_cases parity : (x-q-1)%2=0
      · exact ⟨t,by dsimp [b,t]; split_ifs <;> omega⟩
      · exact ⟨q+1+t,by dsimp [b,t]; split_ifs <;> omega⟩

private noncomputable abbrev pick (j : ℕ) := next (terms j)

private lemma terms_map (k : ℕ) : terms k = (List.range k).map pick := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [terms, List.range_succ, List.map_append, List.map_singleton] using
                   congrArg (fun L => L ++ [pick k]) ih

private lemma entry {i k : ℕ} (h : i < k) : (terms k).getD i 0 = pick i := by
  rw [terms_map, List.getD_eq_getElem _ _ (by simpa)]
  simp

private lemma choice (L : List ℕ) : IsLeast {m : ℕ | 0 < m ∧ m ∉ L ∧
    ((∃ k, k < L.length ∧ k+L.getD k 0=L.length) → ¬ (lead m).Prime)} (next L) := by
  refine ⟨Nat.sInf_mem ?_,fun _ hi => Nat.sInf_le hi⟩
  let m := 10^L.sum
  have big : L.sum < m := Nat.lt_pow_self (by decide)
  refine ⟨m, by positivity, fun h => big.not_ge (List.le_sum_of_mem h), ?_⟩
  have digits := Nat.digits_base_pow_mul (b:=10) (k:=L.sum) (m:=1) (by decide) (by decide)
  intro _
  simp only [Nat.mul_one] at digits
  unfold lead
  rw [digits,show Nat.digits 10 1 = [1] by decide]
  simpa using Nat.not_prime_one

private lemma inject : Function.Injective pick := by
  suffices ∀ i j, i < j → pick i ≠ pick j by
    intro i j h; rcases lt_trichotomy i j with l|e|g
    · exact ((this i j l) h).elim
    · exact e
    · exact ((this j i g) h.symm).elim
  intro i j h eq
  apply (choice (terms j)).1.2.1
  change pick j ∈ terms j
  rw [terms_map, ← eq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

/-- A positive m occurs within the first max(1,3m−3) terms of the OEIS sequence. -/
theorem occurs_by (m : ℕ) (hm : 0 < m) : ∃ j < (max 1 (3*m-3)), pick j=m := by
  classical
  by_contra! missing
  let I := range ((max 1 (3*m-3)))
  let H := I.filter fun j => m < pick j
  have hit (x : ℕ) (hx : x ∈ H) : ∃ i, i+pick i=x := by
    obtain ⟨hx,gt⟩ := mem_filter.mp hx
    have bound : x < (max 1 (3*m-3)) := mem_range.mp hx
    have fresh : m ∉ terms x := by
      rw [terms_map]; rintro h; obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      exact missing i ((List.mem_range.mp hi).trans bound) eq
    by_contra! no
    apply gt.not_ge ((choice (terms x)).2 ⟨hm,fresh,?_⟩)
    rintro ⟨i,hi,eq⟩
    have len : (terms x).length=x := by simp [terms_map]
    rw [len] at hi eq
    rw [entry hi] at eq
    exact (no i eq).elim
  have small : ((I \ H).image pick) ⊆ Icc 1 (m-1) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    have ne := missing i (mem_range.mp hin)
    have ng : ¬ m < pick i := fun h => hout (mem_filter.mpr ⟨hin,h⟩)
    exact mem_Icc.mpr ⟨(choice _).1.1,by omega⟩
  have count := card_le_card small
  rw [card_image_of_injective _ inject,Nat.card_Icc,card_sdiff_of_subset (filter_subset _ _)] at count
  change I.card-H.card ≤ m-1+1-1 at count
  have size : I.card=(max 1 (3*m-3)) := card_range _
  have hn : H.Nonempty := card_pos.mp (by omega)
  have bd := landing_bound ((max 1 (3*m-3))) H pick inject (fun i => (choice _).1.1)
    (fun x hx => mem_range.mp (mem_filter.mp hx).1) hit hn
  omega

theorem bounded_preimage (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ n ≤ (max 1 (3*m-3)) ∧ a n=m := by
  obtain ⟨j,hj,h⟩ := occurs_by m hm
  exact ⟨j+1,by omega,by omega,by unfold a; rw [Nat.add_sub_cancel,entry (Nat.lt_succ_self j)]; exact h⟩

end CommaPermutation

open CommaPermutation in
theorem OMA.solution : type_of% @OMA.S_oeis_a333406.main := by
  have spec {n : ℕ} (h : 1 ≤ n) : a n = pick (n-1) := entry (by omega)
  refine ⟨fun x hx => ?_,fun x hx y hy h => ?_,fun m hm => ?_⟩
  · rw [Set.mem_ofPred_eq, spec hx]; exact (choice _).1.1
  · rw [spec hx,spec hy] at h
    have := inject h
    change 1 ≤ x at hx; change 1 ≤ y at hy; omega
  · obtain ⟨n,hn,_,eq⟩ := bounded_preimage m hm
    exact ⟨n,hn,eq⟩
