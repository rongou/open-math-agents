import OMAStatements.S_oeis_a253897

/-!
For any positive prefix with product at least three, (product - 1) * sum
is a fresh admissible extension. Hence the greedy rule never stalls.
It also forgets the order of the prefix. This permits a common restart
from [1,...,50] for the seeds 3 and 4 (A253897 and A252984).

H1 certifies that seed 3 reaches this state. H2 asks for unbounded slack
between the sum of a restarted prefix and the triangular number for one
more term. If m never appears, adjoining m gives distinct positive integers
and bounds that slack by m. No asymptotic estimate on individual jumps
or a permanent bound on the displacement is required.
-/

namespace OMA.R_oeis_a253897_R1
open OMA.S_oeis_a253897 Finset

theorem fresh {L : List ℕ} (hs : 0 < L.sum) (hp : 3 ≤ L.prod) :
    0 < next L ∧ next L ∉ L ∧ (L.sum + next L) ∣ L.prod * next L := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ L.sum + m ∣ L.prod * m})
  have gt : L.sum < (L.prod - 1) * L.sum :=
    lt_mul_of_one_lt_left hs (by omega)
  refine ⟨_,hs.trans gt,fun h => gt.not_ge (List.le_sum_of_mem h), L.prod - 1,?_⟩
  have eq : L.sum + (L.prod - 1) * L.sum = L.prod * L.sum := by
    rw [← one_add_mul, Nat.add_sub_of_le (by omega)]
  rw [eq]
  ring

theorem sameNext {L R : List ℕ} (p : L.Perm R) : next L = next R := by
  unfold next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq,p.sum_eq,p.prod_eq,p.mem_iff]

theorem sameOrbit {L R : List ℕ} (p : L.Perm R) (n : ℕ) :
    ((fun l => l ++ [next l])^[n] L).Perm ((fun l => l ++ [next l])^[n] R) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.append (by rw [sameNext ih])

private lemma valid (n : ℕ) :
    (initialTerms n).length = n+1 ∧ 0 < (initialTerms n).sum ∧ 3 ≤ (initialTerms n).prod ∧
    (initialTerms n).Nodup ∧ ∀ x ∈ initialTerms n, 0 < x := by
  induction n with
  | zero => simp [initialTerms]
  | succ n ih =>
    obtain ⟨len,hs,hp,nd,pos⟩ := ih
    obtain ⟨hx,freshx,_⟩ := fresh hs hp
    rw [initialTerms]
    refine ⟨by simp [len], by simp; omega, ?_, ?_, ?_⟩
    · simp only [List.prod_append,List.prod_singleton]
      exact hp.trans (Nat.le_mul_of_pos_right _ hx)
    · exact List.nodup_append.mpr ⟨nd,by simp,by simp; exact fun _ h e => freshx (e ▸ h)⟩
    · simp only [List.mem_append,List.mem_singleton]
      rintro x (h|rfl)
      · exact pos x h
      · exact hx

private lemma last (n : ℕ) : value (n+1) = next (initialTerms n) := by
  rw [value,initialTerms,List.getD_append_right _ _ _ _ (valid n).1.le,(valid n).1]
  simp

private lemma seen (n x : ℕ) : x ∈ initialTerms n ↔ ∃ i ≤ n, value i = x := by
  induction n with
  | zero => simp [value,initialTerms,eq_comm]
  | succ n ih =>
    rw [initialTerms,List.mem_append, List.mem_singleton, ih, ← last]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨_,le_rfl,e.symm⟩
    · rintro ⟨i,hi,rfl⟩
      rcases hi.eq_or_lt with rfl|lt
      · exact Or.inr rfl
      · exact Or.inl ⟨_,Nat.le_of_lt_succ lt,rfl⟩

theorem injective : Function.Injective value := by
  have ne : ∀ i j : ℕ, i < j → value i ≠ value j := by
    intro i j lt e
    cases j with
    | zero => omega
    | succ j =>
      have h := (seen j _).mpr ⟨i,Nat.le_of_lt_succ lt,e⟩
      rw [last] at h
      exact (fresh (valid j).2.1 (valid j).2.2.1).2.1 h
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm) (le_of_not_gt fun h => ne _ _ h e)

private lemma lower (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) :
    (∑ i ∈ range s.card, (i+1)) ≤ ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · simp
    let m := s.max' h
    have mem : m ∈ s := s.max'_mem h
    have le : s.card ≤ m := by
      have sub : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨pos i hi,le_max' _ i hi⟩
      simpa using card_le_card sub
    have step := ih (s.erase m) (erase_ssubset mem) (fun i hi => pos i (mem_of_mem_erase hi))
    have c := card_pos.mpr h
    rw [card_erase_of_mem mem] at step
    rw [← sum_erase_add s (fun i => i) mem]
    calc
      _ = (∑ i ∈ range (s.card - 1), (i+1)) + s.card := by
        simpa [Nat.sub_add_cancel c] using sum_range_succ (fun i => i+1) (s.card-1)
      _ ≤ _ := Nat.add_le_add step le

theorem orbit (k n : ℕ) :
    initialTerms (k+n) = (fun l => l ++ [next l])^[n] (initialTerms k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,initialTerms,Function.iterate_succ_apply',ih]

def H1 : Prop := (initialTerms 49).Perm (List.range' 1 50)

def H2 : Prop := ∀ b : ℕ, ∃ n : ℕ,
    ((fun l => l ++ [next l])^[n] (List.range' 1 50)).sum + b <
      ∑ i ∈ Finset.range (n+51), (i+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253897.main := by
  intro h1 h2
  refine ⟨injective, Set.ext ?_⟩
  intro b
  change (∃ i, value i = b) ↔ 0 < b
  constructor
  · rintro ⟨i,rfl⟩
    exact (valid i).2.2.2.2 _ ((seen i _).mpr ⟨_,le_rfl,rfl⟩)
  · intro hb
    obtain ⟨n,hs⟩ := h2 b
    rw [← (sameOrbit h1 n).sum_eq, ← orbit] at hs
    let L := initialTerms (49+n)
    obtain ⟨len,_,_,nd,pos⟩ := valid (49+n)
    by_contra fail
    have miss : b ∉ L := by
      intro m
      obtain ⟨i,_,e⟩ := (seen _ _).mp m
      exact fail ⟨i,e⟩
    have nd' : (b::L).Nodup := List.nodup_cons.mpr ⟨miss,nd⟩
    have bound := lower (b::L).toFinset (by
      simp only [List.mem_toFinset,List.mem_cons]
      rintro i (rfl|hi)
      · exact hb
      · exact pos i hi)
    rw [List.toFinset_card_of_nodup nd',List.sum_toFinset (fun i => i) nd',
        List.length_cons,show L.length + 1 = n+51 by dsimp [L]; omega] at bound
    exact hs.not_ge (by simpa [L,add_comm] using bound)

end OMA.R_oeis_a253897_R1
