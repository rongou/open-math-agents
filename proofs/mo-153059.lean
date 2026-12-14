import OMAStatements.S_mo_153059
import Mathlib

namespace OMA.W250b

def g (n : ℕ) (c : Fin n → ℤ) : ℤ := ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)

theorem g_succ (n : ℕ) (c : Fin (n + 1) → ℤ) :
    g (n + 1) c = (c 0 + 1) + 3 * g n (Fin.tail c) := by
  unfold g
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, Fin.tail, mul_add, Finset.mul_sum]
  have h2 : ∀ i : Fin n, (3 : ℤ) ^ (i : ℕ) * 3 = 3 * 3 ^ (i : ℕ) := by
    intro i; ring
  simp only [h2]
  ring_nf

def D : Set ℤ := {-1, 0, 1}

theorem mem_D (x : ℤ) : x ∈ ({-1, 0, 1} : Set ℤ) ↔ -1 ≤ x ∧ x ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem main_aux (n : ℕ) :
    Set.BijOn (g n) {c | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} (Set.Ico 0 (3 ^ n)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro c _
      simp [g]
    · intro c _ c' _ _
      funext i; exact i.elim0
    · intro m hm
      simp only [pow_zero, Set.mem_Ico] at hm
      refine ⟨fun i => i.elim0, by simp, ?_⟩
      simp [g]; omega
  | succ n ih =>
    obtain ⟨hmap, hinj, hsurj⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have ht : Fin.tail c ∈ {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} :=
        fun i => hc i.succ
      have h1 := hmap ht
      have h0 := (mem_D _).1 (hc 0)
      simp only [Set.mem_Ico] at h1 ⊢
      rw [g_succ, pow_succ]
      constructor <;> nlinarith
    · intro c hc c' hc' he
      have ht : Fin.tail c ∈ {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} :=
        fun i => hc i.succ
      have ht' : Fin.tail c' ∈ {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} :=
        fun i => hc' i.succ
      have h0 := (mem_D _).1 (hc 0)
      have h0' := (mem_D _).1 (hc' 0)
      rw [g_succ, g_succ] at he
      have e0 : c 0 = c' 0 := by omega
      have et : g n (Fin.tail c) = g n (Fin.tail c') := by omega
      have := hinj ht ht' et
      rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail c', e0, this]
    · intro m hm
      simp only [Set.mem_Ico, pow_succ] at hm
      have hq : m / 3 ∈ Set.Ico (0 : ℤ) (3 ^ n) := by
        simp only [Set.mem_Ico]; constructor <;> omega
      obtain ⟨c', hc', he⟩ := hsurj hq
      refine ⟨Fin.cons (m % 3 - 1) c', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; rw [mem_D]; omega
        · simp only [Fin.cons_succ]; exact hc' j
      · rw [g_succ]
        simp only [Fin.cons_zero, Fin.tail_cons]
        rw [he]; omega

end OMA.W250b

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  exact OMA.W250b.main_aux n
