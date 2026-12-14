import OMAStatements.S_mo_85570
import Mathlib

open OMA.S_mo_85570
open Function

namespace OMA.P_mo_85570

theorem orbit_bound {A : Type} [Fintype A] (f : A → A) (P : A → Prop) (a : A)
    (h : ∃ i : Nat, P (f^[i] a)) : ∃ i < Fintype.card A, P (f^[i] a) := by
  classical
  let n := Nat.find h
  have hn : P (f^[n] a) := Nat.find_spec h
  have aux (i j : Nat) (hij : i < j) (hj : j ≤ n) (he : f^[i] a = f^[j] a) : False := by
    have hh : P (f^[(n-j)+i] a) := by
      rw [iterate_add_apply, he, ← iterate_add_apply, show n-j+j = n by omega]
      exact hn
    have hm : n ≤ (n-j)+i := Nat.find_min' h hh
    omega
  have inj : Injective (fun j : Fin (n+1) => f^[j.val] a) := by
    intro i j he
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact aux i.val j.val hl (by omega) he
    · exact aux j.val i.val hl (by omega) he.symm
  have hc := Fintype.card_le_of_injective _ inj
  simp at hc
  exact ⟨n, by omega, hn⟩

def execute {A B : Type} (f : A → Sum (Option B) A) : Nat → A → Option B
  | 0, _ => none
  | n+1, a => match f a with
    | .inl b => b
    | .inr a' => execute f n a'

def next {A B : Type} (f : A → Sum (Option B) A) (a : A) : A :=
  match f a with
  | .inl _ => a
  | .inr a' => a'

theorem execute_iff {A B : Type} (f : A → Sum (Option B) A) (n : Nat) (a : A) (b : B) :
    execute f n a = some b ↔ ∃ i < n, f ((next f)^[i] a) = .inl (some b) := by
  induction n generalizing a with
  | zero => simp [execute]
  | succ n ih =>
    cases hf : f a with
    | inl r =>
      have hfix : next f a = a := by simp [next, hf]
      simp only [execute, hf, iterate_fixed hfix, Sum.inl.injEq]
      exact ⟨fun h => ⟨0, Nat.zero_lt_succ _, h⟩, fun ⟨_, _, h⟩ => h⟩
    | inr a' =>
      have hnext : next f a = a' := by simp [next, hf]
      rw [execute, hf, ih]
      constructor
      · rintro ⟨i, hi, he⟩
        exact ⟨i+1, by omega, by simpa only [iterate_succ_apply, hnext] using he⟩
      · rintro ⟨i, hi, he⟩
        cases i with
        | zero => simp [hf] at he
        | succ i =>
          exact ⟨i, by omega, by simpa only [iterate_succ_apply, hnext] using he⟩

def embed (C : Nat) (b : Fin 2) : Fin (C+2) := ⟨C+b.val, by omega⟩

def transition (M : FSM) (C : Nat) (hC : M.C = C+2)
    (s : Fin M.S) (c : Fin (C+2)) : Sum (Option (Fin M.S × Fin C)) (Fin M.S × Fin 2) :=
  match M.step s ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hC.symm⟩ with
  | none => .inl none
  | some (s', c') =>
    if h : c'.val < C then .inl (some (s', ⟨c'.val,h⟩))
    else if c'.val = C then .inr (s',1) else .inr (s',0)

def internal (M : FSM) (C : Nat) (hC : M.C = C+2) (a : Fin M.S × Fin 2) :=
  transition M C hC a.1 (embed C a.2)

theorem join_succ (M : FSM) (C : Nat) (hC : M.C = C+2) (n : Nat)
    (s : Fin M.S) (c : Fin (C+2)) :
    joinLoop M C hC (n+1) s c =
      match transition M C hC s c with
      | .inl b => b
      | .inr a => joinLoop M C hC n a.1 (embed C a.2) := by
  simp only [joinLoop, transition]
  cases he : M.step s ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hC.symm⟩ with
  | none => simp [he]
  | some pair =>
    obtain ⟨s', c'⟩ := pair
    by_cases hh : c'.val < C
    · simp [he, hh]
    · by_cases hh' : c'.val = C
      · simp [he, hh, hh', embed]
      · simp [he, hh, hh', embed]

theorem internal_eq (M : FSM) (C : Nat) (hC : M.C = C+2)
    (n : Nat) (a : Fin M.S × Fin 2) :
    joinLoop M C hC n a.1 (embed C a.2) = execute (internal M C hC) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [join_succ, execute]
    cases he : transition M C hC a.1 (embed C a.2) with
    | inl r =>
      have hi : internal M C hC a = .inl r := he
      simp only [he, hi]
    | inr a' =>
      have hi : internal M C hC a = .inr a' := he
      simp only [he, hi]
      exact ih a'

theorem exact_loop (M : FSM) (C : Nat) (hC : M.C = C+2) (s : Fin M.S)
    (c : Fin (C+2)) (k : Nat) (b : Fin M.S × Fin C) :
    joinLoop M C hC k s c = some b →
    joinLoop M C hC (2*M.S+1) s c = some b := by
  intro h
  cases k with
  | zero => simp [joinLoop] at h
  | succ k =>
    rw [join_succ] at h ⊢
    cases he : transition M C hC s c with
    | inl r => simpa [he] using h
    | inr a =>
      simp only [he] at h ⊢
      rw [internal_eq] at h ⊢
      rw [execute_iff] at h ⊢
      obtain ⟨i, _, hi⟩ := h
      obtain ⟨j, hj, he'⟩ := orbit_bound (next (internal M C hC))
        (fun x => internal M C hC x = .inl (some b)) a ⟨i, hi⟩
      exact ⟨j, by simpa [Nat.mul_comm] using hj, he'⟩

theorem monotone_loop (M : FSM) (C : Nat) (hC : M.C = C+2) (s : Fin M.S)
    (c : Fin (C+2)) (n k : Nat) (hn : n ≤ k) (b : Fin M.S × Fin C)
    (h : joinLoop M C hC n s c = some b) : joinLoop M C hC k s c = some b := by
  cases n with
  | zero => simp [joinLoop] at h
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [join_succ] at h ⊢
      cases he : transition M C hC s c with
      | inl r => simpa [he] using h
      | inr a =>
        simp only [he] at h ⊢
        rw [internal_eq, execute_iff] at h ⊢
        obtain ⟨i, hi, he'⟩ := h
        exact ⟨i, by omega, he'⟩

def one : FSM := ⟨1, 1, fun s c => some (s,c)⟩
def loopExample : FSM :=
  ⟨1, 4, fun s c => some (s, if c.val = 1 then 1 else 2)⟩

end OMA.P_mo_85570

open OMA.P_mo_85570

theorem OMA.solution : type_of% @OMA.S_mo_85570.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G
    have bound : ∃ N : Nat, ∀ g ∈ G, g.S ≤ N := by
      induction G with
      | nil => exact ⟨0, by simp⟩
      | cons g G ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨max g.S N, ?_⟩
        intro m hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact le_max_left _ _
        · exact (hN m hm).trans (le_max_right _ _)
    obtain ⟨N, hN⟩ := bound
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N+1)
    refine ⟨⟨p, 1, fun _ _ => none⟩, hp.two_le, rfl, ?_⟩
    have prop {k : Nat} {M : FSM} (h : BuildableWithCount G k M) : p ∣ M.S → M.S = 0 := by
      induction h with
      | base hm =>
        intro hd
        by_contra hz
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
        have := hN _ hm
        omega
      | tensor h1 h2 ih1 ih2 =>
        change p ∣ _ * _ → _ * _ = 0
        intro hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · simp [ih1 hd]
        · simp [ih2 hd]
      | relabel _ _ ih => exact ih
      | join _ _ _ ih => exact ih
    rintro M ⟨k, hk⟩ he
    change M.S = p at he
    have hz := prop hk (by rw [he])
    exact hp.ne_zero (he.symm.trans hz)
  · intro M C hC s c
    constructor
    · intro h k
      cases hk : joinLoop M C hC k s ⟨c.val, by omega⟩ with
      | none => rfl
      | some res =>
        have he := exact_loop M C hC s ⟨c.val, by omega⟩ k res hk
        rw [h] at he
        contradiction
    · intro res h k hk
      exact monotone_loop M C hC s _ _ _ hk res h
  · intro G hG k M h
    have hb : 2^k ≤ M.S := by
      induction h with
      | base hm => simpa using hG _ hm
      | tensor h1 h2 ih1 ih2 =>
        simp only [tensor, pow_add]
        exact Nat.mul_le_mul ih1 ih2
      | relabel _ _ ih => exact ih
      | join _ _ _ ih => exact ih
    exact ⟨hb, Nat.lt_two_pow_self.trans_le hb⟩
  · refine ⟨[one], ?_⟩
    intro k
    induction k with
    | zero => exact ⟨one, .base (by simp), rfl⟩
    | succ k ih =>
      obtain ⟨M, hM, hs⟩ := ih
      refine ⟨tensor M one, .tensor hM (.base (by simp)), ?_⟩
      simp [tensor, one, hs]
  · let M := joinLastTwo loopExample 2 rfl
    refine ⟨[loopExample], M, ?_, ⟨1, .join 2 rfl (.base (by simp))⟩, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst g
      intro s c
      simp [loopExample]
    · exact ⟨(0 : Fin 1), (0 : Fin 2), by decide⟩
    · exact ⟨(0 : Fin 1), (1 : Fin 2), ((0 : Fin 1),(1 : Fin 2)), by decide⟩
