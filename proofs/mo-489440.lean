import OMAStatements.S_mo_489440

open OMA.S_mo_489440

namespace OMA.P_mo_489440

private lemma bAll_eq_zero_iff (g : ℕ → ℕ → ℕ) (x n : ℕ) :
    bAll g x n = 0 ↔ ∀ i < n, g x i = 0 := by
  induction n with
  | zero =>
    simp [bAll]
  | succ n ih =>
    simp only [bAll, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

private lemma bEx_eq_zero_iff (g : ℕ → ℕ → ℕ) (x n : ℕ) :
    bEx g x n = 0 ↔ ∃ i < n, g x i = 0 := by
  induction n with
  | zero =>
    simp [bEx]
  | succ n ih =>
    simp only [bEx, Nat.mul_eq_zero, ih]
    constructor
    · rintro (⟨i, hi, hgi⟩ | hgn)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩
      · exact ⟨n, Nat.lt_succ_self n, hgn⟩
    · rintro ⟨i, hi, hgi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hgi⟩
      · exact Or.inr hgi

private lemma primrec₂_bAll {g : ℕ → ℕ → ℕ} (hg : Primrec₂ g) : Primrec₂ (bAll g) := by
  have hstep : Primrec₂ (fun (x : ℕ) (p : ℕ × ℕ) => p.2 + g x p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec : Primrec₂ fun x n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + g x i) n :=
    Primrec.nat_rec (Primrec.const 0) hstep
  refine hrec.of_eq fun x n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [bAll, ih]

private lemma primrec₂_bEx {g : ℕ → ℕ → ℕ} (hg : Primrec₂ g) : Primrec₂ (bEx g) := by
  have hstep : Primrec₂ (fun (x : ℕ) (p : ℕ × ℕ) => p.2 * g x p.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec : Primrec₂ fun x n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun i acc => acc * g x i) n :=
    Primrec.nat_rec (Primrec.const 1) hstep
  refine hrec.of_eq fun x n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [bEx, ih]

end OMA.P_mo_489440

open OMA.S_mo_489440 OMA.P_mo_489440 in
theorem OMA.solution : type_of% @OMA.S_mo_489440.main := by
  refine ⟨?_, ?_⟩
  · intro g hg
    exact ⟨primrec₂_bAll hg, primrec₂_bEx hg, bAll_eq_zero_iff g, bEx_eq_zero_iff g⟩
  · intro g hg
    refine ⟨fun n => g (Nat.unpair n).1 (Nat.unpair n).2,
      hg.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair), ?_⟩
    constructor
    · intro h n
      exact h (Nat.unpair n).1 (Nat.unpair n).2
    · intro h x y
      have hxy := h (Nat.pair x y)
      simpa [Nat.unpair_pair] using hxy
