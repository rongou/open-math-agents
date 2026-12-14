import OMAStatements.S_mo_439908

open OMA.S_mo_439908

namespace OMA.P_mo_439908

theorem part1 : ¬ ∃ f : ℂ → (Fin 2 → ℂ), Function.Injective f ∧ ∀ z, f (-z) = f z := by
  rintro ⟨f, hf, h⟩
  have h1 : (-1 : ℂ) = 1 := hf (h 1)
  norm_num at h1

theorem mem_zeros {K V E : Type*} [Field K] {src dst : E → V} {d : V → Type*}
    (S : Set (MvPolynomial (Coords src dst d) K)) (M : Rep K src dst d) :
    M ∈ zeros S ↔ ∀ p ∈ S, MvPolynomial.eval (point M) p = 0 := Iff.rfl

def iota {V E : Type*} (src dst : E → V) (d c : V → Type*) :
    Coords src dst d → Coords src dst (fun v => d v ⊕ c v) :=
  fun x => ⟨x.1, Sum.inl x.2.1, Sum.inl x.2.2⟩

theorem pad_injective {K V E : Type*} [Field K] (src dst : E → V) (d c : V → Type*) :
    Function.Injective (pad (K := K) (src := src) (dst := dst) (d := d) (c := c)) := by
  intro M M' h
  funext e
  ext i j
  exact congrFun (congrFun (congrFun h e) (Sum.inl i)) (Sum.inl j)

theorem pad_equiv {K V E : Type*} [Field K] (src dst : E → V) (n m : V → ℕ) :
    ∀ (M : Rep K src dst (fun v => Fin (n v)))
      (g : ∀ v, (Matrix (Fin (n v)) (Fin (n v)) K)ˣ),
    pad (src := src) (dst := dst) (d := fun v => Fin (n v)) (c := fun v => Fin (m v))
        (fun e => (g (dst e)).val * M e * ((g (src e))⁻¹).val) =
      fun e => padBase (c := Fin (m (dst e))) (g (dst e)).val *
        pad (c := fun v => Fin (m v)) M e *
        padBase (c := Fin (m (src e))) ((g (src e))⁻¹).val := by
  intro M g
  funext e
  simp [pad, padBase, Matrix.fromBlocks_multiply]

theorem zeros_pad {K V E : Type*} [Field K] (src dst : E → V) (d c : V → Type*)
    (S : Set (MvPolynomial (Coords src dst d) K)) :
    ∃ T : Set (MvPolynomial (Coords src dst (fun v => d v ⊕ c v)) K),
      pad (c := c) '' zeros S = zeros T := by
  refine ⟨MvPolynomial.rename (iota src dst d c) '' S ∪
    {q | ∃ (e : E) (i : d (dst e) ⊕ c (dst e)) (j : d (src e) ⊕ c (src e)),
      (i.isRight = true ∨ j.isRight = true) ∧
      q = MvPolynomial.X (⟨e, i, j⟩ : Coords src dst (fun v => d v ⊕ c v))}, ?_⟩
  ext N
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [mem_zeros] at hM
    rw [mem_zeros]
    intro q hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨e, i, j, hij, rfl⟩
    · rw [MvPolynomial.eval_rename]
      have hc : point (pad (c := c) M) ∘ iota src dst d c = point M := by
        funext y
        rfl
      rw [hc]
      exact hM p hp
    · rw [MvPolynomial.eval_X]
      rcases i with i | i <;> rcases j with j | j <;>
        first
          | (simp at hij; done)
          | simp [point, pad]
  · intro hN
    rw [mem_zeros] at hN
    have h0 : ∀ (e : E) (i : d (dst e) ⊕ c (dst e)) (j : d (src e) ⊕ c (src e)),
        (i.isRight = true ∨ j.isRight = true) → N e i j = 0 := by
      intro e i j hij
      have h := hN (MvPolynomial.X (⟨e, i, j⟩ : Coords src dst (fun v => d v ⊕ c v)))
        (Or.inr ⟨e, i, j, hij, rfl⟩)
      rw [MvPolynomial.eval_X] at h
      exact h
    refine ⟨fun e => (N e).toBlocks₁₁, ?_, ?_⟩
    · rw [mem_zeros]
      intro p hp
      have h := hN _ (Or.inl ⟨p, hp, rfl⟩)
      rw [MvPolynomial.eval_rename] at h
      have hc : point N ∘ iota src dst d c =
          point (fun e => (N e).toBlocks₁₁) := by
        funext y
        rfl
      rw [hc] at h
      exact h
    · funext e
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rfl
      · exact (h0 e (Sum.inl i) (Sum.inr j) (Or.inr rfl)).symm
      · exact (h0 e (Sum.inr i) (Sum.inl j) (Or.inl rfl)).symm
      · exact (h0 e (Sum.inr i) (Sum.inr j) (Or.inl rfl)).symm

end OMA.P_mo_439908

theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  refine ⟨OMA.P_mo_439908.part1, ?_⟩
  intro K V E _ src dst n m d c big
  exact ⟨OMA.P_mo_439908.pad_injective src dst (fun v => Fin (n v)) (fun v => Fin (m v)),
    OMA.P_mo_439908.pad_equiv src dst n m,
    fun S => OMA.P_mo_439908.zeros_pad src dst (fun v => Fin (n v)) (fun v => Fin (m v)) S⟩
