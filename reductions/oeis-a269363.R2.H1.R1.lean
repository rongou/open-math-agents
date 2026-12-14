import OMAReductions.R_oeis_a269363_R2

/-!
# A prime criterion for connectivity in OEIS A269363

For the odd-part graph of @er3s56 (PR #163224), multiplication by any odd
fibbinary factor preserves the component. We adapt the repunit construction
of desk note #512491, spacing its digits far enough apart to accommodate
the whole factor. This gives a common neighbor even for arbitrarily large
factors. In the other direction, the products on a path give a quotient
of products of odd fibbinary numbers. Thus connectivity is equivalent to
a purely multiplicative test on primes. This treats only the static graph.
-/

namespace OMA.R_oeis_a269363_R2_H1_R1
open OMA.S_oeis_a269363

/-- Multiplication by an odd fibbinary factor admits a two-edge walk. -/
def H1 : Prop :=
  ∀ u a : ℕ, u % 4 = 3 → a % 4 = 1 → IsFibbinary a →
    ∃ z : ℕ, z % 4 = 3 ∧ IsFibbinary (u*z) ∧ IsFibbinary (u*a*z)

/-- Every odd prime is a quotient of products of odd fibbinary numbers,
possibly times 3. The two forms correspond to the residues 1 and 3 mod 4. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)

lemma classify (h : H2) (n : ℕ) (hn : n % 2 = 1) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (n * L.prod = R.prod ∨ n * L.prod = 3 * R.prod) := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨[], [], by simp⟩
  | prime_mul p m hp ih =>
    rw [Nat.mul_mod] at hn
    obtain ⟨L, R, hL, hR, he⟩ := h p hp (by rintro rfl; simp at hn)
    obtain ⟨A, B, hA, hB, hf⟩ := ih (by
      by_contra e
      simp [show m % 2 = 0 by omega] at hn)
    have hl : ∀ a ∈ L ++ A, a % 4 = 1 ∧ IsFibbinary a :=
      fun a ha => (List.mem_append.mp ha).elim (hL a) (hA a)
    have hr : ∀ a ∈ R ++ B, a % 4 = 1 ∧ IsFibbinary a :=
      fun a ha => (List.mem_append.mp ha).elim (hR a) (hB a)
    have eq : p*m*(L ++ A).prod = (p*L.prod)*(m*A.prod) := by rw [List.prod_append]; ring
    rcases he with e|e <;> rcases hf with f|f
    · exact ⟨L ++ A, R ++ B, hl, hr, .inl (by rw [eq, e, f, List.prod_append])⟩
    · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
    · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
    · refine ⟨L ++ A, 9 :: (R ++ B), hl, ?_, .inl ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
        · exact hr a ha
      · rw [eq, e, f, List.prod_cons, List.prod_append]
        ring

lemma residue (L : List ℕ) (hl : ∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) : L.prod % 4 = 1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.prod_cons, Nat.mul_mod, (hl a (by simp)).1, ih (fun x hx => hl x (by simp [hx]))]

lemma walk (hn : H1) (u : ℕ) (hu : u % 4 = 3) (L : List ℕ)
    (hl : ∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) :
    Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3)
      u (u*L.prod) := by
  induction L generalizing u with
  | nil => simpa using (Relation.ReflTransGen.refl (a := u)
      (r := fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3))
  | cons a L ih =>
    obtain ⟨ha, hf⟩ := hl a (by simp)
    obtain ⟨z, hz, hx, hy⟩ := hn u a hu ha hf
    have hua : u*a % 4 = 3 := by rw [Nat.mul_mod, hu, ha]
    rw [List.prod_cons, ← mul_assoc]
    apply Relation.ReflTransGen.trans _ (ih _ hua (fun x h => hl x (by simp [h])))
    exact .tail (.single ⟨hx, hu, hz⟩) ⟨by rw [mul_comm]; exact hy, hz, hua⟩

lemma backwards {u v : ℕ}
    (h : Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3) u v) :
    Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .head ⟨by rw [mul_comm]; exact he.1, he.2.2, he.2.1⟩ ih

lemma toThree (hn : H1) (h : H2) (u : ℕ) (hu : u % 4 = 3) :
    Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3) u 3 := by
  obtain ⟨L, R, hl, hr, he⟩ := classify h u (by omega)
  rcases he with e|e
  · have hm := congrArg (· % 4) e
    rw [Nat.mul_mod, hu, residue L hl, residue R hr] at hm
    contradiction
  · have hw := walk hn u hu L hl
    rw [e] at hw
    exact hw.trans (backwards (walk hn 3 rfl R hr))

lemma pathIdentity {v : ℕ}
    (h : Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3) 3 v) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    v * L.prod = 3 * R.prod := by
  induction h with
  | refl => exact ⟨[], [], by simp⟩
  | @tail x y _ he ih =>
    obtain ⟨L, R, hl, hr, e⟩ := ih
    refine ⟨9 :: R, x*y :: L, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
      · exact hr a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨by rw [Nat.mul_mod, he.2.1, he.2.2], he.1⟩
      · exact hl a ha
    · rw [List.prod_cons, List.prod_cons]
      calc
        _ = 3*y*(3*R.prod) := by ring
        _ = _ := by rw [← e]; ring

/-- Necessity ensures the arithmetic test adds no extra hypothesis. -/
theorem necessary (h : OMA.R_oeis_a269363_R2.H1) : H2 := by
  intro p hp h2
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_cases h3 : p % 4 = 3
  · obtain ⟨L, R, hl, hr, e⟩ := pathIdentity (h 3 p rfl h3)
    exact ⟨L, R, hl, hr, .inr e⟩
  · obtain ⟨L, R, hl, hr, e⟩ := pathIdentity (h 3 (3*p) rfl (by omega))
    rw [mul_assoc] at e
    exact ⟨L, R, hl, hr, .inl (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) e)⟩

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2.H1 := by
  intro hn h u v hu hv
  exact (toThree hn h u hu).trans (backwards (toThree hn h v hv))

end OMA.R_oeis_a269363_R2_H1_R1
