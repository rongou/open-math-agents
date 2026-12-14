import OMAStatements.S_mo_336352

/-!
# Classifying solutions with a coordinate equal to one

For b=1 the equation factors as n²+1=(3a−1)c. For c=1 the
factorization is 2n²+1=(4b−1)(2a−1). For a=1 the factorization is
3n²+1=(3b−1)(3c−1). When n is even the last identity is impossible
by quadratic reciprocity. Every odd n admits a c=1 solution.

H1 gives the resulting exact classification. H2 asks for solutions in
the interior only at the even multiples of three missed by both divisor tests.
-/

namespace OMA.R_mo_336352_R3

def H1 : Prop := ∀ n : ℕ, (∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
  (a = 1 ∨ b = 1 ∨ c = 1) ∧ (n : ℤ)^2 = c*(4*a*b-a-b)-b) ↔
  (∃ q : ℕ, q % 3 = 2 ∧ q ∣ n^2+1) ∨ (∃ q : ℕ, q % 4 = 3 ∧ q ∣ 2*n^2+1)

def H2 : Prop := ∀ n : ℕ, 0 < n → 6 ∣ n →
  (∀ q : ℕ, q ∣ n^2+1 → q % 3 ≠ 2) → (∀ q : ℕ, q ∣ 2*n^2+1 → q % 4 ≠ 3) →
  ∃ a b c : ℤ, 1 < a ∧ 1 < b ∧ 1 < c ∧ (n : ℤ)^2 = c*(4*a*b-a-b)-b

theorem main : H1 → H2 → type_of% @OMA.S_mo_336352.main := by
  intro h1 h2 n hn h3
  by_cases hu : (∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
  (a = 1 ∨ b = 1 ∨ c = 1) ∧ (n : ℤ)^2 = c*(4*a*b-a-b)-b)
  · obtain ⟨a,b,c,ha,hb,hc,_,he⟩ := hu
    exact ⟨a,b,c,ha,hb,hc,he⟩
  · have h := fun c => hu ((h1 n).2 c)
    have h6 : 6 ∣ n := by
      rcases Nat.even_or_odd n with he | ⟨m, hm⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · exfalso
        apply h (Or.inr ⟨2*n^2+1, ?_, dvd_refl _⟩)
        rw [hm]
        ring_nf
        omega
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := h2 n hn h6
      (fun q hd hq => h (Or.inl ⟨q,hq,hd⟩)) (fun q hd hq => h (Or.inr ⟨q,hq,hd⟩))
    exact ⟨a,b,c,by omega,by omega,by omega,he⟩

end OMA.R_mo_336352_R3
