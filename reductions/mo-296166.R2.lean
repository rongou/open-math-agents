import OMAStatements.S_mo_296166

/-!
Reduction of mo-296166 (credit: @bigdegenenergy).

Split on whether `m = (n-1)/2` is prime.
* H1 (Petrov's case, provable): if `n` is odd, `n` is a strong probable prime and `(n-1)/2` is
  prime, then `n` is prime.  (Order of 2 mod `n` divides `2m`, so lies in `{1,2,m,2m}`; a
  smallest prime factor `p ≤ √n` of a composite `n` would give a too-small order.)
* H2 (open remainder): if `m` is a strong probable prime that is composite (a strong
  pseudoprime) and `2m+1` is a strong probable prime, then `2m+1` is prime.
-/

namespace OMA.R_mo_296166_R2

def H1 : Prop :=
  ∀ n : ℕ, Odd n → OMA.S_mo_296166.StrongProbablePrime n → ((n - 1) / 2).Prime → n.Prime

def H2 : Prop :=
  ∀ m : ℕ, OMA.S_mo_296166.StrongProbablePrime m → ¬ m.Prime →
    OMA.S_mo_296166.StrongProbablePrime (2 * m + 1) → (2 * m + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_296166.main := by
  intro h1 h2 n hn hspn hspm
  by_cases hp : ((n - 1) / 2).Prime
  · exact h1 n hn hspn hp
  · obtain ⟨k, rfl⟩ := hn
    have hk : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hk] at hspm hp
    exact h2 k hspm hp hspn

end OMA.R_mo_296166_R2
