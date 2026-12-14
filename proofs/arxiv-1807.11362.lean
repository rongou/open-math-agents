import OMAStatements.S_arxiv_1807_11362

open OMA.S_arxiv_1807_11362

abbrev K := QuadraticAlgebra (ZMod 5) 2 0

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

instance : Fact (∀ r : ZMod 5, r ^ 2 ≠ 2 + 0 * r) := ⟨by decide⟩

instance : Fintype K := Fintype.ofEquiv (ZMod 5 × ZMod 5)
  (QuadraticAlgebra.equivProd (2 : ZMod 5) 0).symm

def first (x : K) : K :=
  if x ^ 12 = 1 then x * ⟨4, 4⟩ else x * ⟨3, 2⟩

def firstInv (x : K) : K :=
  if x ^ 12 = 1 then x * ⟨1, 4⟩ else x * ⟨3, 3⟩

def firstPerm : K ≃ K where
  toFun := first
  invFun := firstInv
  left_inv := by rintro ⟨a, b⟩; revert a b; decide +kernel
  right_inv := by rintro ⟨a, b⟩; revert a b; decide +kernel

def secondPerm : K ≃ K where
  toFun x := ⟨2 * x.re, x.im⟩
  invFun x := ⟨3 * x.re, x.im⟩
  left_inv := by rintro ⟨a, b⟩; revert a b; decide +kernel
  right_inv := by rintro ⟨a, b⟩; revert a b; decide +kernel

theorem additive (x y : K) : secondPerm (x + y) = secondPerm x + secondPerm y := by
  ext <;> simp [secondPerm, mul_add]

set_option maxHeartbeats 3000000 in
theorem monomials (x y : K) :
    secondPerm (x ^ 3 * y ^ 6) = firstPerm x ^ 3 * firstPerm y ^ 18 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  revert a b c d
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1807_11362.main) := by
  intro h
  have card : Fintype.card K = 25 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (2 : ZMod 5) 0), Fintype.card_prod, ZMod.card]
  have iso : ∃ f : K × K ≃ K × K, ∀ x y, arc 3 6 x y ↔ arc 3 18 (f x) (f y) := by
    refine ⟨firstPerm.prodCongr secondPerm, fun x y => ?_⟩
    change (_ = _) ↔ secondPerm x.2 + secondPerm y.2 = firstPerm x.1 ^ 3 * firstPerm y.1 ^ 18
    rw [← additive, ← monomials, secondPerm.injective.eq_iff]
  have claim := h K 3 6 3 18
  dsimp only at claim
  rw [card] at claim
  have w := (claim (by decide) (by decide) (by decide) (by decide)).mp iso
  exact (by decide : ¬ ∃ k : Fin 24, Nat.Coprime k.val 24 ∧
    3 ≡ k.val * 3 [MOD 24] ∧ 18 ≡ k.val * 6 [MOD 24]) w

