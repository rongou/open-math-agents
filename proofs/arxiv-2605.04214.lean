import OMAStatements.S_arxiv_2605_04214

namespace OMAProof2605

abbrev G (g : ℕ) := Multiplicative (ZMod (4*g+2))

lemma ord1 (g : ℕ) : orderOf (Multiplicative.ofAdd ((2*g+1 : ℕ) : ZMod (4*g+2))) = 2 := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by omega)]
  have : 4*g+2 = 2*(2*g+1) := by ring
  rw [this, Nat.gcd_mul_left_left]
  simp

lemma ord2 (g : ℕ) (hg : 1 ≤ g) : orderOf (Multiplicative.ofAdd ((2*g : ℕ) : ZMod (4*g+2))) = 2*g+1 := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by omega)]
  have : Nat.gcd (4*g+2) (2*g) = 2 := by
    have h1 : 4*g+2 = 2*g*2 + 2 := by ring
    rw [Nat.gcd_comm, h1, Nat.gcd_mul_left_add_right]
    rw [Nat.gcd_comm]; simp
  rw [this]; omega

lemma ord3 (g : ℕ) : orderOf (Multiplicative.ofAdd (1 : ZMod (4*g+2))) = 4*g+2 := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

def xs (g : ℕ) : Fin 3 → G g :=
  ![Multiplicative.ofAdd ((2*g+1 : ℕ) : ZMod (4*g+2)),
    Multiplicative.ofAdd ((2*g : ℕ) : ZMod (4*g+2)),
    Multiplicative.ofAdd (1 : ZMod (4*g+2))]

lemma xs_ord (g : ℕ) (hg : 1 ≤ g) (i : Fin 3) : 1 < orderOf (xs g i) := by
  fin_cases i
  · show 1 < orderOf (Multiplicative.ofAdd ((2*g+1 : ℕ) : ZMod (4*g+2)))
    rw [ord1]; omega
  · show 1 < orderOf (Multiplicative.ofAdd ((2*g : ℕ) : ZMod (4*g+2)))
    rw [ord2 g hg]; omega
  · show 1 < orderOf (Multiplicative.ofAdd (1 : ZMod (4*g+2)))
    rw [ord3]; omega

lemma xs_pow (g : ℕ) (k : ℕ) : xs g 2 ^ k = Multiplicative.ofAdd ((k : ℕ) : ZMod (4*g+2)) := by
  show Multiplicative.ofAdd (1 : ZMod (4*g+2)) ^ k = _
  rw [← ofAdd_nsmul, nsmul_one]

lemma xs_closure (g : ℕ) :
    Subgroup.closure (Set.range (xs g) ∪ Set.range (Fin.elim0 : Fin 0 → G g) ∪
      Set.range (Fin.elim0 : Fin 0 → G g)) = ⊤ := by
  rw [eq_top_iff]
  intro t _
  have h3 : xs g 2 ∈ Subgroup.closure (Set.range (xs g) ∪
      Set.range (Fin.elim0 : Fin 0 → G g) ∪ Set.range (Fin.elim0 : Fin 0 → G g)) :=
    Subgroup.subset_closure (Or.inl (Or.inl ⟨2, rfl⟩))
  have : t = xs g 2 ^ (Multiplicative.toAdd t).val := by
    rw [xs_pow, ZMod.natCast_zmod_val]; rfl
  rw [this]; exact Subgroup.pow_mem _ h3 _

lemma xs_rh (g : ℕ) (hg : 1 ≤ g) :
    2 * (g : ℚ) - 2 = ((4*g+2 : ℕ) : ℚ) *
        (2 * ((0:ℕ) : ℚ) - 2 + ∑ i : Fin 3, (1 - 1 / (orderOf (xs g i) : ℚ))) := by
  rw [Fin.sum_univ_three]
  have e0 : orderOf (xs g 0) = 2 := ord1 g
  have e1 : orderOf (xs g 1) = 2*g+1 := ord2 g hg
  have e2 : orderOf (xs g 2) = 4*g+2 := ord3 g
  rw [e0, e1, e2]
  push_cast
  field_simp
  ring

lemma conjL (g : ℕ) (t : ZMod (4*g+2)) :
    t = (1 : ZMod (4*g+2)) * Multiplicative.toAdd (xs g 2 ^ (-t).val) *
      Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod (4*g+2)))⁻¹) := by
  rw [xs_pow, toAdd_ofAdd, ZMod.natCast_zmod_val, toAdd_inv, toAdd_ofAdd]
  ring

lemma prodL0 (n : ℕ) [NeZero n] (o : One (Fin n)) (ho : o.one = 0) (l : List (Fin n)) :
    @List.prod _ Fin.instMul o l = o.one := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show a * @List.prod _ Fin.instMul o l = o.one
    rw [ih, ho]; exact Fin.mul_zero _

lemma prodL (n : ℕ) [NeZero n] (o : One (Fin n)) (ho : o.one = 0) (l l' : List (Fin n)) :
    @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul _ Fin.instMul)
      (@List.prod _ Fin.instMul o l) (@List.prod _ Fin.instMul o l') = o.one := by
  rw [prodL0 n o ho l', ho]; exact Fin.mul_zero _

abbrev grp (g : ℕ) : Group (Fin (4*g+2)) := (inferInstance : Group (G g))

lemma key (g n : ℕ) (hg : 1 ≤ g) (hn : n = 4*g+2) :
    ∃ group : Group (Fin n),
    letI : Group (Fin n) := group
    ∃ (h r : ℕ) (a b : Fin h → Fin n) (x : Fin r → Fin n),
      (∀ i, 1 < orderOf (x i)) ∧
      Subgroup.closure (Set.range x ∪ Set.range a ∪ Set.range b) = ⊤ ∧
      (List.ofFn x).prod *
        (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
      (∀ t : Fin n, t ≠ 1 → ∃ (i : Fin r) (y : Fin n) (k : ℕ),
        t = y * x i ^ k * y⁻¹) ∧
      2 * (g : ℚ) - 2 = (n : ℚ) *
        (2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (orderOf (x i) : ℚ))) := by
  subst hn
  refine ⟨grp g, 0, 3, Fin.elim0, Fin.elim0, xs g, xs_ord g hg, xs_closure g, ?_, ?_,
    xs_rh g hg⟩
  · exact prodL _ _ rfl _ _
  · intro t _
    refine ⟨2, (1 : ZMod (4*g+2)), (-(t : ZMod (4*g+2))).val, ?_⟩
    exact conjL g t

end OMAProof2605

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_04214.main) := by
  intro hinf
  obtain ⟨g, hg3, _, hg⟩ := hinf.nonempty
  have : 4*g+2 ≤ 4*g := hg.2 (OMAProof2605.key g (4*g+2) (by omega) rfl)
  omega
