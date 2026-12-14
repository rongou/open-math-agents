import OMAReductions.R_oeis_a001171_R1
import Mathlib

/-!
Reduction `oeis-a001171.R1.H1.R1` of step `H1` of `oeis-a001171.R1`
(degree-two complex Wishart forcing recurrence).

1. Establishes a computable orbit-partition formula `card_cc_eq` equating the connected
   component count of `SimpleGraph.fromRel (fun a b => f a = b)` for any bijection
   `f : Fin n → Fin n` to `((Finset.univ).image (orb f)).card`.
2. Explicitly evaluates `U 2 = 2 * (X - 1)^3` (`2` permutations) and
   `U 3 = (X - 1)^2 + 5 * (X - 1)^4` (`6` permutations), proving `b 2 = -1` directly.
3. Reduces the coupled recurrence `(k + 3) * b (k + 1) = k * (k + 1) * b k - 4 * k * (-1)^(k+1) * k!`
   to two uncoupled, exact parity closed forms:
   * `H1`: `(m + 1) * b (2 * m) = -(2 * m)!` for `m ≥ 2` (`m = 1` proved!)
   * `H2`: `(m + 1) * b (2 * m + 1) = 2 * m * (2 * m)!` for `m ≥ 1`.
-/

namespace OMA.R_oeis_a001171_R1_H1_R1

open scoped BigOperators

/-- Even-index closed form: `(m + 1) * b (2 * m) = -(2 * m)!` for all `m ≥ 2`. -/
def H1 : Prop :=
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  let b (k : ℕ) : ℚ := ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
    U k - U (k + 1)).coeff 2
  ∀ m : ℕ, 2 ≤ m → ((m : ℚ) + 1) * b (2 * m) = -(Nat.factorial (2 * m) : ℚ)

/-- Odd-index closed form: `(m + 1) * b (2 * m + 1) = 2 * m * (2 * m)!` for all `m ≥ 1`. -/
def H2 : Prop :=
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  let b (k : ℕ) : ℚ := ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
    U k - U (k + 1)).coeff 2
  ∀ m : ℕ, 1 ≤ m → ((m : ℚ) + 1) * b (2 * m + 1) = 2 * (m : ℚ) * (Nat.factorial (2 * m) : ℚ)

section Helpers

private def orb {n : ℕ} (f : Fin n → Fin n) (x : Fin n) : Finset (Fin n) :=
  (Finset.range n).image (fun t => (f^[t]) x)

private lemma iter_period {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (x : Fin n) : ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ (f^[t]) x = x := by
  have hinj : ¬ Function.Injective (fun t : Fin (n + 1) => (f^[t.val]) x) := by
    intro h
    have hle := Fintype.card_le_of_injective _ h
    simp only [Fintype.card_fin] at hle
    omega
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨a, b, hab, hne⟩ := hinj
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    apply hf.iterate a.val
    rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
    exact hab.symm
  · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
    apply hf.iterate b.val
    rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]
    exact hab

private lemma mem_orb_iterate {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (x : Fin n) (k : ℕ) : (f^[k]) x ∈ orb f x := by
  obtain ⟨t, ht0, htn, htx⟩ := iter_period f hf x
  have hdiv : ∀ q r : ℕ, (f^[q * t + r]) x = (f^[r]) x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * t + r = (q * t + r) + t by ring, Function.iterate_add_apply, htx, ih]
  have hk := Nat.div_add_mod k t
  rw [← hk, mul_comm, hdiv (k / t) (k % t)]
  exact Finset.mem_image.mpr ⟨k % t, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k ht0) htn), rfl⟩

private lemma orb_subset_of_mem {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    {a b : Fin n} (hb : b ∈ orb f a) : orb f b ⊆ orb f a := by
  intro c hc
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
  rw [← Function.iterate_add_apply]
  exact mem_orb_iterate f hf a (s + t)

private lemma mem_orb_of_eq {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    {a b : Fin n} (hab : f a = b) : a ∈ orb f b := by
  obtain ⟨t, ht0, _, hta⟩ := iter_period f hf a
  have h1 : (f^[t - 1]) b = a := by
    rw [← hab, ← Function.iterate_succ_apply f (t - 1), show (t - 1).succ = t by omega, hta]
  rw [← h1]
  exact mem_orb_iterate f hf b (t - 1)

private lemma orb_eq_of_adj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    {a b : Fin n} (hadj : (SimpleGraph.fromRel (fun u v => f u = v)).Adj a b) :
    orb f a = orb f b := by
  rcases hadj.2 with hab | hba
  · apply Finset.Subset.antisymm
    · exact orb_subset_of_mem f hf (mem_orb_of_eq f hf hab)
    · have hb : b ∈ orb f a := by rw [← hab]; simpa using mem_orb_iterate f hf a 1
      exact orb_subset_of_mem f hf hb
  · apply Finset.Subset.antisymm
    · have ha : a ∈ orb f b := by rw [← hba]; simpa using mem_orb_iterate f hf b 1
      exact orb_subset_of_mem f hf ha
    · exact orb_subset_of_mem f hf (mem_orb_of_eq f hf hba)

private lemma orb_eq_of_reachable {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    {a b : Fin n} (h : (SimpleGraph.fromRel (fun u v => f u = v)).Reachable a b) :
    orb f a = orb f b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (orb_eq_of_adj f hf hadj).trans ih

private lemma reachable_of_orb_eq {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    {a b : Fin n} (heq : orb f a = orb f b) :
    (SimpleGraph.fromRel (fun u v => f u = v)).Reachable a b := by
  have hb : b ∈ orb f a := by
    rw [heq]
    simpa using mem_orb_iterate f hf b 0
  obtain ⟨t, -, htb⟩ := Finset.mem_image.mp hb
  rw [← htb]
  clear heq hb htb
  induction t with
  | zero => exact SimpleGraph.Reachable.refl a
  | succ t ih =>
    apply SimpleGraph.Reachable.trans ih
    rw [Function.iterate_succ_apply']
    by_cases hfix : (f^[t]) a = f ((f^[t]) a)
    · exact hfix ▸ SimpleGraph.Reachable.refl ((f^[t]) a)
    · exact SimpleGraph.Adj.reachable ⟨hfix, Or.inl rfl⟩

private lemma card_cc_eq {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Nat.card (SimpleGraph.fromRel (fun u v => f u = v)).ConnectedComponent =
      ((Finset.univ : Finset (Fin n)).image (orb f)).card := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun u v => f u = v)
  let S : Finset (Finset (Fin n)) := Finset.univ.image (orb f)
  have e : SimpleGraph.ConnectedComponent G ≃ S :=
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun x => ⟨orb f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        (fun _ _ p _ => Subtype.ext (orb_eq_of_reachable f hf p.reachable))
      invFun := fun s => SimpleGraph.connectedComponentMk G
        (Classical.choose (Finset.mem_image.mp s.2))
      left_inv := by
        rintro ⟨x⟩
        change SimpleGraph.connectedComponentMk G
          (Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem (orb f) (Finset.mem_univ x)))) =
          SimpleGraph.connectedComponentMk G x
        have hspec := (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem (orb f) (Finset.mem_univ x)))).2
        exact SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_orb_eq f hf hspec)
      right_inv := fun s => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma shift_inj {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n => (⟨((p i).val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ : Fin n)) := by
  intro i j hij
  have hval : ((p i).val + 1) % n = ((p j).val + 1) % n := congrArg Fin.val hij
  have hi := (p i).isLt
  have hj := (p j).isLt
  have hpi : (p i).val = (p j).val := by
    by_cases h1 : (p i).val + 1 < n <;> by_cases h2 : (p j).val + 1 < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · have h2eq : (p j).val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt h1, h2eq, Nat.mod_self] at hval; omega
    · have h1eq : (p i).val + 1 = n := by omega
      rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
    · omega
  exact p.injective (Fin.ext hpi)

private lemma perm_fin_succ_cc {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Nat.card (SimpleGraph.fromRel (fun i j : Fin n => j.val = ((p i).val + 1) % n)).ConnectedComponent =
      ((Finset.univ : Finset (Fin n)).image
        (orb (fun i : Fin n => ⟨((p i).val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩))).card := by
  let g : Fin n → Fin n := fun i => ⟨((p i).val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  have hrel : (fun i j : Fin n => j.val = ((p i).val + 1) % n) = (fun i j : Fin n => g i = j) := by
    funext i j
    exact propext ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  rw [hrel]
  exact card_cc_eq g (shift_inj p)

private lemma u2_eq :
    (∑ p : Equiv.Perm (Fin 2),
      (Polynomial.X - 1 : Polynomial ℚ) ^
        (Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p i = j)).ConnectedComponent +
         Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 =>
           j.val = ((p i).val + 1) % 2)).ConnectedComponent)) =
      2 * (Polynomial.X - 1) ^ 3 := by
  let p0 : Equiv.Perm (Fin 2) := 1
  let p1 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : p0 ≠ p1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
    revert this; decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {p0, p1} := by
    apply Eq.symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [huniv, Finset.sum_pair hne]
  have h0a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p0 i = j)).ConnectedComponent = 2 := by
    rw [card_cc_eq p0 p0.injective]; decide
  have h0b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => j.val = ((p0 i).val + 1) % 2)).ConnectedComponent = 1 := by
    rw [perm_fin_succ_cc p0]; decide
  have h1a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p1 i = j)).ConnectedComponent = 1 := by
    rw [card_cc_eq p1 p1.injective]; decide
  have h1b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => j.val = ((p1 i).val + 1) % 2)).ConnectedComponent = 2 := by
    rw [perm_fin_succ_cc p1]; decide
  rw [h0a, h0b, h1a, h1b]
  ring

private lemma u3_eq :
    (∑ p : Equiv.Perm (Fin 3),
      (Polynomial.X - 1 : Polynomial ℚ) ^
        (Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => p i = j)).ConnectedComponent +
         Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 =>
           j.val = ((p i).val + 1) % 3)).ConnectedComponent)) =
      (Polynomial.X - 1) ^ 2 + 5 * (Polynomial.X - 1) ^ 4 := by
  let q0 : Equiv.Perm (Fin 3) := 1
  let q1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let q2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let q3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let q4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let q5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let L : List (Equiv.Perm (Fin 3)) := [q0, q1, q2, q3, q4, q5]
  have hnodup : L.Nodup := by
    have hinj : (L.map (fun p : Equiv.Perm (Fin 3) => (p 0, p 1, p 2))).Nodup := by decide
    exact List.Nodup.of_map _ hinj
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = L.toFinset := by
    apply Eq.symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [huniv, List.sum_toFinset _ hnodup]
  have c0a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q0 i = j)).ConnectedComponent = 3 := by
    rw [card_cc_eq q0 q0.injective]; decide
  have c0b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q0 i).val + 1) % 3)).ConnectedComponent = 1 := by
    rw [perm_fin_succ_cc q0]; decide
  have c1a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q1 i = j)).ConnectedComponent = 2 := by
    rw [card_cc_eq q1 q1.injective]; decide
  have c1b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q1 i).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [perm_fin_succ_cc q1]; decide
  have c2a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q2 i = j)).ConnectedComponent = 2 := by
    rw [card_cc_eq q2 q2.injective]; decide
  have c2b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q2 i).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [perm_fin_succ_cc q2]; decide
  have c3a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q3 i = j)).ConnectedComponent = 2 := by
    rw [card_cc_eq q3 q3.injective]; decide
  have c3b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q3 i).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [perm_fin_succ_cc q3]; decide
  have c4a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q4 i = j)).ConnectedComponent = 1 := by
    rw [card_cc_eq q4 q4.injective]; decide
  have c4b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q4 i).val + 1) % 3)).ConnectedComponent = 1 := by
    rw [perm_fin_succ_cc q4]; decide
  have c5a : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => q5 i = j)).ConnectedComponent = 1 := by
    rw [card_cc_eq q5 q5.injective]; decide
  have c5b : Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => j.val = ((q5 i).val + 1) % 3)).ConnectedComponent = 3 := by
    rw [perm_fin_succ_cc q5]; decide
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [c0a, c0b, c1a, c1b, c2a, c2b, c3a, c3b, c4a, c4b, c5a, c5b]
  ring

private lemma b2_eq :
    ((2 * Polynomial.X - Polynomial.C ((2 : ℚ) + 1)) *
      (∑ p : Equiv.Perm (Fin 2),
        (Polynomial.X - 1 : Polynomial ℚ) ^
          (Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p i = j)).ConnectedComponent +
           Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 =>
             j.val = ((p i).val + 1) % 2)).ConnectedComponent)) -
      (∑ p : Equiv.Perm (Fin 3),
        (Polynomial.X - 1 : Polynomial ℚ) ^
          (Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => p i = j)).ConnectedComponent +
           Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 =>
             j.val = ((p i).val + 1) % 3)).ConnectedComponent))).coeff 2 = -1 := by
  rw [u2_eq, u3_eq]
  have hid : (2 * Polynomial.X - Polynomial.C ((2 : ℚ) + 1)) * (2 * (Polynomial.X - 1) ^ 3) -
      ((Polynomial.X - 1) ^ 2 + 5 * (Polynomial.X - 1) ^ 4) =
      -(Polynomial.X ^ 4) + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
    rw [show Polynomial.C ((2 : ℚ) + 1) = (3 : Polynomial ℚ) by
      rw [show (2 : ℚ) + 1 = 3 by norm_num]; exact map_ofNat Polynomial.C 3]
    ring
  rw [hid]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
    Polynomial.coeff_X_pow]
  norm_num

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a001171_R1.H1 := by
  intro h1 h2 k hk
  let U : ℕ → Polynomial ℚ := fun n => ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  let b : ℕ → ℚ := fun j => ((2 * Polynomial.X - Polynomial.C ((j : ℚ) + 1)) *
    U j - U (j + 1)).coeff 2
  change ((k : ℚ) + 3) * b (k + 1) =
    (k : ℚ) * ((k : ℚ) + 1) * b k - 4 * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) * (Nat.factorial k : ℚ))
  have heven : ∀ m : ℕ, 1 ≤ m → ((m : ℚ) + 1) * b (2 * m) = -(Nat.factorial (2 * m) : ℚ) := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · change ((1 : ℚ) + 1) * b 2 = -(Nat.factorial 2 : ℚ)
      have hb2 : b 2 = -1 := by
        dsimp only [b, U]
        exact b2_eq
      rw [hb2]
      norm_num
    · exact h1 m hm2
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_eq : k = 2 * m := by omega
    subst hm_eq
    have hm1 : 1 ≤ m := by omega
    have hbm := heven m hm1
    have hbm1 := h2 m hm1
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hden : (m : ℚ) + 1 ≠ 0 := by positivity
    have hbm' : b (2 * m) = -(Nat.factorial (2 * m) : ℚ) / ((m : ℚ) + 1) := by
      field_simp [hden]
      linarith
    have hbm1' : b (2 * m + 1) = 2 * (m : ℚ) * (Nat.factorial (2 * m) : ℚ) / ((m : ℚ) + 1) := by
      field_simp [hden]
      linarith
    rw [hbm', hbm1', hpow]
    push_cast
    field_simp [hden]
    ring
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have hbm1 := heven (m + 1) (by omega)
    have hbm := h2 m hm1
    have hpow : (-1 : ℚ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have hden1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hden2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hfac1 : (Nat.factorial (2 * m + 1) : ℚ) =
        (2 * (m : ℚ) + 1) * (Nat.factorial (2 * m) : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : (Nat.factorial (2 * (m + 1)) : ℚ) =
        (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * (Nat.factorial (2 * m) : ℚ) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hbm' : b (2 * m + 1) = 2 * (m : ℚ) * (Nat.factorial (2 * m) : ℚ) / ((m : ℚ) + 1) := by
      field_simp [hden1]
      linarith
    have hbm1' : b (2 * m + 1 + 1) = -(Nat.factorial (2 * (m + 1)) : ℚ) / ((m : ℚ) + 2) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      have : (((m + 1 : ℕ) : ℚ) + 1) * b (2 * (m + 1)) = -(Nat.factorial (2 * (m + 1)) : ℚ) := hbm1
      push_cast at this
      field_simp [hden2]
      linarith
    rw [hbm', hbm1', hpow, hfac1, hfac2]
    push_cast
    field_simp [hden1, hden2]
    ring

end OMA.R_oeis_a001171_R1_H1_R1
