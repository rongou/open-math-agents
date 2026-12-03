import OMAStatements.S_mo_140324

def altF : ℕ → ℚ := fun n => if Even n then 1 else 2

theorem Task.claim_fails : ¬ OMA.S_mo_140324.Claim := by
  intro h
  have hrec : ∃ r : LinearRecurrence ℚ, 0 < r.order ∧ r.IsSolution altF := by
    refine ⟨⟨2, fun i => if i = 0 then 1 else 0⟩, by norm_num, ?_⟩
    intro n
    simp [altF, Fin.sum_univ_two, Nat.even_add]
  have hnz : ∀ n : ℕ, altF n ≠ 0 := by
    intro n
    by_cases hn : Even n
    · simp [altF, hn]
    · simp [altF, hn]
  have hclosure : Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / altF n) ≤ (⊥ : Subring ℚ) := by
    rw [Subring.closure_le]
    rintro x ⟨n, rfl⟩
    dsimp only
    change (Nat.choose (2 * n) n : ℚ) / altF n ∈ (⊥ : Subring ℚ)
    rw [Subring.mem_bot]
    by_cases hn : Even n
    · refine ⟨(Nat.choose (2 * n) n : ℤ), ?_⟩
      simp [altF, hn]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      have hpos : 0 < n := hodd.pos
      have hdvd : 2 ∣ Nat.centralBinom n := Nat.two_dvd_centralBinom_of_one_le hpos
      dsimp [Nat.centralBinom] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ), ?_⟩
      have hkQ : (Nat.choose (2 * n) n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
      simp [altF, hn]
      rw [hkQ]
      ring
  have hS : Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / altF n) = (⊥ : Subring ℚ) :=
    le_antisymm hclosure bot_le
  have hfinbot : Algebra.FiniteType ℤ ↥(⊥ : Subring ℚ) := by
    apply Algebra.FiniteType.of_surjective (Algebra.ofId ℤ ↥(⊥ : Subring ℚ))
    intro x
    rcases Subring.mem_bot.mp x.property with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext
    simpa using hz
  have hfin : Algebra.FiniteType ℤ ↥(Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / altF n)) := by
    rw [hS]
    exact hfinbot
  obtain ⟨p, hsplit, heval⟩ := h altF hrec hnz hfin
  have hinj : Function.Injective (fun n : ℕ => ((2 * n : ℕ) : ℚ)) := by
    intro a b hab
    dsimp only at hab
    have hab' : (2 * a : ℕ) = 2 * b := by exact_mod_cast hab
    omega
  have hinf : Set.Infinite {x : ℚ | p.eval x = (Polynomial.C 1).eval x} := by
    apply Set.infinite_of_injective_forall_mem hinj
    intro n
    simp only [Polynomial.eval_C]
    have he := heval (2 * n)
    have hev : Even (2 * n) := even_two_mul n
    rw [altF, if_pos hev] at he
    exact he.symm
  have hpC : p = Polynomial.C 1 := Polynomial.eq_of_infinite_eval_eq p (Polynomial.C 1) hinf
  have he1 := heval 1
  have hodd1 : ¬ Even 1 := by decide
  rw [altF, if_neg hodd1] at he1
  rw [hpC, Polynomial.eval_C] at he1
  norm_num at he1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140324.main) := Task.claim_fails
