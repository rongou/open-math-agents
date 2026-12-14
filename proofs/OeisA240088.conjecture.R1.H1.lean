import OMAReductions.R_OeisA240088_conjecture_R1

/-!
Original formal proof credit @luciusacarr. The norm form is closed under
multiplication. Apply that closure directly to the prime factorization.
Even prime powers are squares, and odd prime powers use the supplied
representation of their prime.
-/

private def Represented (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2

private theorem rep_one : Represented 1 := ⟨1, 0, by norm_num⟩

private theorem rep_mul {a b : ℕ} (ha : Represented a) (hb : Represented b) :
    Represented (a * b) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨z, w, rfl⟩ := hb
  refine ⟨x * z + 2 * y * w, ((x : ℤ) * w - (y : ℤ) * z).natAbs, ?_⟩
  have h : ((x : ℤ) ^ 2 + 2 * (y : ℤ) ^ 2) * ((z : ℤ) ^ 2 + 2 * (w : ℤ) ^ 2) =
      ((x : ℤ) * z + 2 * (y : ℤ) * w) ^ 2 + 2 * (((x : ℤ) * w - (y : ℤ) * z).natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]
    ring
  exact_mod_cast h

private theorem rep_pow {p : ℕ} (hp : Represented p) (e : ℕ) : Represented (p ^ e) := by
  induction e with
  | zero => simpa using rep_one
  | succ e ih => rw [pow_succ]; exact rep_mul ih hp

theorem OMA.solution : OMA.R_OeisA240088_conjecture_R1.H1 := by
  intro m hm hyp
  change Represented m
  rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  refine Finset.prod_induction _ Represented (fun _ _ => rep_mul) rep_one ?_
  intro p hp
  rcases Nat.even_or_odd (m.factorization p) with ⟨k, hk⟩ | hodd
  · rw [hk, ← two_mul, pow_mul']
    exact ⟨p ^ k, 0, by simp⟩
  · exact rep_pow (hyp p hp hodd) _
