import OMAReductions.R_mo_300832_R1_H2_R1

/-!
For Sun's question on MathOverflow 300832, replace the two free squares
by a sieve on the exponent lattice. An odd core congruent to 1 modulo 4
only needs tests through its square root. A larger obstructing prime would
leave a smaller sum of two squares congruent to 3 modulo 4.

The sieve cannot be implemented by a fixed finite set of exponent pairs.
The CRT construction below gives arbitrarily long intervals on which every
pair in any prescribed box fails, even with arbitrarily large starting point.
-/

namespace OMA.R_mo_300832_R1_H2_R1_H2_R1

theorem pass_sound {m : ℕ} (h : (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))) : ∃ a b : ℕ, m = a^2 + b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h3
  by_cases hs : p ≤ m.sqrt
  · exact h.2 p hp hs h3
  obtain ⟨pp,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨t,ht⟩ := hd
  have ht0 : t ≠ 0 := by rintro rfl; simp_all
  have hlt : t < p := by
    by_contra! hle
    exact hs (Nat.le_sqrt.mpr (ht.symm ▸ Nat.mul_le_mul_left p hle))
  have small : ∃ a b : ℕ, t = a^2 + b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq3
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) dq
    have ne := le.trans_lt hlt
    have qm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pq,ht.symm ▸ dvd_mul_of_dvd_right dq p,hm⟩
    have qs : q ≤ m.sqrt := Nat.le_sqrt.mpr
      (by rw [ht]; exact Nat.mul_le_mul ne.le le)
    have hv := h.2 q qm qs hq3
    have : Fact q.Prime := ⟨pq⟩
    have nd : ¬ q ∣ p := fun d => ne.ne ((Nat.prime_dvd_prime_iff_eq pq pp).mp d)
    rw [ht,padicValNat.mul pp.ne_zero ht0,padicValNat.eq_zero_of_not_dvd nd,zero_add] at hv
    exact hv
  obtain ⟨a,b,hab⟩ := small
  have bad := h.1
  rw [ht,hab,Nat.mul_mod,h3,Nat.add_mod,Nat.pow_mod,Nat.pow_mod b] at bad
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at bad

private theorem forbidden {p a b : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (h : a^2+b^2 ≡ p [MOD p^2]) : False := by
  have hd := (h.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr (dvd_refl p)
  have no : ¬ p^2 ∣ a^2+b^2 := by
    intro d
    have le := Nat.le_of_dvd hp.pos ((h.dvd_iff (dvd_refl _)).mp d)
    nlinarith [hp.one_lt]
  have hn : a^2+b^2 ≠ 0 := fun e => no (e.symm ▸ dvd_zero _)
  have : Fact p.Prime := ⟨hp⟩
  have ev := Nat.eq_sq_add_sq_iff.mp ⟨a,b,rfl⟩ p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩) hr
  have lo : 1 ≤ padicValNat p (a^2+b^2) := (padicValNat_dvd_iff_le hn).mp (by simpa)
  obtain ⟨k,hk⟩ := ev
  exact no ((padicValNat_dvd_iff_le hn).mpr (by omega))

/-- Obstruct any finite list of (position, shift) requests simultaneously. -/
theorem progression (F : Finset (ℕ × ℕ)) :
    ∃ M r : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ r [MOD M] →
      ∀ z ∈ F, ∀ a b : ℕ, n + z.1 ≠ a^2 + b^2 + z.2 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | @insert z F _ ih =>
    obtain ⟨M,r,hm,old⟩ := ih
    obtain ⟨p,hp,pp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (M + z.1)
      (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
    have co : M.Coprime (p^2) := Nat.Coprime.pow_right 2
      (pp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hm d; omega)).symm
    obtain ⟨s,h1,h2⟩ := Nat.chineseRemainder co r (p + z.2 - z.1)
    refine ⟨M*p^2,s,Nat.mul_pos hm (pow_pos pp.pos 2),?_⟩
    intro n hn w hw a b
    rcases Finset.mem_insert.mp hw with rfl | h
    · intro he
      have e := ((hn.of_dvd (dvd_mul_left _ _)).trans h2).add_right w.1
      rw [he,Nat.sub_add_cancel (by omega)] at e
      exact forbidden pp hr (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e)
    · exact old n ((hn.of_dvd (dvd_mul_right _ _)).trans h1) w h a b

theorem gaps (B L T : ℕ) :
    ∃ n > T, ∀ i ≤ L, ∀ c ≤ B, ∀ d ≤ B, ∀ a b : ℕ,
      n+i ≠ a^2+b^2+3^c+5^d := by
  let I := Finset.range (B+1)
  let S := (I ×ˢ I).image (fun cd => 3^cd.1 + 5^cd.2 : ℕ × ℕ → ℕ)
  obtain ⟨M,r,hM,h⟩ := progression (Finset.range (L+1) ×ˢ S)
  refine ⟨r + M*(T+1),by nlinarith,?_⟩
  intro i hi c hc d hd a b
  have he : r + M*(T+1) ≡ r [MOD M] := by simp [Nat.ModEq]
  rw [Nat.add_assoc (a^2+b^2)]
  exact h _ he (i,3^c+5^d) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨(c,d),by simp [I]; omega,rfl⟩⟩) a b

theorem pass_iff {m : ℕ} (hm : Odd m) :
    (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m)) ↔ ∃ a b : ℕ, m = a^2 + b^2 := by
  refine ⟨pass_sound, fun h => ⟨?_,fun p hp _ => Nat.eq_sq_add_sq_iff.mp h p hp⟩⟩
  obtain ⟨a,b,he⟩ := h
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  have e : m % 4 = (a^2 + b^2) % 4 := by rw [he]
  rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod b] at e
  obtain ⟨k,hk⟩ := hm
  interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at e <;> omega

/-- All factors of two can be removed before running the sieve. -/
theorem screen_iff (r : ℕ) :
    (r = 0 ∨ ∃ k m : ℕ, r = 2^k*m ∧ (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))) ↔ ∃ a b : ℕ, r = a^2+b^2 := by
  constructor
  · rintro (rfl | ⟨k,m,rfl,h⟩)
    · exact ⟨0,0,rfl⟩
    obtain ⟨a,b,he⟩ := pass_sound h
    induction k with
    | zero => exact ⟨a,b,by simpa⟩
    | succ k ih =>
      obtain ⟨u,v,huv⟩ := ih
      rw [pow_succ',mul_assoc]
      exact Nat.sq_add_sq_mul (show 2 = 1^2+1^2 from rfl) huv
  · intro h
    by_cases hz : r = 0
    · exact Or.inl hz
    obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_two_pow_mul_odd hz
    refine Or.inr ⟨k,m,e,(pass_iff hm).mpr (Nat.eq_sq_add_sq_iff.mpr ?_)⟩
    intro q hq h3
    obtain ⟨pq,dq,m0⟩ := Nat.mem_primeFactors.mp hq
    have qr : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pq,e.symm ▸ dvd_mul_of_dvd_right dq _,hz⟩
    have nd : ¬ q ∣ 2^k := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d)
      omega
    have ev := Nat.eq_sq_add_sq_iff.mp h q qr h3
    have : Fact q.Prime := ⟨pq⟩
    rw [e,padicValNat.mul (by positivity) m0,padicValNat.eq_zero_of_not_dvd nd,zero_add] at ev
    exact ev

/-- Odd inputs need no removal of powers of two. -/
def H1 : Prop := ∀ n : ℕ, 10150 < n → Odd n →
  ∃ c d : ℕ, 3^c+5^d < n ∧
    let m := n-(3^c+5^d)
    m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m)

/-- Even inputs may have zero remainder or any positive 2-adic order. -/
def H2 : Prop := ∀ n : ℕ, 10150 < n → Even n →
  ∃ c d : ℕ, n = 3^c+5^d ∨ ∃ k m : ℕ, 0 < k ∧ n = 2^k*m+3^c+5^d ∧ (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))

theorem main : H1 → H2 → OMA.R_mo_300832_R1_H2_R1.H2 := by
  intro ho he n hn
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨c,d,hcd⟩ := he n hn h
    rcases hcd with h0|⟨k,m,_,e,hm⟩
    · exact ⟨0,0,c,d,by simpa using h0⟩
    obtain ⟨a,b,hab⟩ := (screen_iff (2^k*m)).mp (Or.inr ⟨k,m,rfl,hm⟩)
    exact ⟨a,b,c,d,by rw [e,hab]⟩
  · obtain ⟨c,d,lt,ok⟩ := ho n hn h
    obtain ⟨a,b,hab⟩ := pass_sound ok
    exact ⟨a,b,c,d,by omega⟩

end OMA.R_mo_300832_R1_H2_R1_H2_R1
