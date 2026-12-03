import OMAStatements.S_oeis_a283619

/-!
A smaller coefficient for base seven is 31787361191034. A period-24 cover
rules out every positive signed-power candidate. The opposite sign is
settled by explicit divisors through exponent 15 and the size bound after.
-/

namespace A283619
open OMA.S_oeis_a283619

private theorem composite_of_dvd {x q : ℕ} (hq : 1 < q) (hqx : q < x) (hd : q ∣ x) :
    ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

private theorem cover_plus {b k M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (rows : List (ℕ × ℕ × ℕ))
    (valid : rows.all (fun (m,r,q) =>
      decide (m ∣ M ∧ b ^ m % q = 1 % q ∧ q ∣ k + b ^ r ∧ 1 < q ∧ q < k + b ^ r)) = true)
    (cover : (List.range M).all (fun e => rows.any (fun (m,r,_) => e % m == r)) = true)
    (e : ℕ) : ¬ (k + b ^ e).Prime := by
  have hex := List.all_eq_true.mp cover (e % M) (List.mem_range.mpr (Nat.mod_lt _ hM))
  obtain ⟨⟨m,r,q⟩, hrow, hr⟩ := List.any_eq_true.mp hex
  have hvalid := List.all_eq_true.mp valid (m,r,q) hrow
  simp only [beq_iff_eq] at hr
  obtain ⟨hm, hpow, hdvd, hq, hlt⟩ := of_decide_eq_true hvalid
  have he : e % m = r := (Nat.mod_mod_of_dvd e hm).symm.trans hr
  have hpow1 : b ^ m ≡ 1 [MOD q] := hpow
  have hbase : b ^ e ≡ b ^ r [MOD q] := by
    calc
      b ^ e = b ^ r * (b ^ m) ^ (e / m) := by
        rw [← pow_mul, ← pow_add, ← he, Nat.mod_add_div]
      _ ≡ b ^ r * 1 ^ (e / m) [MOD q] := (hpow1.pow _).mul_left _
      _ = b ^ r := by simp
  have hd : q ∣ k + b ^ e :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.rfl.add hbase).trans
      (Nat.modEq_zero_iff_dvd.mpr hdvd))
  have hrle : r ≤ e := he ▸ Nat.mod_le e m
  have hle : b ^ r ≤ b ^ e := Nat.pow_le_pow_right (by omega) hrle
  exact composite_of_dvd hq (by omega) hd

private theorem cover_minus {b k : ℕ} (hb : 2 ≤ b) (divisors : List ℕ)
    (tail : k ≤ b ^ divisors.length + 1)
    (valid : (List.range divisors.length).all (fun e =>
      decide (1 < divisors[e]! ∧ divisors[e]! < k - b ^ e ∧ divisors[e]! ∣ k - b ^ e)) = true)
    (e : ℕ) : ¬ (k - b ^ e).Prime := by
  by_cases he : e < divisors.length
  · obtain ⟨hq,hlt,hd⟩ := of_decide_eq_true (List.all_eq_true.mp valid e (List.mem_range.mpr he))
    exact composite_of_dvd hq hlt hd
  · have hl : b ^ divisors.length ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    intro hp
    have := hp.two_le
    omega

private theorem member_of_cert {b k : ℕ} (hk : 0 < k)
    (hc : k.Coprime b) (hd : (k^2-1).Coprime (b-1))
    (hp : ∀ e, ¬ (k + b ^ e).Prime) (hm : ∀ e, ¬ (k - b ^ e).Prime) :
    k ∈ candidates b := by
  refine ⟨hk,hc,hd,?_⟩
  rintro ⟨p,e,hprime, h | h⟩
  · have he : k - b ^ e = p := by omega
    exact hm e (he ▸ hprime)
  · exact hp e (h ▸ hprime)

private theorem counterexample : 31787361191034 ∈ candidates 7 := by
  apply member_of_cert (by decide) (by decide) (by decide)
  · exact cover_plus (b := 7) (k := 31787361191034) (M := 24) (by decide) (by decide)
      [(4, 0, 5), (12, 1, 181), (3, 2, 19), (6, 3, 43), (24, 6, 193), (12, 7, 13), (8, 2, 1201), (24, 22, 409)] (by decide) (by decide)
  · exact cover_minus (b := 7) (k := 31787361191034) (by decide)
      [7, 13, 5, 17, 53, 67, 5, 181, 11, 33937, 5, 30469, 43, 13, 5, 8951] (by decide) (by decide)

theorem contradiction (h : type_of% @OMA.S_oeis_a283619.main) : False := by
  have hh := h ⟨5, by decide⟩
  change IsLeast (candidates 7) 40743218950116 at hh
  have hle := hh.2 counterexample
  omega

end A283619

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283619.main) := A283619.contradiction
