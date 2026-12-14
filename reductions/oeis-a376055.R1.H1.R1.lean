import OMAReductions.R_oeis_a376055_R1

/-!
For a fixed odd coefficient, the entire prefix can be projected to residues. Every
enlargement by c! absorbs the floor division even if a gap fails to divide the
square. Computing a single denominator this way uses residues with polynomially
many bits in the index. The original denominators grow by repeated squaring.
-/

namespace OMA.R_oeis_a376055_R1_H1_R1

/-- Transport the floor update across one controlled loss of modular precision. -/
theorem update_mod {D d M L B t : ℕ} (ht : 0 < t)
    (hM : M = L * B) (hD : D % M = d) (h1 : t ∣ L*(2*d)) (h2 : t ∣ L*M) :
    (D + D^2/t) ≡ (d + d^2/t) [MOD B] := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  let j := D/M
  have E : D = d + M*j := by rw [← hD]; exact (Nat.mod_add_div D M).symm
  have S : D^2 = d^2 + t*(B*(a*j+b*j^2)) := by
    calc D^2 = d^2 + B*((L*(2*d))*j + (L*M)*j^2) := by
           conv_lhs => rw [E]
           rw [hM]
           ring
         _ = _ := by rw [ha,hb]; ring
  rw [S,Nat.add_mul_div_left _ _ ht]
  have base : D ≡ d [MOD B] := by
    apply Nat.ModEq.of_dvd (show B ∣ M from ⟨L, by rw [hM, Nat.mul_comm]⟩)
    exact (Nat.mod_modEq D M).symm.trans (hD ▸ Nat.ModEq.refl _)
  have tail : d^2/t + B*(a*j+b*j^2) ≡ d^2/t [MOD B] := by
    change (d^2/t + B*(a*j+b*j^2)) % B = _
    simp
  exact base.add tail

/-- The extra factor c! allows us to discard a whole gap after each division. -/
theorem project_eq (seed c : ℕ) (i m : ℕ) (bound : 2*i+33 ≤ c) :
    let gap (j d : ℕ) := (2*j+33)-d%(2*j+33)
    let D : ℕ → ℕ := Nat.rec seed fun j d => d+d^2/gap j d
    let P : ℕ → ℕ → ℕ := Nat.rec (fun m => seed%m) fun j prev m =>
      let d := prev (m*c.factorial)
      (d+d^2/gap j d)%m
    D i % m = P i m := by
  intro gap D P
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    let M := m*c.factorial
    let d := P i M
    have hc : 2*i+33 ≤ c := by omega
    have pos : 0 < 2*i+33 := by omega
    have hx : D i % M = d := ih M hc
    have he : D i ≡ d [MOD M] :=
      (Nat.mod_modEq _ _).symm.trans (hx ▸ Nat.ModEq.refl _)
    have hM : 2*i+33 ∣ M :=
      (Nat.dvd_factorial pos hc).trans (dvd_mul_left _ _)
    have hg : gap i (D i) = gap i d := by
      change (2*i+33)-(D i % (2*i+33)) = (2*i+33)-(d % (2*i+33))
      rw [show D i % (2*i+33) = d % (2*i+33) from he.of_dvd hM]
    have ht : 0 < gap i d := Nat.sub_pos_of_lt (Nat.mod_lt d pos)
    have hF : gap i d ∣ c.factorial :=
      Nat.dvd_factorial ht ((Nat.sub_le _ _).trans hc)
    change (D i + (D i)^2 / gap i (D i)) % m = (d+d^2/gap i d)%m
    rw [hg]
    exact update_mod ht (Nat.mul_comm m c.factorial) hx
      (hF.trans (dvd_mul_right _ _)) (hF.trans (dvd_mul_right _ _))

/-- Initial exact divisions, including composite coefficients. -/
def H1 : Prop :=
  let seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
  let c (i : ℕ) := 2*i+33
  let gap (i d : ℕ) := c i - d % c i
  let D : ℕ → ℕ := Nat.rec seed fun i d => d + d^2/gap i d
  ∀ n : ℕ, n < 5000 → gap n (D n) ∣ (D n)^2

/-- For the remaining prime coefficients, the only forbidden residue is a match
modulo the first power of two too large to divide the projected square. -/
def H2 : Prop :=
  let seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
  let c (i : ℕ) := 2*i+33
  let gap (i d : ℕ) := c i - d % c i
  let P (c : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun m => seed%m) fun i prev m =>
    let d := prev (m*c.factorial)
    (d+d^2/gap i d)%m
  ∀ n : ℕ, 5000 ≤ n → (c n).Prime →
    let d := P (c n) n (c n).factorial
    let v := d.factorization 2
    d ≠ 0 → 2^(2*v+1) ≤ c n → ¬ (d%(c n) ≡ c n [MOD 2^(2*v+1)])

theorem main : H1 → H2 → OMA.R_oeis_a376055_R1.H1 := by
  intro small tail n hp k hk
  let seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
  let coeff (i : ℕ) := 2*i+33
  let gap (i d : ℕ) := coeff i - d % coeff i
  let D : ℕ → ℕ := Nat.rec seed fun i d => d + d^2/gap i d
  let P (c : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun m => seed%m) fun i prev m =>
    let d := prev (m*c.factorial)
    (d+d^2/gap i d)%m
  change 2^k ∣ gap n (D n) at hk
  change 2^k ∣ (D n)^2
  by_cases hn : n < 5000
  · exact hk.trans (small n hn)
  let c := coeff n
  let d : ℕ := P c n c.factorial
  have cp : 0 < c := hp.pos
  have hw : D n % c.factorial = d := project_eq seed c n c.factorial (by rfl)
  have he : D n ≡ d [MOD c.factorial] :=
    (Nat.mod_modEq _ _).symm.trans (hw ▸ Nat.ModEq.refl _)
  have hres : D n % c = d%c := he.of_dvd (Nat.dvd_factorial cp (le_refl _))
  have hg : gap n (D n) = c - d%c := by change c-(_%c) = _; rw [hres]
  rw [hg] at hk
  have htpos : 0 < c-d%c := Nat.sub_pos_of_lt (Nat.mod_lt _ cp)
  have hkF : 2^k ∣ c.factorial :=
    hk.trans (Nat.dvd_factorial htpos (Nat.sub_le _ _))
  have hsame : (D n)^2 ≡ d^2 [MOD 2^k] := (he.of_dvd hkF).pow 2
  apply (hsame.dvd_iff (dvd_refl (2^k))).mpr
  rcases Nat.eq_zero_or_pos d with z | pos
  · simp [z]
  have hd : d ≠ 0 := pos.ne'
  by_contra nf
  have hv : ¬ k ≤ (d^2).factorization 2 := fun h =>
    nf ((Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero _ hd)).2 h)
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at hv
  let v := d.factorization 2
  have hkk : 2*v+1 ≤ k := by dsimp [v]; omega
  have htd : 2^(2*v+1) ∣ c-d%c := (Nat.pow_dvd_pow _ hkk).trans hk
  have htc : 2^(2*v+1) ≤ c := (Nat.le_of_dvd htpos htd).trans (Nat.sub_le _ _)
  exact tail n (by omega) hp hd htc ((Nat.modEq_iff_dvd' (Nat.mod_lt _ cp).le).mpr htd)

end OMA.R_oeis_a376055_R1_H1_R1
