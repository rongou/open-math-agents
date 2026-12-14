import OMAStatements.S_oeis_a266003

/-!
H1 asks for a smooth point on each fibre over each prime field. We lift
a tangent direction along with the point, and combine independent lifts
by the Chinese remainder theorem. Thus H1 excludes obstructions modulo
*any* positive integer. H2 is the remaining integral local-global problem,
restricted to targets with no nontrivial twelfth power divisor. The
weights (3,4,6) recover all the other targets.
-/

namespace OMA.R_oeis_a266003_R1

private lemma lift (p : ℕ) (m x y z u v w : ℤ)
    (h : x^4 - y^3 + z^2 ≡ m [ZMOD p])
    (t : 4*x^3*u - 3*y^2*v + 2*z*w ≡ 1 [ZMOD p]) (k : ℕ) :
    ∃ a b c : ℤ, a^4 - b^3 + c^2 ≡ m [ZMOD (p:ℤ)^(k+1)] ∧
      4*a^3*u - 3*b^2*v + 2*c*w ≡ 1 [ZMOD p] := by
  induction k with
  | zero => exact ⟨x,y,z,by simpa using h,t⟩
  | succ k ih =>
    obtain ⟨a,b,c,he,ht⟩ := ih
    obtain ⟨e,he⟩ := Int.modEq_iff_dvd.mp he
    obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp ht
    let q := (p:ℤ)^(k+1)
    let s := q * e
    have ds : (p:ℤ) ∣ s := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    refine ⟨a+s*u,b+s*v,c+s*w,?_,?_⟩
    · have hq : q = (p:ℤ) * (p:ℤ)^k := pow_succ' _ _
      let R := 6*a^2*u^2 + 4*a*s*u^3 + s^2*u^4 - 3*b*v^2 - s*v^3 + w^2
      rw [Int.modEq_iff_dvd,pow_succ]
      change q * (p:ℤ) ∣ _
      refine ⟨e*r - (p:ℤ)^k*e^2*R, ?_⟩
      change m - (a^4 - b^3 + c^2) = q * e at he
      have hs : s^2 = q * (p:ℤ) * (p:ℤ)^k * e^2 := by dsimp [s]; rw [hq]; ring
      calc
        _ = m - (a^4-b^3+c^2) - s*(4*a^3*u-3*b^2*v+2*c*w) - s^2*R := by dsimp [R]; ring
        _ = _ := by rw [he,hs]; dsimp [s]; linear_combination q*e*hr
    · have same (d f : ℤ) : d+s*f ≡ d [ZMOD p] := by
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd,add_sub_cancel_left]
        exact dvd_mul_of_dvd_left ds _
      exact Int.ModEq.trans
        (((((Int.ModEq.refl 4).mul ((same a u).pow 3)).mul (Int.ModEq.refl u)).sub
          (((Int.ModEq.refl 3).mul ((same b v).pow 2)).mul (Int.ModEq.refl v))).add
          (((Int.ModEq.refl 2).mul (same c w)).mul (Int.ModEq.refl w))) ht

private lemma crt {a b : ℕ} (co : a.Coprime b) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD a] ∧ z ≡ y [ZMOD b] := by
  obtain ⟨s,t,h⟩ := co.isCoprime
  refine ⟨x + s*a*(y-x),Int.ModEq.symm ?_,?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨s*(y-x),by ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨t*(y-x),by linear_combination (x-y)*h⟩

theorem allModuli (h1 : ∀ p : ℕ, p.Prime → ∀ m : ZMod p, ∃ x y z u v w : ZMod p,
    x^4 - y^3 + z^2 = m ∧ 4*x^3*u - 3*y^2*v + 2*z*w = 1) (m : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ x y z : ℤ, x^4 - y^3 + z^2 ≡ m [ZMOD n] := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => exact ⟨0,0,0,by simp [Int.modEq_iff_dvd]⟩
    | succ k =>
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨x,y,z,u,v,w,h,t⟩ := h1 p hp m
      obtain ⟨a,b,c,he,_⟩ := lift p m x.val y.val z.val u.val v.val w.val
        (by rw [← ZMod.intCast_eq_intCast_iff]; simpa using h)
        (by rw [← ZMod.intCast_eq_intCast_iff]; simpa using t) k
      exact ⟨a,b,c,by simpa using he⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨x,y,z,h⟩ := ia (by omega)
    obtain ⟨u,v,w,t⟩ := ib (by omega)
    obtain ⟨i,ix,iu⟩ := crt co x u
    obtain ⟨j,jy,jv⟩ := crt co y v
    obtain ⟨k,kz,kw⟩ := crt co z w
    refine ⟨i,j,k,?_⟩
    rw [Nat.cast_mul,Int.modEq_iff_dvd]
    apply co.isCoprime.mul_dvd
    · exact Int.modEq_iff_dvd.mp ((((ix.pow 4).sub (jy.pow 3)).add (kz.pow 2)).trans h)
    · exact Int.modEq_iff_dvd.mp ((((iu.pow 4).sub (jv.pow 3)).add (kw.pow 2)).trans t)

def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ m : ZMod p, ∃ x y z u v w : ZMod p,
    x^4 - y^3 + z^2 = m ∧ 4*x^3*u - 3*y^2*v + 2*z*w = 1

def H2 : Prop := ∀ m : ℤ, (∀ d : ℕ, 1 < d → ¬ (d : ℤ)^12 ∣ m) →
    (∀ n : ℕ, 0 < n → ∃ x y z : ℤ, x^4 - y^3 + z^2 ≡ m [ZMOD n]) →
    ∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266003.main := by
  intro h1 h2 m
  induction m using (measure Int.natAbs).wf.induction with
  | h m ih =>
    by_cases zero : m = 0
    · exact ⟨0,0,0,by simp [zero]⟩
    by_cases free : ∀ d : ℕ, 1 < d → ¬ (d:ℤ)^12 ∣ m
    · exact h2 m free (allModuli h1 m)
    push Not at free
    obtain ⟨d,hd,q,eq⟩ := free
    have smaller : q.natAbs < m.natAbs := by
      have hq : q ≠ 0 := by intro h; simp [eq,h] at zero
      rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hq) (one_lt_pow₀ hd (by decide))
    obtain ⟨x,y,z,e⟩ := ih q smaller
    refine ⟨d^3*x,d^4*y,d^6*z,?_⟩
    rw [eq,← e]
    push_cast
    ring

end OMA.R_oeis_a266003_R1
