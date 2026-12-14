import OMAStatements.S_oeis_a344620

/-!
# Small quadratic-residue Pythagorean triples

Zhi-Wei Sun proposed OEIS A344620, and @coleman415 registered its Lean
statement. Sun's conjecture asks for an integer a with a^2+1<p and three
nonzero quadratic residues, 2a, a^2-1 and a^2+1. This reduction proves
two results about the parameter.

For every prime p>828, there is an admissible parameter modulo p of the
form c/d, with 0<d<c<=275. The finite table of 55 pairs factors the three
homogeneous coordinates 2cd, c^2-d^2 and c^2+d^2 into squares and small
primes. A checked decision tree verifies that some row works for every
assignment of quadratic signs. Its verification uses elementary Boolean
case distinctions in the kernel. Li and Wang treat unrestricted counts
using Jacobi sums (doi:10.1142/S1793042126500247).

For every B there is also a full arithmetic progression of primes whose
least successful integer parameter is greater than B. Every sufficiently
large prime in that progression has an explicit larger successful integer
parameter in common. The construction uses distinct congruences to
block the small parameters and certify the larger one. Project contributor
@i-kacba previously found a modulo-3 obstruction to a fixed sign cover.
Here quadratic reciprocity realizes the obstruction on actual primes with
solutions. The nearby reduction R1 tests two short character sums.

The remaining steps concern the relaxed interval a^2+1<4p and descent
from its outer band. The full small-integer conjecture remains open.
-/

namespace OMA.SmallResidueTriples
open OMA.S_oeis_a344620

private def works (p a : ℕ) := 0 < a ∧ IsSmallResidue p (2*a) ∧
    IsSmallResidue p (a^2-1) ∧ IsSmallResidue p (a^2+1)

theorem square_of_one {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < p)
    (sg : jacobiSym r p = 1) : IsSmallResidue p r := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (r:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr hlt
  rw [← jacobiSym.legendreSym.to_jacobiSym] at sg
  exact ⟨hr,hlt,(legendreSym.eq_one_iff' p nz).mp sg⟩

theorem fails_of_minus_one {p r : ℕ} (hp : p.Prime) (sg : jacobiSym r p = -1) :
    ¬IsSmallResidue p r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at sg
  exact fun h => (legendreSym.eq_neg_one_iff' p).mp sg h.2.2

theorem mod_one_symbol {p r : ℕ} (eq : p ≡ 1 [MOD r]) : jacobiSym p r = 1 := by
  have he : (p:ℤ) ≡ 1 [ZMOD (r:ℤ)] := by exact_mod_cast eq
  exact (jacobiSym.mod_left' he).trans (jacobiSym.one_left _)

theorem negative_progression_symbol {p r : ℕ} (p4 : p%4=3) (ro : Odd r)
    (eq : (p:ℤ) ≡ -1 [ZMOD (r:ℤ)]) : jacobiSym r p = 1 := by
  have rev : jacobiSym p r = ZMod.χ₄ r := (jacobiSym.mod_left' eq).trans (jacobiSym.at_neg_one ro)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ro) with r1 | r3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four r1 (Nat.odd_iff.mpr (by omega)),rev,ZMod.χ₄_nat_one_mod_four r1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four r3 p4,rev,ZMod.χ₄_nat_three_mod_four r3]
    norm_num

theorem two_negative {p : ℕ} (p8 : p%8=3) : jacobiSym 2 p = -1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,p8]
  decide

theorem misses_initial_range {B p : ℕ} (hp : p.Prime) (p8 : p%8=3)
    (conditions : ∀ r : ℕ, Odd r → r ≤ B^2+1 → p ≡ 1 [MOD r]) :
    ∀ a : ℕ, a ≤ B → ¬works p a := by
  intro a ha hit
  obtain ⟨apos,_,hm,hp'⟩ := hit
  have p4 : p%4=3 := by omega
  have square_bound := Nat.pow_le_pow_left ha 2
  rcases Nat.even_or_odd a with ⟨j,hj⟩ | ⟨j,hj⟩
  · have a2 : a^2 = 4*j^2 := by rw [hj]; ring
    have jpos : 0 < j := by omega
    have pos : 0 < j^2 := by positivity
    have r3 : (a^2-1)%4=3 := by omega
    have ro : Odd (a^2-1) := Nat.odd_iff.mpr (by omega)
    have rev := mod_one_symbol (conditions _ ro (by omega))
    apply fails_of_minus_one hp _ hm
    rw [jacobiSym.quadratic_reciprocity_three_mod_four r3 p4,rev]
  · have ev : Even (j*(j+1)) := Nat.even_mul_succ_self _
    obtain ⟨t,ht⟩ := ev
    have a2 : a^2=8*t+1 := by rw [hj]; nlinarith
    let r := 4*t+1
    have r1 : r%4=1 := by dsimp [r]; omega
    have ro : Odd r := Nat.odd_iff.mpr (by omega)
    have rev := mod_one_symbol (conditions r ro (by dsimp [r]; omega))
    have rpos : jacobiSym r p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four r1 (Nat.odd_iff.mpr (by omega)),rev]
    have eq : a^2+1=2*r := by dsimp [r]; omega
    apply fails_of_minus_one hp _ hp'
    rw [eq,Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,two_negative p8,rpos,mul_one]

end OMA.SmallResidueTriples

namespace OMA.SmallResidueTriples

private def oddProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProduct n*(2*n+1)

theorem product_odd (n : ℕ) : Odd (oddProduct n) := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.mul ⟨n,rfl⟩

theorem product_contains {n j : ℕ} (hj : j < n) : 2*j+1 ∣ oddProduct n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with rfl | lt
    · exact dvd_mul_left _ _
    · exact (ih lt).trans (dvd_mul_right _ _)

theorem available_modulus (B : ℕ) : ∃ M : ℕ, Odd M ∧
    ∀ r : ℕ, Odd r → r ≤ B^2+1 → r ∣ M := by
  refine ⟨oddProduct (B^2+2),product_odd _,?_⟩
  intro r ro hb
  obtain ⟨j,rfl⟩ := ro
  exact product_contains (by omega)

theorem join_classes {m n x y : ℕ} (co : m.Coprime n) (cx : x.Coprime m) (cy : y.Coprime n) :
    ∃ z : ℕ, z.Coprime (m*n) ∧ z ≡ x [MOD m] ∧ z ≡ y [MOD n] := by
  let z := Nat.chineseRemainder co x y
  obtain ⟨l,r⟩ := z.property
  have c1 : Nat.Coprime z.val m := l.gcd_eq.trans cx
  have c2 : Nat.Coprime z.val n := r.gcd_eq.trans cy
  exact ⟨z.val,c1.mul_right c2,l,r⟩

theorem combine_prime_classes {M Q : ℕ} (om : Odd M) (oq : Odd Q) (cop : M.Coprime Q) :
    ∃ z : ℕ, z.Coprime (8*M*Q) ∧ ∀ p : ℕ, p ≡ z [MOD 8*M*Q] →
      p%8=3 ∧ p ≡ 1 [MOD M] ∧ Q ∣ p+1 := by
  have c8m : Nat.Coprime 8 M := om.coprime_two_left.pow_left 3
  have c8q : Nat.Coprime 8 Q := oq.coprime_two_left.pow_left 3
  obtain ⟨y,cy,y8,yM⟩ := join_classes c8m (by decide : Nat.Coprime 3 8) (Nat.coprime_one_left _)
  have qp : 0 < Q := Odd.pos oq
  have qm : Nat.Coprime (Q-1) Q := (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  obtain ⟨z,cz,zy,zQ⟩ := join_classes (c8q.mul_left cop) cy qm
  refine ⟨z,cz,?_⟩
  intro p h
  have w := (h.of_dvd (dvd_mul_right _ _)).trans zy
  have a := (w.of_dvd (dvd_mul_right _ _)).trans y8
  have b := (w.of_dvd (dvd_mul_left _ _)).trans yM
  have c := ((h.of_dvd (dvd_mul_left _ _)).trans zQ).add_right 1
  have e : Q-1+1=Q := by omega
  rw [e] at c
  exact ⟨a,b,Nat.modEq_zero_iff_dvd.mp (c.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))⟩

theorem large_parameter_modulus {M : ℕ} (om : Odd M) :
    let a := 2*M^2
    let Q := (a^2-1)*(a^2+1)
    Odd Q ∧ M.Coprime Q := by
  dsimp only
  let a := 2*M^2
  change Odd ((a^2-1)*(a^2+1)) ∧ M.Coprime ((a^2-1)*(a^2+1))
  have mpos := Odd.pos om
  have sb : 0 < M^2 := pow_pos mpos _
  have ap : 1 < a := by dsimp [a]; omega
  have au : a^2=4*(M^2)^2 := by dsimp [a]; ring
  have ss : 0 < (M^2)^2 := pow_pos sb _
  have d : M ∣ a^2 := ⟨4*M^3,by dsimp [a]; ring⟩
  have minus : (a^2-1).Coprime (a^2) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have plus : (a^2+1).Coprime (a^2) := (Nat.coprime_self_add_left).mpr (Nat.coprime_one_left _)
  exact ⟨(Nat.odd_iff.mpr (by omega : (a^2-1)%2=1)).mul
    (Nat.odd_iff.mpr (by omega : (a^2+1)%2=1)),
    (minus.symm.of_dvd_left d).mul_right (plus.symm.of_dvd_left d)⟩

end OMA.SmallResidueTriples

namespace OMA.SmallResidueTriples
open OMA.S_oeis_a344620

theorem integer_negative_congruence {p Q r : ℕ} (hr : r ∣ Q) (hd : Q ∣ p+1) :
    (p:ℤ) ≡ -1 [ZMOD (r:ℤ)] := by
  obtain ⟨t,ht⟩ := hr.trans hd
  have e : (p:ℤ)+1=(r:ℤ)*t := by exact_mod_cast ht
  exact Int.modEq_iff_dvd.mpr ⟨-(t:ℤ),by linarith⟩

theorem successful_large_parameter {p M : ℕ} (om : Odd M) (hp : p.Prime)
    (p8 : p%8=3) (bound : (2*M^2)^2+1 < p)
    (c : (((2*M^2)^2-1)*((2*M^2)^2+1)) ∣ p+1) : works p (2*M^2) := by
  let a := 2*M^2
  change works p a
  change a^2+1 < p at bound
  change (a^2-1)*(a^2+1) ∣ p+1 at c
  have tpos : 0 < M^2 := pow_pos (Odd.pos om) _
  have ap : 1 < a := by dsimp [a]; omega
  have eq : a^2=4*(M^2)^2 := by dsimp [a]; ring
  have sp : 0 < (M^2)^2 := pow_pos tpos _
  have p4 : p%4=3 := by omega
  have minor : jacobiSym (a^2-1 : ℕ) p=1 := negative_progression_symbol p4
    (Nat.odd_iff.mpr (by omega)) (integer_negative_congruence (dvd_mul_right _ _) c)
  have major : jacobiSym (a^2+1 : ℕ) p=1 := negative_progression_symbol p4
    (Nat.odd_iff.mpr (by omega)) (integer_negative_congruence (dvd_mul_left _ _) c)
  have res : IsSquare ((2*a:ℕ):ZMod p) := by
    have id : 2*a=(2*M)^2 := by dsimp [a]; ring
    rw [id,Nat.cast_pow]; exact IsSquare.sq _
  exact ⟨by omega,⟨by omega,by nlinarith [sq_nonneg ((a:ℤ)-1)],res⟩,
    square_of_one hp (by omega) (by omega) minor,square_of_one hp (by omega) bound major⟩

theorem prime_progression_with_large_first_witness (B : ℕ) :
    ∃ a z m T : ℕ, B < a ∧ 0 < m ∧ z.Coprime m ∧
      ∀ p : ℕ, p.Prime → T < p → p ≡ z [MOD m] →
        works p a ∧ ∀ b : ℕ, b ≤ B → ¬works p b := by
  obtain ⟨M,om,contains⟩ := available_modulus B
  let a := 2*M^2
  let Q := (a^2-1)*(a^2+1)
  obtain ⟨oq,cop⟩ := large_parameter_modulus om
  obtain ⟨z,cz,cls⟩ := combine_prime_classes om oq cop
  have mp : 0 < 8*M*Q := by have := Odd.pos om; have : 0 < Q := Odd.pos oq; positivity
  let T := max 828 (a^2+1)
  have key (p : ℕ) (hp : p.Prime) (large : T < p) (hz : p ≡ z [MOD 8*M*Q]) :
      works p a ∧ ∀ b : ℕ, b ≤ B → ¬works p b := by
    obtain ⟨p8,pM,pQ⟩ := cls p hz
    exact ⟨successful_large_parameter om hp p8 ((le_max_right _ _).trans_lt large) pQ,
      misses_initial_range hp p8 (fun r ro rb => pM.of_dvd (contains r ro rb))⟩
  obtain ⟨p,large,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq T mp.ne' cz
  obtain ⟨ok,all⟩ := key p hp large cong
  exact ⟨a,z,8*M*Q,T,lt_of_not_ge (fun ab => all a ab ok),mp,cz,key⟩

theorem unbounded_least_parameter (B L : ℕ) :
    ∃ p > max 828 L, p.Prime ∧ (∃ a : ℕ, works p a) ∧ ∀ a : ℕ, a ≤ B → ¬works p a := by
  obtain ⟨a,z,m,T,_,mp,cz,h⟩ := prime_progression_with_large_first_witness B
  obtain ⟨p,hi,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max 828 L) T) mp.ne' cz
  obtain ⟨worksP,avoids⟩ := h p hp ((le_max_right _ _).trans_lt hi) cong
  exact ⟨p,(le_max_left _ _).trans_lt hi,hp,⟨a,worksP⟩,avoids⟩

end OMA.SmallResidueTriples

namespace OMA.SmallResidueTriples

private structure Factorization where
  root : ℕ
  factors : List ℕ
  deriving DecidableEq

private structure Parameters where
  num : ℕ
  den : ℕ
  linear : Factorization
  difference : Factorization
  hypotenuse : Factorization
  deriving DecidableEq

/-- Every coordinate is a small nonzero square times a product of the listed primes. -/
private def Factorization.check (f : Factorization) (n : ℕ) : Bool :=
  decide (0 < f.root ∧ f.root ≤ 828 ∧ f.root^2*f.factors.prod=n) &&
  f.factors.all (fun q => decide (0 < q ∧ q ≤ 828))

private def Parameters.check (r : Parameters) : Bool :=
  decide (0 < r.den ∧ r.den < r.num ∧ r.num ≤ 275) &&
  r.linear.check (2*r.num*r.den) && r.difference.check (r.num^2-r.den^2) &&
  r.hypotenuse.check (r.num^2+r.den^2)

private def signParity (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | q::qs => xor (f q) (signParity f qs)

private def Parameters.accepts (r : Parameters) (f : ℕ → Bool) : Bool :=
  !(signParity f r.linear.factors || signParity f r.difference.factors ||
    signParity f r.hypotenuse.factors)

private def rationalParameters : List Parameters := [
  ⟨2, 1, ⟨2, []⟩, ⟨1, [3]⟩, ⟨1, [5]⟩⟩,
  ⟨4, 3, ⟨2, [2, 3]⟩, ⟨1, [7]⟩, ⟨5, []⟩⟩,
  ⟨8, 1, ⟨4, []⟩, ⟨3, [7]⟩, ⟨1, [5, 13]⟩⟩,
  ⟨7, 4, ⟨2, [2, 7]⟩, ⟨1, [3, 11]⟩, ⟨1, [5, 13]⟩⟩,
  ⟨11, 2, ⟨2, [11]⟩, ⟨3, [13]⟩, ⟨5, [5]⟩⟩,
  ⟨5, 1, ⟨1, [2, 5]⟩, ⟨2, [2, 3]⟩, ⟨1, [2, 13]⟩⟩,
  ⟨11, 3, ⟨1, [2, 3, 11]⟩, ⟨4, [7]⟩, ⟨1, [2, 5, 13]⟩⟩,
  ⟨13, 9, ⟨3, [2, 13]⟩, ⟨2, [2, 11]⟩, ⟨5, [2, 5]⟩⟩,
  ⟨9, 2, ⟨6, []⟩, ⟨1, [7, 11]⟩, ⟨1, [5, 17]⟩⟩,
  ⟨5, 3, ⟨1, [2, 3, 5]⟩, ⟨4, []⟩, ⟨1, [2, 17]⟩⟩,
  ⟨12, 5, ⟨2, [2, 3, 5]⟩, ⟨1, [7, 17]⟩, ⟨13, []⟩⟩,
  ⟨11, 10, ⟨2, [5, 11]⟩, ⟨1, [3, 7]⟩, ⟨1, [13, 17]⟩⟩,
  ⟨7, 6, ⟨2, [3, 7]⟩, ⟨1, [13]⟩, ⟨1, [5, 17]⟩⟩,
  ⟨14, 5, ⟨2, [5, 7]⟩, ⟨3, [19]⟩, ⟨1, [13, 17]⟩⟩,
  ⟨18, 1, ⟨6, []⟩, ⟨1, [17, 19]⟩, ⟨5, [13]⟩⟩,
  ⟨19, 8, ⟨4, [19]⟩, ⟨3, [3, 11]⟩, ⟨5, [17]⟩⟩,
  ⟨19, 9, ⟨3, [2, 19]⟩, ⟨2, [2, 5, 7]⟩, ⟨1, [2, 13, 17]⟩⟩,
  ⟨156, 133, ⟨2, [2, 3, 7, 13, 19]⟩, ⟨17, [23]⟩, ⟨205, []⟩⟩,
  ⟨17, 6, ⟨2, [3, 17]⟩, ⟨1, [11, 23]⟩, ⟨5, [13]⟩⟩,
  ⟨15, 8, ⟨4, [3, 5]⟩, ⟨1, [7, 23]⟩, ⟨17, []⟩⟩,
  ⟨23, 11, ⟨1, [2, 11, 23]⟩, ⟨2, [2, 3, 17]⟩, ⟨5, [2, 13]⟩⟩,
  ⟨9, 8, ⟨12, []⟩, ⟨1, [17]⟩, ⟨1, [5, 29]⟩⟩,
  ⟨50, 49, ⟨70, []⟩, ⟨3, [11]⟩, ⟨13, [29]⟩⟩,
  ⟨22, 3, ⟨2, [3, 11]⟩, ⟨5, [19]⟩, ⟨1, [17, 29]⟩⟩,
  ⟨26, 7, ⟨2, [7, 13]⟩, ⟨1, [3, 11, 19]⟩, ⟨5, [29]⟩⟩,
  ⟨5, 2, ⟨2, [5]⟩, ⟨1, [3, 7]⟩, ⟨1, [29]⟩⟩,
  ⟨13, 11, ⟨1, [2, 11, 13]⟩, ⟨4, [3]⟩, ⟨1, [2, 5, 29]⟩⟩,
  ⟨19, 4, ⟨2, [2, 19]⟩, ⟨1, [3, 5, 23]⟩, ⟨1, [13, 29]⟩⟩,
  ⟨40, 9, ⟨12, [5]⟩, ⟨7, [31]⟩, ⟨41, []⟩⟩,
  ⟨29, 2, ⟨2, [29]⟩, ⟨3, [3, 31]⟩, ⟨13, [5]⟩⟩,
  ⟨275, 252, ⟨30, [2, 7, 11]⟩, ⟨1, [17, 23, 31]⟩, ⟨373, []⟩⟩,
  ⟨24, 7, ⟨4, [3, 7]⟩, ⟨1, [17, 31]⟩, ⟨25, []⟩⟩,
  ⟨25, 2, ⟨10, []⟩, ⟨3, [3, 23]⟩, ⟨1, [17, 37]⟩⟩,
  ⟨6, 1, ⟨2, [3]⟩, ⟨1, [5, 7]⟩, ⟨1, [37]⟩⟩,
  ⟨20, 9, ⟨6, [2, 5]⟩, ⟨1, [11, 29]⟩, ⟨1, [13, 37]⟩⟩,
  ⟨48, 29, ⟨4, [2, 3, 29]⟩, ⟨1, [7, 11, 19]⟩, ⟨1, [5, 17, 37]⟩⟩,
  ⟨11, 8, ⟨4, [11]⟩, ⟨1, [3, 19]⟩, ⟨1, [5, 37]⟩⟩,
  ⟨23, 10, ⟨2, [5, 23]⟩, ⟨1, [3, 11, 13]⟩, ⟨1, [17, 37]⟩⟩,
  ⟨46, 17, ⟨2, [17, 23]⟩, ⟨3, [7, 29]⟩, ⟨1, [5, 13, 37]⟩⟩,
  ⟨80, 39, ⟨4, [2, 3, 5, 13]⟩, ⟨1, [7, 17, 41]⟩, ⟨89, []⟩⟩,
  ⟨5, 4, ⟨2, [2, 5]⟩, ⟨3, []⟩, ⟨1, [41]⟩⟩,
  ⟨30, 17, ⟨2, [3, 5, 17]⟩, ⟨1, [13, 47]⟩, ⟨1, [29, 41]⟩⟩,
  ⟨132, 85, ⟨2, [2, 3, 5, 11, 17]⟩, ⟨1, [7, 31, 47]⟩, ⟨157, []⟩⟩,
  ⟨16, 3, ⟨4, [2, 3]⟩, ⟨1, [13, 19]⟩, ⟨1, [5, 53]⟩⟩,
  ⟨207, 164, ⟨6, [2, 23, 41]⟩, ⟨1, [7, 43, 53]⟩, ⟨1, [5, 13, 29, 37]⟩⟩,
  ⟨59, 32, ⟨8, [59]⟩, ⟨3, [3, 7, 13]⟩, ⟨1, [5, 17, 53]⟩⟩,
  ⟨26, 19, ⟨2, [13, 19]⟩, ⟨3, [5, 7]⟩, ⟨1, [17, 61]⟩⟩,
  ⟨67, 66, ⟨2, [3, 11, 67]⟩, ⟨1, [7, 19]⟩, ⟨1, [5, 29, 61]⟩⟩,
  ⟨57, 14, ⟨2, [3, 7, 19]⟩, ⟨1, [43, 71]⟩, ⟨1, [5, 13, 53]⟩⟩,
  ⟨14, 13, ⟨2, [7, 13]⟩, ⟨3, [3]⟩, ⟨1, [5, 73]⟩⟩,
  ⟨47, 32, ⟨8, [47]⟩, ⟨1, [3, 5, 79]⟩, ⟨1, [53, 61]⟩⟩,
  ⟨42, 41, ⟨2, [3, 7, 41]⟩, ⟨1, [83]⟩, ⟨1, [5, 13, 53]⟩⟩,
  ⟨18, 11, ⟨6, [11]⟩, ⟨1, [7, 29]⟩, ⟨1, [5, 89]⟩⟩,
  ⟨9, 4, ⟨6, [2]⟩, ⟨1, [5, 13]⟩, ⟨1, [97]⟩⟩,
  ⟨17, 14, ⟨2, [7, 17]⟩, ⟨1, [3, 31]⟩, ⟨1, [5, 97]⟩⟩]

theorem rational_factorizations : rationalParameters.all Parameters.check = true := by decide

private def partialParity (c : ℕ → Option Bool) : List ℕ → Option Bool
  | [] => some false
  | q::qs => (c q).bind (fun v => (partialParity c qs).map (xor v))

theorem partial_parity_sound {c : ℕ → Option Bool} {f : ℕ → Bool}
    (h : ∀ q v, c q = some v → f q = v) (qs : List ℕ) {b : Bool}
    (hb : partialParity c qs = some b) : signParity f qs = b := by
  induction qs generalizing b with
  | nil => simpa [partialParity,signParity] using hb
  | cons q qs ih =>
    cases hq : c q with
    | none => simp [partialParity,hq] at hb
    | some v =>
      cases ht : partialParity c qs with
      | none => simp [partialParity,hq,ht] at hb
      | some w =>
        simp [partialParity,hq,ht] at hb
        simpa only [signParity,h q v hq,ih ht] using hb

private def Parameters.partialAccepts (r : Parameters) (c : ℕ → Option Bool) : Bool :=
  decide (partialParity c r.linear.factors = some false) &&
  decide (partialParity c r.difference.factors = some false) &&
  decide (partialParity c r.hypotenuse.factors = some false)

theorem partial_row_sound {r : Parameters} {c : ℕ → Option Bool} {f : ℕ → Bool}
    (h : ∀ q v, c q = some v → f q = v) (ok : r.partialAccepts c = true) :
    r.accepts f = true := by
  simp only [Parameters.partialAccepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp [Parameters.accepts,partial_parity_sound h _ ok.1.1,partial_parity_sound h _ ok.1.2,
    partial_parity_sound h _ ok.2]

private inductive SignTree where
  | witness (row : ℕ)
  | split (q : ℕ) (positive negative : SignTree)

private def SignTree.check : SignTree → (ℕ → Option Bool) → Bool
  | .witness i, c => (rationalParameters[i]?).any (fun row => row.partialAccepts c)
  | .split q l r, c => l.check (Function.update c q (some false)) &&
      r.check (Function.update c q (some true))

theorem sign_tree_sound (tree : SignTree) (c : ℕ → Option Bool) {f : ℕ → Bool}
    (h : ∀ q v, c q = some v → f q = v) (sound : tree.check c = true) :
    rationalParameters.any (fun row => row.accepts f) = true := by
  induction tree generalizing c with
  | witness i =>
    cases hr : rationalParameters[i]? with
    | none => simp [SignTree.check,hr] at sound
    | some row =>
      have ok : row.partialAccepts c = true := by simpa [SignTree.check,hr] using sound
      exact List.any_eq_true.mpr ⟨row,List.mem_of_getElem? hr,partial_row_sound h ok⟩
  | split q l r il ir =>
    have parts := Bool.and_eq_true_iff.mp sound
    have update (j : ℕ) (b : Bool)
        (hc : Function.update c q (some (f q)) j = some b) : f j=b := by
      by_cases e : j=q
      · subst j; simpa using hc
      · exact h j b (by simpa [Function.update_of_ne e] using hc)
    cases he : f q with
    | false => exact il _ (by simpa [he] using update) parts.1
    | true => exact ir _ (by simpa [he] using update) parts.2

private def signCertificate : SignTree :=
  (.split 2 (.split 3 (.split 5 (.witness 0) (.split 7 (.witness 1) (.split 11 (.split 13 (.split 17 (.split 19 (.witness 13) (.split 23 (.witness 17) (.split 29 (.witness 22) (.witness 21)))) (.split 19 (.split 23 (.split 29 (.witness 22) (.witness 23)) (.split 29 (.witness 22) (.witness 23))) (.witness 14))) (.split 17 (.split 19 (.witness 15) (.split 23 (.split 29 (.witness 22) (.witness 21)) (.split 29 (.witness 22) (.witness 21)))) (.split 19 (.witness 13) (.split 23 (.split 29 (.witness 22) (.split 31 (.split 37 (.witness 33) (.witness 32)) (.split 37 (.witness 33) (.witness 32)))) (.split 29 (.witness 22) (.split 31 (.split 37 (.witness 33) (.split 41 (.witness 39) (.split 43 (.split 47 (.split 53 (.split 59 (.witness 45) (.split 61 (.split 67 (.witness 47) (.split 71 (.witness 48) (.split 73 (.split 79 (.split 83 (.witness 51) (.split 89 (.split 97 (.witness 53) (.witness 54)) (.witness 52))) (.witness 50)) (.witness 49)))) (.witness 46))) (.witness 43)) (.witness 41)) (.split 47 (.split 53 (.witness 44) (.witness 43)) (.witness 41))))) (.split 37 (.witness 33) (.split 41 (.witness 39) (.split 43 (.split 47 (.witness 42) (.witness 41)) (.split 47 (.witness 42) (.witness 41))))))))))) (.split 13 (.split 17 (.split 19 (.witness 13) (.split 23 (.witness 17) (.witness 18))) (.witness 8)) (.split 17 (.split 19 (.split 23 (.witness 17) (.split 29 (.split 31 (.split 37 (.witness 33) (.witness 35)) (.witness 30)) (.witness 21))) (.split 23 (.split 29 (.witness 24) (.witness 21)) (.split 29 (.witness 24) (.witness 21)))) (.witness 8)))))) (.split 5 (.split 7 (.split 11 (.split 13 (.witness 2) (.split 17 (.witness 8) (.split 19 (.witness 13) (.split 23 (.split 29 (.witness 22) (.split 31 (.witness 28) (.witness 30))) (.split 29 (.witness 22) (.split 31 (.witness 28) (.split 37 (.witness 36) (.witness 32)))))))) (.split 13 (.witness 2) (.split 17 (.split 19 (.witness 15) (.split 23 (.split 29 (.witness 21) (.split 31 (.witness 28) (.split 37 (.witness 35) (.witness 34)))) (.split 29 (.witness 21) (.split 31 (.witness 28) (.split 37 (.witness 32) (.witness 34)))))) (.split 19 (.witness 13) (.split 23 (.split 29 (.split 31 (.witness 28) (.witness 29)) (.split 31 (.witness 28) (.split 37 (.split 41 (.witness 40) (.witness 39)) (.witness 34)))) (.split 29 (.split 31 (.witness 28) (.witness 29)) (.split 31 (.witness 28) (.split 37 (.split 41 (.witness 40) (.witness 39)) (.witness 32))))))))) (.split 11 (.split 13 (.witness 4) (.split 17 (.split 19 (.split 23 (.split 29 (.witness 21) (.split 31 (.witness 28) (.split 37 (.witness 37) (.witness 38)))) (.split 29 (.witness 21) (.witness 27))) (.split 23 (.witness 17) (.split 29 (.witness 21) (.split 31 (.witness 28) (.split 37 (.witness 32) (.split 41 (.witness 40) (.witness 39))))))) (.witness 11))) (.split 13 (.split 17 (.witness 8) (.split 19 (.split 23 (.witness 17) (.witness 18)) (.witness 14))) (.split 17 (.witness 8) (.split 19 (.split 23 (.split 29 (.witness 24) (.witness 23)) (.split 29 (.witness 24) (.witness 23))) (.split 23 (.witness 17) (.split 29 (.witness 25) (.split 31 (.witness 28) (.witness 31))))))))) (.split 7 (.split 11 (.split 13 (.split 17 (.witness 9) (.witness 8)) (.witness 2)) (.split 13 (.split 17 (.witness 9) (.split 19 (.split 23 (.witness 19) (.witness 18)) (.witness 14))) (.witness 2))) (.split 11 (.split 13 (.split 17 (.witness 9) (.witness 10)) (.split 17 (.witness 9) (.witness 10))) (.split 13 (.split 17 (.witness 9) (.witness 8)) (.split 17 (.witness 9) (.witness 8))))))) (.split 3 (.split 5 (.witness 0) (.split 7 (.split 11 (.split 13 (.split 17 (.witness 10) (.witness 8)) (.witness 2)) (.split 13 (.witness 6) (.witness 2))) (.split 11 (.split 13 (.split 17 (.split 19 (.witness 13) (.split 23 (.witness 18) (.split 29 (.witness 22) (.witness 21)))) (.witness 9)) (.witness 3)) (.split 13 (.split 17 (.split 19 (.witness 13) (.split 23 (.split 29 (.witness 26) (.witness 21)) (.witness 18))) (.witness 8)) (.witness 7))))) (.split 5 (.split 7 (.witness 1) (.split 11 (.split 13 (.witness 4) (.split 17 (.split 19 (.split 23 (.witness 17) (.witness 20)) (.witness 16)) (.witness 9))) (.split 13 (.witness 3) (.split 17 (.witness 8) (.witness 9))))) (.split 7 (.witness 1) (.split 11 (.split 13 (.split 17 (.split 19 (.witness 13) (.split 23 (.witness 17) (.witness 19))) (.witness 12)) (.witness 5)) (.split 13 (.split 17 (.witness 11) (.witness 8)) (.witness 3)))))))

theorem sign_certificate_valid : signCertificate.check (fun _ => none) = true := by decide

theorem rational_sign_cover (f : ℕ → Bool) :
    rationalParameters.any (fun row => row.accepts f) = true :=
  sign_tree_sound signCertificate _ (fun _ _ h => by cases h) sign_certificate_valid

end OMA.SmallResidueTriples

namespace OMA.SmallResidueTriples
open OMA.S_oeis_a344620

private def signValue (s : Bool) : ℤ := if s then -1 else 1

private noncomputable def minusBit (p q : ℕ) : Bool := decide (jacobiSym q p = -1)

theorem small_symbol {p q : ℕ} (hp : p.Prime) (pp : 828 < p) (qp : 0 < q) (qb : q ≤ 828) :
    jacobiSym q p = 1 ∨ jacobiSym q p = -1 := by
  have co := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp (by omega : q < p))).symm
  exact jacobiSym.eq_one_or_neg_one (by simpa using co)

theorem read_symbol {p q : ℕ} (hp : p.Prime) (pp : 828 < p) (qp : 0 < q) (qb : q ≤ 828) :
    jacobiSym q p = signValue (minusBit p q) := by
  rcases small_symbol hp pp qp qb with h | h <;> simp [h,minusBit,signValue]

theorem product_symbols {p : ℕ} (hp : p.Prime) (pp : 828 < p) (qs : List ℕ)
    (bound : ∀ q ∈ qs, 0 < q ∧ q ≤ 828) :
    jacobiSym qs.prod p = signValue (signParity (minusBit p) qs) := by
  induction qs with
  | nil => simp [signValue,signParity,jacobiSym.one_left]
  | cons q qs ih =>
    obtain ⟨qp,qb⟩ := bound q (by simp)
    have mulsign (l r : Bool) : signValue l * signValue r = signValue (xor l r) := by
      cases l <;> cases r <;> decide
    rw [List.prod_cons,Nat.cast_mul,jacobiSym.mul_left,read_symbol hp pp qp qb,
      ih (fun a h => bound a (by simp [h])),signParity,mulsign]

theorem factor_sound {p n : ℕ} (hp : p.Prime) (pp : 828 < p) (F : Factorization)
    (valid : F.check n = true) (evenSign : signParity (minusBit p) F.factors = false) :
    jacobiSym n p = 1 := by
  simp only [Factorization.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  have root := small_symbol hp pp valid.1.1 valid.1.2.1
  rw [← valid.1.2.2,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
    product_symbols hp pp _ valid.2,evenSign]
  rcases root with h | h <;> norm_num [h,signValue]

theorem bounded_rational_parameters {p : ℕ} (hp : p.Prime) (pp : 828 < p) :
    ∃ c d : ℕ, 0 < d ∧ d < c ∧ c ≤ 275 ∧ jacobiSym (2*c*d : ℕ) p = 1 ∧
      jacobiSym (c^2-d^2 : ℕ) p = 1 ∧ jacobiSym (c^2+d^2 : ℕ) p = 1 := by
  obtain ⟨row,member,ok⟩ := List.any_eq_true.mp (rational_sign_cover (minusBit p))
  have spec := List.all_eq_true.mp rational_factorizations row member
  simp only [Parameters.check,Bool.and_eq_true,decide_eq_true_eq] at spec
  simp only [Parameters.accepts,Bool.not_eq_true',Bool.or_eq_false_iff] at ok
  exact ⟨row.num,row.den,spec.1.1.1.1,spec.1.1.1.2.1,spec.1.1.1.2.2,
    factor_sound hp pp _ spec.1.1.2 ok.1.1,factor_sound hp pp _ spec.1.2 ok.1.2,
    factor_sound hp pp _ spec.2 ok.2⟩

end OMA.SmallResidueTriples

namespace OMA.SmallResidueTriples
open OMA.S_oeis_a344620

private def unitSquare {p : ℕ} (v : ZMod p) := v ≠ 0 ∧ IsSquare v

theorem unit_square_of_symbol {p r : ℕ} (hp : p.Prime) (sg : jacobiSym r p = 1) :
    unitSquare (r:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at sg
  have nz : (r:ZMod p) ≠ 0 := by
    intro eq
    have zero : legendreSym p (r:ℤ)=0 := (legendreSym.eq_zero_iff p _).mpr (by exact_mod_cast eq)
    omega
  exact ⟨nz,(legendreSym.eq_one_iff' p nz).mp sg⟩

theorem unit_square_divide {p : ℕ} [Fact p.Prime] {r d : ZMod p} (hr : unitSquare r)
    (dp : d ≠ 0) : unitSquare (r/d^2) :=
  ⟨div_ne_zero hr.1 (pow_ne_zero _ dp),hr.2.div (IsSquare.sq d)⟩

theorem bounded_field_solution {p : ℕ} (hp : p.Prime) (pp : 828 < p) :
    ∃ c d : ℕ, 0 < d ∧ d < c ∧ c ≤ 275 ∧
      ∃ t : ZMod p, (d:ZMod p)*t=c ∧ unitSquare (2*t) ∧
        unitSquare (t^2-1) ∧ unitSquare (t^2+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,d,dp,dc,cb,l,m,h⟩ := bounded_rational_parameters hp pp
  have dn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt dp (by omega)
  let t := (c:ZMod p)/(d:ZMod p)
  have normalize (r : ℕ) (sg : jacobiSym r p = 1) :
      unitSquare ((r:ZMod p)/(d:ZMod p)^2) := unit_square_divide (unit_square_of_symbol hp sg) dn
  refine ⟨c,d,dp,dc,cb,t,by dsimp [t]; field_simp,?_,?_,?_⟩
  · convert normalize _ l using 1
    push_cast; dsimp [t]; field_simp
  · convert normalize _ m using 1
    rw [Nat.cast_sub (Nat.pow_le_pow_left dc.le _),Nat.cast_pow,Nat.cast_pow]
    dsimp [t]; field_simp
  · convert normalize _ h using 1
    push_cast; dsimp [t]; field_simp

private def admissible (p a : ℕ) := 2 ≤ a ∧ jacobiSym (2*a : ℕ) p=1 ∧
    jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1

theorem symbol_of_unit_square {p r : ℕ} (hp : p.Prime) (h : unitSquare (r:ZMod p)) :
    jacobiSym r p=1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff' p h.1).mpr h.2

theorem modular_solution {p : ℕ} (hp : p.Prime) (pp : 828 < p) :
    ∃ a < p, admissible p a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,_,_,t,_,l,m,h⟩ := bounded_field_solution hp pp
  have cast : (t.val:ZMod p)=t := ZMod.natCast_zmod_val t
  have large : 2 ≤ t.val := by
    by_contra! small
    interval_cases e : t.val
    · rw [Nat.cast_zero] at cast
      exact l.1 (by rw [← cast]; ring)
    · rw [Nat.cast_one] at cast
      exact m.1 (by rw [← cast]; ring)
  have sq := Nat.pow_le_pow_left large 2
  refine ⟨t.val,t.val_lt,large,symbol_of_unit_square hp ?_,symbol_of_unit_square hp ?_,
    symbol_of_unit_square hp ?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,cast] using l
  · rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,cast]
    exact m
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,cast] using h

end OMA.SmallResidueTriples

namespace OMA.R_oeis_a344620_R2
open OMA.SmallResidueTriples OMA.S_oeis_a344620

/-- At least one modularly admissible parameter lies below the relaxed cutoff. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 828 < p → ∃ a : ℕ,
  2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p=1 ∧
  jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1

/-- A modular solution in the intermediate band always admits descent. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → 828 < p → 2 ≤ a → p ≤ a^2+1 → a^2+1 < 4*p →
  jacobiSym (2*a : ℕ) p=1 → jacobiSym (a^2-1 : ℕ) p=1 → jacobiSym (a^2+1 : ℕ) p=1 →
  ∃ b : ℕ, 2 ≤ b ∧ b < a ∧ jacobiSym (2*b : ℕ) p=1 ∧
  jacobiSym (b^2-1 : ℕ) p=1 ∧ jacobiSym (b^2+1 : ℕ) p=1

theorem character_of_small {p r : ℕ} (hp : p.Prime) (h : IsSmallResidue p r) :
    jacobiSym r p=1 := by
  apply symbol_of_unit_square hp
  refine ⟨?_,h.2.2⟩
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h.1 h.2.1

theorem test_equivalence {p a : ℕ} (hp : p.Prime) :
    works p a ↔ admissible p a ∧ a^2+1 < p := by
  constructor
  · rintro ⟨ap,l,d,h⟩
    have two : 2 ≤ a := by
      by_contra! small
      have ae : a=1 := by omega
      have pos := d.1
      simp [ae] at pos
    exact ⟨⟨two,character_of_small hp l,character_of_small hp d,character_of_small hp h⟩,h.2.1⟩
  · rintro ⟨⟨two,l,d,h⟩,bound⟩
    have sq := Nat.pow_le_pow_left two 2
    have linear : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    exact ⟨by omega,square_of_one hp (by omega) (by omega) l,
      square_of_one hp (by omega) (by omega) d,square_of_one hp (by omega) bound h⟩

/-- The 55-template result uses only the registered symbol and natural number conventions. -/
theorem universal_templates {p : ℕ} (hp : p.Prime) (h : 828 < p) :
    ∃ c d : ℕ, 0 < d ∧ d < c ∧ c ≤ 275 ∧ jacobiSym (2*c*d : ℕ) p = 1 ∧
      jacobiSym (c^2-d^2 : ℕ) p = 1 ∧ jacobiSym (c^2+d^2 : ℕ) p = 1 :=
  bounded_rational_parameters hp h

theorem necessary (given : type_of% @OMA.S_oeis_a344620.main) : H1 ∧ H2 := by
  constructor
  · intro p hp pp
    obtain ⟨a,ok⟩ := given p hp pp
    obtain ⟨⟨ap,l,d,h⟩,bound⟩ := (test_equivalence hp).mp ok
    exact ⟨a,ap,by omega,l,d,h⟩
  · intro p a hp pp _ low _ _ _ _
    obtain ⟨b,ok⟩ := given p hp pp
    obtain ⟨⟨bp,l,d,h⟩,bound⟩ := (test_equivalence hp).mp ok
    have lt : b < a := by
      by_contra! le
      have := Nat.pow_le_pow_left le 2
      omega
    exact ⟨b,bp,lt,l,d,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344620.main := by
  classical
  intro initial descent p hp pp
  obtain ⟨a,ap,relax,l,d,h⟩ := initial p hp pp
  have supplied : ∃ b : ℕ, admissible p b := ⟨a,ap,l,d,h⟩
  let m := Nat.find supplied
  obtain ⟨mp,ml,md,mh⟩ := Nat.find_spec supplied
  have le : m ≤ a := Nat.find_min' supplied ⟨ap,l,d,h⟩
  have bnd : m^2+1 < 4*p := by have := Nat.pow_le_pow_left le 2; omega
  refine ⟨m,(test_equivalence hp).mpr ⟨⟨mp,ml,md,mh⟩,?_⟩⟩
  by_contra! excess
  obtain ⟨s,sp,lt,sl,sd,sh⟩ := descent p m hp pp mp excess bnd ml md mh
  exact (not_lt_of_ge (Nat.find_min' supplied ⟨sp,sl,sd,sh⟩)) lt

end OMA.R_oeis_a344620_R2
