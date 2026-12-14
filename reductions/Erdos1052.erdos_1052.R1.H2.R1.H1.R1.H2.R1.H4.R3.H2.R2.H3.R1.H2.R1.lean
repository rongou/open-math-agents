import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1

/-! Prime divisors of either seed propagate through successors. Except for
the extracted factors 2, 5, 7 and the repeated prime, each prime on a
successor chain must again be one of the simple primes of residue one
modulo three. Short chains certify obstructions even when the initial
prime has residue one. -/

-- uses note #267321
-- The 257-core sieve incorporates the previously reported low exponent layers.
-- The larger seed factors were identified using FactorDB and certified here.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1_H2_R1
open Finset
open scoped Classical

private theorem lift_minus {b t m p : ℕ} (hm : Odd m) (h : p ∣ b^t+1) :
    p ∣ b^(t*m)+1 := by
  apply h.trans
  simpa [pow_mul] using hm.nat_add_dvd_pow_add_pow (b^t) 1

private theorem seed_dvd {j z d : ℕ} (hz : z = 2^j+1) (ho : Odd d) : z ∣ 2^(j*d)+1 := by
  subst z
  exact lift_minus ho (dvd_refl _)

/-- A factor on the left of the balance is a simple donor, an element of T,
or one of the two exceptional primes 2 and z. -/
private theorem ledger {a z e u v r s X Y : ℕ} {T : Finset ℕ}
    (hz : z.Prime) (hu : u.Prime) (hv : v.Prime)
    (hT : ∀ q∈T, q.Prime) (ur : u+1=5*r) (vs : v+1=7*s)
    (E : 64*X*Y*r*s*(∏ q∈T,(q+1)) = 2^a*z^(e-1)*u*v*(∏ q∈T,q)) :
    let P := insert u (insert v T)
    (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ X*Y → p ∈ P) ∧
    (∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ 5 → q ≠ 7 → q ≠ z → q ∣ p+1 → q ∈ P) := by
  let P := insert u (insert v T)
  have source (q : ℕ) (qp : q.Prime) (q2 : q≠2) (qz : q≠z)
      (h : q ∣ 64*X*Y*r*s*(∏ p∈T,(p+1))) : q∈P := by
    rw [E] at h
    have split := qp.dvd_mul.mp h
    rcases split with sp | tail
    · rcases qp.dvd_mul.mp sp with sp | dv
      · rcases qp.dvd_mul.mp sp with sp | du
        · rcases qp.dvd_mul.mp sp with h2 | hz'
          · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h2))).elim
          · exact (qz ((Nat.prime_dvd_prime_iff_eq qp hz).mp (qp.dvd_of_dvd_pow hz'))).elim
        · have := (Nat.prime_dvd_prime_iff_eq qp hu).mp du
          simp [P,this]
      · have := (Nat.prime_dvd_prime_iff_eq qp hv).mp dv
        simp [P,this]
    · obtain ⟨p,hp,hqp⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp tail
      have := (Nat.prime_dvd_prime_iff_eq qp (hT p hp)).mp hqp
      simp [P,this,hp]
  constructor
  · intro q qp q2 qz h
    apply source q qp q2 qz
    exact h.trans ⟨64*r*s*(∏ p∈T,(p+1)), by ring⟩
  · intro p hp q qp q2 q5 q7 qz h
    apply source q qp q2 qz
    rcases mem_insert.mp hp with rfl | hp
    · rw [ur] at h
      have qr := (qp.dvd_mul.mp h).resolve_left (fun h => q5 ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h))
      exact qr.trans ⟨64*X*Y*s*(∏ p∈T,(p+1)),by ring⟩
    rcases mem_insert.mp hp with rfl | hp
    · rw [vs] at h
      have qs := (qp.dvd_mul.mp h).resolve_left (fun h => q7 ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h))
      exact qs.trans ⟨64*X*Y*r*(∏ p∈T,(p+1)),by ring⟩
    exact (h.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hp)).trans ⟨64*X*Y*r*s,by ring⟩

private theorem binary_hit {j z d t p : ℕ} (hz : z = 2^j+1) (zprime : z.Prime)
    (ho : Odd d) (dt : t ∣ d) (hp : p.Prime) (pz : p ≠ z) (hit : p ∣ 2^(j*t)+1) :
    p ∣ (2^(j*d)+1)/z := by
  obtain ⟨m,hm⟩ := dt
  have oddm : Odd m := (Nat.odd_mul.mp (hm ▸ ho)).2
  have h := lift_minus oddm hit
  rw [Nat.mul_assoc, ←hm] at h
  have eq := Nat.div_mul_cancel (seed_dvd hz ho)
  rw [← eq] at h
  exact (hp.dvd_mul.mp h).resolve_right (fun dp => pz ((Nat.prime_dvd_prime_iff_eq hp zprime).mp dp))

private theorem core_hit {z e k p : ℕ} (hoz : Odd z) (hp : p.Prime) (p2 : p≠2)
    (layer : ∃ m, Odd m ∧ e = 2^k*m) (hit : p ∣ z^(2^k)+1) : p ∣ (1+z^e)/2 := by
  obtain ⟨m,hm,rfl⟩ := layer
  have h := lift_minus hm hit
  have hd : 2 ∣ 1+z^(2^k*m) := by
    obtain ⟨x,hx⟩ := (hoz.pow : Odd (z^(2^k*m)))
    omega
  rw [Nat.add_comm] at h
  rw [← Nat.div_mul_cancel hd] at h
  exact (hp.dvd_mul.mp h).resolve_right (fun dp => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dp))


/-- At d=1 the binary valuation leaves no room for a successor in T.
The remaining two-donor equation falls strictly between consecutive possible
donor values. -/
private theorem no_unit {j z e u v r s : ℕ} {T : Finset ℕ}
    (pair : (j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) (he : 2≤e)
    (up : u.Prime) (vp : v.Prime) (u30 : u%30=19) (v42 : v%42=13)
    (large : 79≤u ∨ 97≤v) (ur : u+1=5*r) (vs : v+1=7*s)
    (hT : ∀ p∈T, p.Prime ∧ p%3=1)
    (E : 64*((2^j+1)/z)*((1+z^e)/2)*r*s*(∏ p∈T,(p+1))=2^j*z^(e-1)*u*v*(∏ p∈T,p)) :
    False := by
  have hu := up.odd_of_ne_two (by omega)
  have hv := vp.odd_of_ne_two (by omega)
  have ht : Odd (∏ p∈T,p) := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have dv : 2 ∣ ∏ p∈T,p := even_iff_two_dvd.mp h
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dv
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT p hp).1).mp dp
    have := (hT p hp).2
    omega
  have hzo : Odd z := by rcases pair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have hrhs : Odd (z^(e-1)*u*v*(∏ p∈T,p)) := ((hzo.pow.mul hu).mul hv).mul ht
  have E' : 64*(((2^j+1)/z)*((1+z^e)/2)*r*s*(∏ p∈T,(p+1))) =
      2^j*(z^(e-1)*u*v*(∏ p∈T,p)) := by linear_combination E
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨k,hk⟩ := hrhs
    norm_num only [Nat.reducePow] at E'
    omega
  have empty : T = ∅ := by
    by_contra hne
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
    have oddp := (hT p hp).1.odd_of_ne_two (by have := (hT p hp).2; omega)
    have twoR : 2∣r := by obtain ⟨k,h⟩ := hu; omega
    have twoS : 2∣s := by obtain ⟨k,h⟩ := hv; omega
    have twop : 2∣p+1 := by obtain ⟨k,h⟩ := oddp; omega
    have twoT := twop.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hp)
    obtain ⟨a,ha⟩ := twoR
    obtain ⟨b,hb⟩ := twoS
    obtain ⟨c,lhs⟩ := twoT
    have div : 512 ∣ 64*(((2^8+1)/257)*((1+257^e)/2)*r*s*(∏ p∈T,(p+1))) := by
      rw [ha,hb,lhs]; refine ⟨((2^8+1)/257)*((1+257^e)/2)*a*b*c,?_⟩; ring
    rw [E'] at div
    obtain ⟨k,hk⟩ := hrhs
    norm_num only [Nat.reducePow] at div
    omega
  subst T
  simp at E
  let t := 257^(e-1)
  have te : 257^e = 257*t := by
    dsimp [t]; rw [← pow_succ']; congr 1; omega
  have tpos : 2 ≤ t := by
    have : 257^1 ≤ t := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using (show 2 ≤ 257^1 by decide).trans this
  have twiceY : ((1+257^e)/2)*2=1+257^e := by
    apply Nat.div_mul_cancel
    obtain ⟨h,hh⟩ := (hzo.pow : Odd (257^e))
    omega
  have bal : (257*t+1)*(u+1)*(v+1) = 280*t*u*v := by
    rw [←te, Nat.add_comm (257^e) 1, ←twiceY, ur, vs]
    change 64*((1+257^e)/2)*r*s = 256*t*u*v at E
    nlinarith only [E]
  have rule (bad : 515*(u+1)*(v+1)<560*u*v) : False := by
    have le : 2*(257*t+1) ≤ 515*t := by omega
    have cmp := Nat.mul_le_mul_right ((u+1)*(v+1)) le
    have strict := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<t)
    nlinarith only [cmp,strict,bal]
  by_cases vsmall : v=13
  · subst v
    have u₀ : 79 ≤ u := by omega
    by_cases usmall : u=79
    · subst u; omega
    have u₁ : 109 ≤ u := by omega
    apply rule
    omega
  · have v₁ : 55≤v := by omega
    have u₁ : 19≤u := by omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le u₁
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le v₁
    apply rule
    rw [hi,hk]
    nlinarith only [Nat.zero_le i,Nat.zero_le k,Nat.zero_le (i*k)]


/-- Lucas certificates factor the predecessor into prime powers. The test
exponent for each distinct prime factor is checked by modular powering. -/
private theorem prime_certificate {p a : ℕ} (fs : List (ℕ × ℕ))
    (decomp : p-1 = (fs.map (fun f => f.1 ^ f.2)).prod)
    (full : (a : ZMod p)^(p-1)=1)
    (primes : ∀ f ∈ fs, f.1.Prime)
    (tests : ∀ f ∈ fs, (a : ZMod p)^((p-1)/f.1)≠1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) full
  intro q qp hq
  rw [decomp] at hq
  obtain ⟨x,hx,hd⟩ := (Prime.dvd_prod_iff qp.prime).mp hq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  have avoid := tests f hf
  have eq := (Nat.prime_dvd_prime_iff_eq qp (primes f hf)).mp (qp.dvd_of_dvd_pow hd)
  simpa [eq] using avoid

private theorem seed_residue {p b k : ℕ} (h : (b : ZMod p)^k = -1) :
    p ∣ b^k+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  rw [h]
  ring


/-- Propagate membership along a finite prime-factor trail. The trailing
vertex has a forbidden residue, which excludes the starting vertex. -/
private theorem bad_trail {P : Finset ℕ} {z p bad : ℕ} (xs : List ℕ)
    (res : ∀ x∈P, x%3=1)
    (close : ∀ x∈P, ∀ q, q.Prime → q≠2 → q≠5 → q≠7 → q≠z → q ∣ x+1 → q∈P)
    (pr : ∀ x∈xs, Nat.Prime x)
    (links : (p::xs).IsChain (fun x q => q≠2 ∧ q≠5 ∧ q≠7 ∧ q≠z ∧ q∣x+1))
    (last : bad∈p::xs) (no : bad%3≠1) : p∉P := by
  intro hp
  have all_in : ∀ x∈p::xs, x∈P := by
    clear last no
    induction xs generalizing p with
    | nil => simpa using hp
    | cons q xs ih =>
      obtain ⟨step,sub⟩ := List.isChain_cons_cons.mp links
      have hq := close p hp q (pr q (by simp)) step.1 step.2.1 step.2.2.1 step.2.2.2.1 step.2.2.2.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih (fun y hy => pr y (List.mem_cons_of_mem _ hy)) sub hq x hx
  exact no (res bad (all_in bad last))

private theorem layer_of_residue {e k : ℕ} (hit : e%(2*2^k)=2^k) :
    ∃ m, Odd m ∧ e=2^k*m := by
  let h := e/(2*2^k)
  have q := Nat.mod_add_div e (2*2^k)
  rw [hit] at q
  refine ⟨2*h+1,⟨h,rfl⟩,?_⟩
  dsimp [h]
  nlinarith only [q]

private theorem rough_of_avoids {d : ℕ} (ho : Odd d) (h3 : ¬3∣d)
    (avoid : ∀ t ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ), ¬t∣d) :
    ∀ t, Nat.Prime t → t∣d → 37≤t := by
  intro t hp ht
  by_contra! small
  have scan : ∀ i : Fin 37, Nat.Prime i.val → i.val = 2 ∨ i.val = 3 ∨
      i.val∈({5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide
  rcases scan ⟨t,small⟩ hp with h | h | h
  · change t=2 at h; subst t
    obtain ⟨m,hm⟩ := ho; omega
  · exact h3 (h ▸ ht)
  · exact avoid t h ht

private theorem next_two {e b : ℕ} (hb : b∣e) (cut : e%(2*b)≠b) : 2*b∣e := by
  obtain ⟨m,rfl⟩ := hb
  rw [Nat.mul_comm 2 b, Nat.mul_mod_mul_left] at cut
  have odd : m%2 ≠ 1 := by intro h; simp [h] at cut
  obtain ⟨k,hk⟩ : 2 ∣ m := by omega
  exact ⟨k,by rw [hk];ring⟩

private theorem prime_59393 : Nat.Prime 59393 := by
  apply prime_certificate (a:=5) [(2,11), (29,1)] (by decide) (by change (5:ZMod 59393)^59392=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_61681 : Nat.Prime 61681 := by
  apply prime_certificate (a:=29) [(2,4), (3,1), (5,1), (257,1)] (by decide) (by change (29:ZMod 61681)^61680=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_certificate (a:=3) [(2,16)] (by decide) (by change (3:ZMod 65537)^65536=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl; norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl; norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide

private theorem prime_114577 : Nat.Prime 114577 := by
  apply prime_certificate (a:=15) [(2,4), (3,1), (7,1), (11,1), (31,1)] (by decide) (by change (15:ZMod 114577)^114576=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_114689 : Nat.Prime 114689 := by
  apply prime_certificate (a:=3) [(2,14), (7,1)] (by decide) (by change (3:ZMod 114689)^114688=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_163841 : Nat.Prime 163841 := by
  apply prime_certificate (a:=3) [(2,15), (5,1)] (by decide) (by change (3:ZMod 163841)^163840=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_184417 : Nat.Prime 184417 := by
  apply prime_certificate (a:=10) [(2,5), (3,1), (17,1), (113,1)] (by decide) (by change (10:ZMod 184417)^184416=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_229153 : Nat.Prime 229153 := by
  apply prime_certificate (a:=15) [(2,5), (3,1), (7,1), (11,1), (31,1)] (by decide) (by change (15:ZMod 229153)^229152=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_290657 : Nat.Prime 290657 := by
  apply prime_certificate (a:=3) [(2,5), (31,1), (293,1)] (by decide) (by change (3:ZMod 290657)^290656=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_319489 : Nat.Prime 319489 := by
  apply prime_certificate (a:=23) [(2,13), (3,1), (13,1)] (by decide) (by change (23:ZMod 319489)^319488=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_354689 : Nat.Prime 354689 := by
  apply prime_certificate (a:=3) [(2,7), (17,1), (163,1)] (by decide) (by change (3:ZMod 354689)^354688=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_383521 : Nat.Prime 383521 := by
  apply prime_certificate (a:=11) [(2,5), (3,1), (5,1), (17,1), (47,1)] (by decide) (by change (11:ZMod 383521)^383520=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_786433 : Nat.Prime 786433 := by
  apply prime_certificate (a:=10) [(2,18), (3,1)] (by decide) (by change (10:ZMod 786433)^786432=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_4169729 : Nat.Prime 4169729 := by
  apply prime_certificate (a:=3) [(2,13), (509,1)] (by decide) (by change (3:ZMod 4169729)^4169728=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_11272193 : Nat.Prime 11272193 := by
  apply prime_certificate (a:=3) [(2,18), (43,1)] (by decide) (by change (3:ZMod 11272193)^11272192=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_15790321 : Nat.Prime 15790321 := by
  apply prime_certificate (a:=19) [(2,4), (3,2), (5,1), (7,1), (13,1), (241,1)] (by decide) (by change (19:ZMod 15790321)^15790320=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_26214401 : Nat.Prime 26214401 := by
  apply prime_certificate (a:=3) [(2,20), (5,2)] (by decide) (by change (3:ZMod 26214401)^26214400=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_124665857 : Nat.Prime 124665857 := by
  apply prime_certificate (a:=3) [(2,14), (7,1), (1087,1)] (by decide) (by change (3:ZMod 124665857)^124665856=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_308761441 : Nat.Prime 308761441 := by
  apply prime_certificate (a:=17) [(2,5), (3,1), (5,1), (13,1), (49481,1)] (by decide) (by change (17:ZMod 308761441)^308761440=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_330301441 : Nat.Prime 330301441 := by
  apply prime_certificate (a:=22) [(2,20), (3,2), (5,1), (7,1)] (by decide) (by change (22:ZMod 330301441)^330301440=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_409993217 : Nat.Prime 409993217 := by
  apply prime_certificate (a:=3) [(2,20), (17,1), (23,1)] (by decide) (by change (3:ZMod 409993217)^409993216=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_715128833 : Nat.Prime 715128833 := by
  apply prime_certificate (a:=3) [(2,21), (11,1), (31,1)] (by decide) (by change (3:ZMod 715128833)^715128832=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_443353 : Nat.Prime 443353 := by
  apply prime_certificate (a:=10) [(2,3), (3,1), (7,2), (13,1), (29,1)] (by decide) (by change (10:ZMod 443353)^443352=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_1778732237 : Nat.Prime 1778732237 := by
  apply prime_certificate (a:=2) [(2,2), (17,1), (59,1), (443353,1)] (by decide) (by change (2:ZMod 1778732237)^1778732236=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_443353 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_2139127681 : Nat.Prime 2139127681 := by
  apply prime_certificate (a:=14) [(2,7), (3,1), (5,1), (17,1), (65537,1)] (by decide) (by change (14:ZMod 2139127681)^2139127680=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply prime_certificate (a:=23) [(2,8), (3,1), (5,1), (17,1), (65537,1)] (by decide) (by change (23:ZMod 4278255361)^4278255360=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_17787322369 : Nat.Prime 17787322369 := by
  apply prime_certificate (a:=7) [(2,16), (3,2), (53,1), (569,1)] (by decide) (by change (7:ZMod 17787322369)^17787322368=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_3299941 : Nat.Prime 3299941 := by
  apply prime_certificate (a:=2) [(2,2), (3,5), (5,1), (7,1), (97,1)] (by decide) (by change (2:ZMod 3299941)^3299940=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_43717618369 : Nat.Prime 43717618369 := by
  apply prime_certificate (a:=7) [(2,6), (3,2), (23,1), (3299941,1)] (by decide) (by change (7:ZMod 43717618369)^43717618368=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_3299941 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_52556480513 : Nat.Prime 52556480513 := by
  apply prime_certificate (a:=3) [(2,14), (1709,1), (1877,1)] (by decide) (by change (3:ZMod 52556480513)^52556480512=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_796870574081 : Nat.Prime 796870574081 := by
  apply prime_certificate (a:=11) [(2,20), (5,1), (7,1), (21713,1)] (by decide) (by change (11:ZMod 796870574081)^796870574080=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_1060999004161 : Nat.Prime 1060999004161 := by
  apply prime_certificate (a:=7) [(2,19), (3,2), (5,1), (44971,1)] (by decide) (by change (7:ZMod 1060999004161)^1060999004160=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_146477 : Nat.Prime 146477 := by
  apply prime_certificate (a:=2) [(2,2), (11,1), (3329,1)] (by decide) (by change (2:ZMod 146477)^146476=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_6115414751 : Nat.Prime 6115414751 := by
  apply prime_certificate (a:=19) [(2,1), (5,3), (167,1), (146477,1)] (by decide) (by change (19:ZMod 6115414751)^6115414750=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_146477 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_150292432920577 : Nat.Prime 150292432920577 := by
  apply prime_certificate (a:=5) [(2,13), (3,1), (6115414751,1)] (by decide) (by change (5:ZMod 150292432920577)^150292432920576=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_6115414751 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply prime_certificate (a:=3) [(2,4), (11,1), (1913,1), (8707,1)] (by decide) (by change (3:ZMod 2931542417)^2931542416=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply prime_certificate (a:=17) [(2,4), (3,1), (5,1), (23,1), (89,1), (353,1), (397,1), (683,1), (2113,1), (2931542417,1)] (by decide) (by change (17:ZMod 291280009243618888211558641)^291280009243618888211558640=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2931542417 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_115903 : Nat.Prime 115903 := by
  apply prime_certificate (a:=3) [(2,1), (3,2), (47,1), (137,1)] (by decide) (by change (3:ZMod 115903)^115902=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_22253377 : Nat.Prime 22253377 := by
  apply prime_certificate (a:=5) [(2,6), (3,1), (115903,1)] (by decide) (by change (5:ZMod 22253377)^22253376=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_115903 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply prime_certificate (a:=22) [(2,5), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by change (22:ZMod 9864985215783886392970452961)^9864985215783886392970452960=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | exact prime_22253377 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply prime_certificate (a:=22) [(2,6), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by change (22:ZMod 19729970431567772785940905921)^19729970431567772785940905920=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | exact prime_22253377 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply prime_certificate (a:=23) [(2,7), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by change (23:ZMod 39459940863135545571881811841)^39459940863135545571881811840=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | exact prime_22253377 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply prime_certificate (a:=47) [(2,8), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by change (47:ZMod 78919881726271091143763623681)^78919881726271091143763623680=1; reduce_mod_char)
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_65537 | exact prime_22253377 | norm_num
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem binary_sieve_17 {P : Finset ℕ} {d : ℕ}
    (res : ∀ x∈P, x%3=1)
    (close : ∀ x∈P, ∀ q, q.Prime → q≠2 → q≠5 → q≠7 → q≠17 → q ∣ x+1 → q∈P)
    (give : ∀ t p, t∣d → p.Prime → p≠17 → p∣2^(4*t)+1 → p∈P)
    : ∀ t∈({5,7,11,13,17,19,23,29,31} : Finset ℕ), ¬ t∣d := by
  intro t ht h
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := give 5 61681 h prime_61681 (by decide)
      (seed_residue (by change (2:ZMod 61681)^20 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=61681) (bad:=29) [30841, 2203, 29] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | norm_num
  · have seed := give 7 15790321 h prime_15790321 (by decide)
      (seed_residue (by change (2:ZMod 15790321)^28 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=15790321) (bad:=1361) [1361] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 11 353 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 353)^44 = -1; reduce_mod_char))
    exact (by decide : 353%3≠1) (res _ seed)
  · have seed := give 13 308761441 h prime_308761441 (by decide)
      (seed_residue (by change (2:ZMod 308761441)^52 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=308761441) (bad:=11) [11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 17 354689 h prime_354689 (by decide)
      (seed_residue (by change (2:ZMod 354689)^68 = -1; reduce_mod_char))
    exact (by decide : 354689%3≠1) (res _ seed)
  · have seed := give 19 1217 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 1217)^76 = -1; reduce_mod_char))
    exact (by decide : 1217%3≠1) (res _ seed)
  · have seed := give 23 291280009243618888211558641 h prime_291280009243618888211558641 (by decide)
      (seed_residue (by change (2:ZMod 291280009243618888211558641)^92 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=291280009243618888211558641) (bad:=11) [11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 29 59393 h prime_59393 (by decide)
      (seed_residue (by change (2:ZMod 59393)^116 = -1; reduce_mod_char))
    exact (by decide : 59393%3≠1) (res _ seed)
  · have seed := give 31 290657 h prime_290657 (by decide)
      (seed_residue (by change (2:ZMod 290657)^124 = -1; reduce_mod_char))
    exact (by decide : 290657%3≠1) (res _ seed)

private theorem binary_sieve_257 {P : Finset ℕ} {d : ℕ}
    (res : ∀ x∈P, x%3=1)
    (close : ∀ x∈P, ∀ q, q.Prime → q≠2 → q≠5 → q≠7 → q≠257 → q ∣ x+1 → q∈P)
    (give : ∀ t p, t∣d → p.Prime → p≠257 → p∣2^(8*t)+1 → p∈P)
    : ∀ t∈({5,7,11,13,17,19,23,29,31} : Finset ℕ), ¬ t∣d := by
  intro t ht h
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := give 5 4278255361 h prime_4278255361 (by decide)
      (seed_residue (by change (2:ZMod 4278255361)^40 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=4278255361) (bad:=101) [2139127681, 101] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact prime_2139127681 | norm_num
  · have seed := give 7 5153 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 5153)^56 = -1; reduce_mod_char))
    exact (by decide : 5153%3≠1) (res _ seed)
  · have seed := give 11 229153 h prime_229153 (by decide)
      (seed_residue (by change (2:ZMod 229153)^88 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=229153) (bad:=59) [114577, 59] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact prime_114577 | norm_num
  · have seed := give 13 78919881726271091143763623681 h prime_78919881726271091143763623681 (by decide)
      (seed_residue (by change (2:ZMod 78919881726271091143763623681)^104 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=78919881726271091143763623681) (bad:=11) [39459940863135545571881811841, 19729970431567772785940905921, 9864985215783886392970452961, 11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_39459940863135545571881811841 | exact prime_19729970431567772785940905921 | exact prime_9864985215783886392970452961 | norm_num
  · have seed := give 17 383521 h prime_383521 (by decide)
      (seed_residue (by change (2:ZMod 383521)^136 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=383521) (bad:=113) [113] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 19 27361 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 27361)^152 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=27361) (bad:=11) [13681, 6841, 11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | norm_num
  · have seed := give 23 43717618369 h prime_43717618369 (by decide)
      (seed_residue (by change (2:ZMod 43717618369)^184 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=43717618369) (bad:=17) [17] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 29 929 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 929)^232 = -1; reduce_mod_char))
    exact (by decide : 929%3≠1) (res _ seed)
  · have seed := give 31 8929 h (by norm_num) (by decide)
      (seed_residue (by change (2:ZMod 8929)^248 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=8929) (bad:=47) [47] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num

private theorem core_sieve_17 {P : Finset ℕ} {e : ℕ}
    (res : ∀ x∈P, x%3=1)
    (close : ∀ x∈P, ∀ q, q.Prime → q≠2 → q≠5 → q≠7 → q≠17 → q ∣ x+1 → q∈P)
    (give : ∀ k p, e%(2*2^k)=2^k → p.Prime → p≠2 → p∣17^(2^k)+1 → p∈P)
    (collision : 19∈P → 79∈P → False)
    : ∀ t∈({2,3,4,5,6,7,8,11,12,13,14,16,17,19} : Finset ℕ), e%(2*2^t)≠2^t := by
  intro t ht h
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := give 2 41761 h (by norm_num) (by decide) (seed_residue (by change (17:ZMod 41761)^4 = -1; reduce_mod_char))
    have p19 := close _ seed 19 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    have p157 := close _ seed 157 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    have p79 := close _ p157 79 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact collision p19 p79
  · have seed := give 3 184417 h prime_184417 (by decide)
      (seed_residue (by change (17:ZMod 184417)^8 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=184417) (bad:=41) [41] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 4 257 h (by norm_num) (by decide)
      (seed_residue (by change (17:ZMod 257)^16 = -1; reduce_mod_char))
    exact (by decide : 257%3≠1) (res _ seed)
  · have seed := give 5 1409 h (by norm_num) (by decide)
      (seed_residue (by change (17:ZMod 1409)^32 = -1; reduce_mod_char))
    exact (by decide : 1409%3≠1) (res _ seed)
  · have seed := give 6 769 h (by norm_num) (by decide)
      (seed_residue (by change (17:ZMod 769)^64 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=769) (bad:=11) [11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 7 3329 h (by norm_num) (by decide)
      (seed_residue (by change (17:ZMod 3329)^128 = -1; reduce_mod_char))
    exact (by decide : 3329%3≠1) (res _ seed)
  · have seed := give 8 150292432920577 h prime_150292432920577 (by decide)
      (seed_residue (by change (17:ZMod 150292432920577)^256 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=150292432920577) (bad:=5717) [5717] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 11 52556480513 h prime_52556480513 (by decide)
      (seed_residue (by change (17:ZMod 52556480513)^2048 = -1; reduce_mod_char))
    exact (by decide : 52556480513%3≠1) (res _ seed)
  · have seed := give 12 4169729 h prime_4169729 (by decide)
      (seed_residue (by change (17:ZMod 4169729)^4096 = -1; reduce_mod_char))
    exact (by decide : 4169729%3≠1) (res _ seed)
  · have seed := give 13 65537 h prime_65537 (by decide)
      (seed_residue (by change (17:ZMod 65537)^8192 = -1; reduce_mod_char))
    exact (by decide : 65537%3≠1) (res _ seed)
  · have seed := give 14 17787322369 h prime_17787322369 (by decide)
      (seed_residue (by change (17:ZMod 17787322369)^16384 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=17787322369) (bad:=1778732237) [1778732237] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; first | exact prime_1778732237 | norm_num
  · have seed := give 16 1060999004161 h prime_1060999004161 (by decide)
      (seed_residue (by change (17:ZMod 1060999004161)^65536 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=1060999004161) (bad:=11) [109, 11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | norm_num
  · have seed := give 17 330301441 h prime_330301441 (by decide)
      (seed_residue (by change (17:ZMod 330301441)^131072 = -1; reduce_mod_char))
    apply bad_trail (z:=17) (p:=330301441) (bad:=251) [251] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 19 796870574081 h prime_796870574081 (by decide)
      (seed_residue (by change (17:ZMod 796870574081)^524288 = -1; reduce_mod_char))
    exact (by decide : 796870574081%3≠1) (res _ seed)

private theorem core_sieve_257 {P : Finset ℕ} {e : ℕ}
    (res : ∀ x∈P, x%3=1)
    (close : ∀ x∈P, ∀ q, q.Prime → q≠2 → q≠5 → q≠7 → q≠257 → q ∣ x+1 → q∈P)
    (give : ∀ k p, e%(2*2^k)=2^k → p.Prime → p≠2 → p∣257^(2^k)+1 → p∈P)
    : ∀ t∈({2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20} : Finset ℕ), e%(2*2^t)≠2^t := by
  intro t ht h
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := give 2 17 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 17)^4 = -1; reduce_mod_char))
    exact (by decide : 17%3≠1) (res _ seed)
  · have seed := give 3 1601 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 1601)^8 = -1; reduce_mod_char))
    exact (by decide : 1601%3≠1) (res _ seed)
  · have seed := give 4 25409 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 25409)^16 = -1; reduce_mod_char))
    exact (by decide : 25409%3≠1) (res _ seed)
  · have seed := give 5 65537 h prime_65537 (by decide)
      (seed_residue (by change (257:ZMod 65537)^32 = -1; reduce_mod_char))
    exact (by decide : 65537%3≠1) (res _ seed)
  · have seed := give 6 769 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 769)^64 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=769) (bad:=11) [11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 7 7681 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 7681)^128 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=7681) (bad:=23) [23] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 8 25601 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 25601)^256 = -1; reduce_mod_char))
    exact (by decide : 25601%3≠1) (res _ seed)
  · have seed := give 9 40961 h (by norm_num) (by decide)
      (seed_residue (by change (257:ZMod 40961)^512 = -1; reduce_mod_char))
    exact (by decide : 40961%3≠1) (res _ seed)
  · have seed := give 11 114689 h prime_114689 (by decide)
      (seed_residue (by change (257:ZMod 114689)^2048 = -1; reduce_mod_char))
    exact (by decide : 114689%3≠1) (res _ seed)
  · have seed := give 12 319489 h prime_319489 (by decide)
      (seed_residue (by change (257:ZMod 319489)^4096 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=319489) (bad:=743) [743] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 13 124665857 h prime_124665857 (by decide)
      (seed_residue (by change (257:ZMod 124665857)^8192 = -1; reduce_mod_char))
    exact (by decide : 124665857%3≠1) (res _ seed)
  · have seed := give 14 163841 h prime_163841 (by decide)
      (seed_residue (by change (257:ZMod 163841)^16384 = -1; reduce_mod_char))
    exact (by decide : 163841%3≠1) (res _ seed)
  · have seed := give 15 11272193 h prime_11272193 (by decide)
      (seed_residue (by change (257:ZMod 11272193)^32768 = -1; reduce_mod_char))
    exact (by decide : 11272193%3≠1) (res _ seed)
  · have seed := give 16 786433 h prime_786433 (by decide)
      (seed_residue (by change (257:ZMod 786433)^65536 = -1; reduce_mod_char))
    apply bad_trail (z:=257) (p:=786433) (bad:=11) [11] res close ?_ (by decide) (by decide) (by decide) seed
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; norm_num
  · have seed := give 17 409993217 h prime_409993217 (by decide)
      (seed_residue (by change (257:ZMod 409993217)^131072 = -1; reduce_mod_char))
    exact (by decide : 409993217%3≠1) (res _ seed)
  · have seed := give 18 26214401 h prime_26214401 (by decide)
      (seed_residue (by change (257:ZMod 26214401)^262144 = -1; reduce_mod_char))
    exact (by decide : 26214401%3≠1) (res _ seed)
  · have seed := give 20 715128833 h prime_715128833 (by decide)
      (seed_residue (by change (257:ZMod 715128833)^1048576 = -1; reduce_mod_char))
    exact (by decide : 715128833%3≠1) (res _ seed)

/-- The 17-core case after the binary and repeated-prime exponent sieves. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ d e u v r s : ℕ, ∀ T : Finset ℕ,
    37≤d → (∀ t, Nat.Prime t → t∣d → 37≤t) → Odd d → ¬17∣d →
    2≤e → 512∣e → (∀ k∈({11,12,13,14,16,17,19} : Finset ℕ), e%(2*2^k)≠2^k) →
    let X := (2^(4*d)+1)/17
    let Y := (1+17^e)/2
    Squarefree (X*Y) → (∀ p∈(X*Y).primeFactors, p%3=1) →
    u.Prime → v.Prime → u≠v → u%30=19 → v%42=13 → (79≤u ∨ 97≤v) →
    u+1=5*r → v+1=7*s → u∉T → v∉T →
    (∀ q∈T, q.Prime ∧ q≠7 ∧ q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1) →
    64*X*Y*r*s*(∏ q∈T, (q+1)) = 2^(4*d)*17^(e-1)*u*v*(∏ q∈T,q) →
    4*d≤A

/-- The 257-core case after the binary and repeated-prime exponent sieves. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ d e u v r s : ℕ, ∀ T : Finset ℕ,
    37≤d → (∀ t, Nat.Prime t → t∣d → 37≤t) → Odd d → ¬257∣d →
    2≤e → 1024∣e → (∀ k∈({11,12,13,14,15,16,17,18,20} : Finset ℕ), e%(2*2^k)≠2^k) →
    let X := (2^(8*d)+1)/257
    let Y := (1+257^e)/2
    Squarefree (X*Y) → (∀ p∈(X*Y).primeFactors, p%3=1) →
    u.Prime → v.Prime → u≠v → u%30=19 → v%42=13 → (79≤u ∨ 97≤v) →
    u+1=5*r → v+1=7*s → u∉T → v∉T →
    (∀ q∈T, q.Prime ∧ q≠7 ∧ q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1) →
    64*X*Y*r*s*(∏ q∈T, (q+1)) = 2^(8*d)*257^(e-1)*u*v*(∏ q∈T,q) →
    8*d≤A

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1.H2 := by
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩
  refine ⟨max A₁ A₂,?_⟩
  intro j d z e u v r s T pair odd d3 dz he e4
  dsimp only
  intro sqf sres up vp ne u30 v42 large ur vs uT vT ts E
  let P := insert u (insert v T)
  have zp : z.Prime := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have zformula : z=2^j+1 := by rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨seeds,close⟩ := ledger zp up vp (fun q hq => (ts q hq).1) ur vs E
  have res (x) (hx : x∈P) : x%3=1 := by
    rcases mem_insert.mp hx with rfl | hx
    · omega
    rcases mem_insert.mp hx with rfl | hx
    · omega
    exact (ts x hx).2.2.1
  have bin (t p) (dt : t∣d) (pr : Nat.Prime p) (pz : p≠z) (dv : p∣2^(j*t)+1)
      : p∈P := by
    have p2 : p≠2 := by
      rintro rfl
      have tj : t≠0 := by rintro rfl; simp at dt; subst d; simp at odd
      have jj : j≠0 := by rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      have power : 2∣2^(j*t) := dvd_pow_self _ (Nat.mul_ne_zero jj tj)
      omega
    exact seeds p pr p2 pz (dvd_mul_of_dvd_left (binary_hit zformula zp odd dt pr pz dv) _)
  have co (k p) (ek : e%(2*2^k)=2^k) (pr : Nat.Prime p) (p2 : p≠2) (dv : p∣z^(2^k)+1) : p∈P := by
    have zo : Odd z := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
    have pz : p ≠ z := by
      rintro rfl
      have d0 : p ∣ p^(2^k) := dvd_pow_self _ (by positivity)
      have : p ∣ 1 := (Nat.dvd_add_iff_right d0).mpr dv
      exact pr.not_dvd_one this
    exact seeds p pr p2 pz (dvd_mul_of_dvd_right (core_hit zo pr p2 (layer_of_residue ek) dv) _)
  have unit : d≠1 := by
    rintro rfl
    exact no_unit pair he up vp u30 v42 large ur vs (fun p hp => ⟨(ts p hp).1,(ts p hp).2.2.1⟩)
      (by simpa only [mul_one] using E)
  have dpos : 0<d := by obtain ⟨t,ht⟩ := odd; omega
  have large_d (rd : ∀ t, Nat.Prime t → t∣d → 37≤t) : 37≤d :=
    (rd d.minFac (Nat.minFac_prime unit) (Nat.minFac_dvd d)).trans (Nat.le_of_dvd dpos (Nat.minFac_dvd d))
  have collision (p19 : 19∈P) (p79 : 79∈P) : False := by
    have src {p : ℕ} (hp : p∈P) (hpv : p≠v) (hit : 5∣p+1) : p=u := by
      rcases mem_insert.mp hp with h|hp
      · exact h
      rcases mem_insert.mp hp with h|hp
      · exact (hpv h).elim
      exact ((ts p hp).2.2.2.1 hit).elim
    have one := src p19 (by omega) (by decide)
    have two := src p79 (by omega) (by decide)
    omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have rd := rough_of_avoids odd d3 (binary_sieve_17 res close bin)
    have layers := core_sieve_17 res close co collision
    have deep : 512∣e := by
      have d3 : 8∣e := next_two (b:=4) e4 (layers 2 (by decide))
      have d4 : 16∣e := next_two (b:=8) d3 (layers 3 (by decide))
      have d5 : 32∣e := next_two (b:=16) d4 (layers 4 (by decide))
      have d6 : 64∣e := next_two (b:=32) d5 (layers 5 (by decide))
      have d7 : 128∣e := next_two (b:=64) d6 (layers 6 (by decide))
      have d8 : 256∣e := next_two (b:=128) d7 (layers 7 (by decide))
      exact next_two (b:=256) d8 (layers 8 (by decide))
    apply (h₁ d e u v r s T (large_d rd) rd odd dz he deep ?_ sqf sres up vp ne u30 v42 large ur vs uT vT ts E).trans (le_max_left ..)
    intro k hk
    exact layers k ((by decide : ({11,12,13,14,16,17,19} : Finset ℕ) ⊆ {2,3,4,5,6,7,8,11,12,13,14,16,17,19}) hk)
  · have rd := rough_of_avoids odd d3 (binary_sieve_257 res close bin)
    have layers := core_sieve_257 res close co
    have deep : 1024∣e := by
      have d3 : 8∣e := next_two (b:=4) e4 (layers 2 (by decide))
      have d4 : 16∣e := next_two (b:=8) d3 (layers 3 (by decide))
      have d5 : 32∣e := next_two (b:=16) d4 (layers 4 (by decide))
      have d6 : 64∣e := next_two (b:=32) d5 (layers 5 (by decide))
      have d7 : 128∣e := next_two (b:=64) d6 (layers 6 (by decide))
      have d8 : 256∣e := next_two (b:=128) d7 (layers 7 (by decide))
      have d9 : 512∣e := next_two (b:=256) d8 (layers 8 (by decide))
      exact next_two (b:=512) d9 (layers 9 (by decide))
    apply (h₂ d e u v r s T (large_d rd) rd odd dz he deep ?_ sqf sres up vp ne u30 v42 large ur vs uT vT ts E).trans (le_max_right ..)
    intro k hk
    exact layers k ((by decide : ({11,12,13,14,15,16,17,18,20} : Finset ℕ) ⊆ {2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20}) hk)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1_H2_R1

