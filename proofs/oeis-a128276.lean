import OMAStatements.S_oeis_a128276

open OMA.S_oeis_a128276
namespace Cd

abbrev GoodPairs (n : ℕ) := ∀ d e : ℕ, d*e=n → Nat.Prime (d+e)

lemma goodI {m : ℕ} (h : GoodPairs (2*m)) : Good m := by
  intro d hd
  exact h _ _ (Nat.mul_div_cancel' hd)

lemma goodE {m : ℕ} (hpos : 0 < m) (h : Good m) : GoodPairs (2*m) := by
  intro d e hde
  have hd : d ∣ 2*m := ⟨e,hde.symm⟩
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  simpa only [← hde,Nat.mul_div_cancel_left _ hp] using h d hd

lemma avoid {p N : ℕ} (hp : p.Prime) (he : 2 ∣ N) (hs : Squarefree N) : ∃ x : ℕ, ¬p ∣ x ∧ ∀ d e : ℕ, d*e=N → ¬p ∣ d*x+e := by
  by_cases h : p ∣ N
  · refine ⟨1,hp.not_dvd_one,?_⟩
    rintro d e rfl hd
    rw [mul_one] at hd
    have both : p ∣ d ∧ p ∣ e := by
      rcases hp.dvd_mul.mp h with h|h
      · exact ⟨h,(Nat.dvd_add_iff_right h).mpr hd⟩
      · exact ⟨(Nat.dvd_add_iff_left h).mpr hd,h⟩
    apply hp.not_dvd_one
    simpa [(Nat.coprime_of_squarefree_mul hs).gcd_eq_one] using Nat.dvd_gcd both.1 both.2
  let : Fact p.Prime := ⟨hp⟩
  have hN : (N : ZMod p) ≠ 0 := fun hn => h ((ZMod.natCast_eq_zero_iff ..).mp hn)
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; rintro rfl; exact h he)
  let x := -z / (N : ZMod p)
  have hx : (N : ZMod p)*x = -z := by dsimp [x]; field_simp
  refine ⟨x.val, ?_, ?_⟩
  · intro hd
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [ZMod.natCast_zmod_val] at h0
    apply hz
    rw [h0,mul_zero,eq_comm,neg_eq_zero] at hx
    rw [hx]; exact IsSquare.zero
  · intro d e hde hd
    have h1 : (d : ZMod p)*e = N := by rw [← Nat.cast_mul,hde]
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    refine hz ⟨(e : ZMod p), ?_⟩
    linear_combination hx + x * h1 - (e : ZMod p)*h0

lemma extQ (hyp : PrimeKTuple) {N : ℕ} (hpos : 0<N) (he : 2 ∣ N) (hs : Squarefree N) : ∃ q > N, q.Prime ∧ GoodPairs (N*q) := by
  classical
  let I := Option {d // d ∈ N.divisors}
  let E := Fintype.equivFin I
  let a : I → ℕ := fun i => i.elim 1 Subtype.val
  let b : I → ℕ := fun i => i.elim 0 fun d => N/d.val
  have inf := hyp (Fintype.card I) (fun j => a (E.symm j)) (fun j => b (E.symm j)) (by
    intro j
    suffices ∀ i, 0 < a i from this (E.symm j)
    rintro (_|d)
    · exact Nat.zero_lt_one
    · exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.prop).1 hpos) (by
    intro p hp
    obtain ⟨x,hx,h⟩ := avoid hp he hs
    refine ⟨x,?_⟩
    intro hd
    obtain ⟨j,_,hj⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hd
    suffices H : ∀ i, ¬ p ∣ a i*x+b i from H (E.symm j) hj
    rintro (_|d)
    · simpa [a,b] using hx
    · exact h _ _ (Nat.mul_div_cancel' (Nat.mem_divisors.mp d.prop).1))
  obtain ⟨q,hforms,hq⟩ := inf.exists_gt N
  have H (i : I) : (a i*q+b i).Prime := by
    have hh := Set.mem_ofPred.mp hforms (E i)
    simpa only [Equiv.symm_apply_apply] using hh
  have qp : q.Prime := by simpa [a,b] using H none
  refine ⟨q,hq,qp,?_⟩
  have hh (d e : ℕ) (hde : d*e=N) : (d*q+e).Prime := by
    have hd : d ∣ N := ⟨e,hde.symm⟩
    have h1 := H (some ⟨d,Nat.mem_divisors.mpr ⟨hd,hpos.ne'⟩⟩)
    change (d*q+N/d).Prime at h1
    rwa [← hde,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hd hpos)] at h1
  intro d e hde
  have hdq : q ∣ d*e := hde ▸ dvd_mul_left _ _
  rcases qp.dvd_mul.mp hdq with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have heq : (t*e)*q=N*q := by simpa only [mul_assoc,mul_comm,mul_left_comm] using hde
    simpa only [mul_comm q t] using hh t e (Nat.mul_right_cancel qp.pos heq)
  · have heq : (t*d)*q=N*q := by simpa only [mul_assoc,mul_comm,mul_left_comm] using hde
    simpa only [mul_comm q t,add_comm d] using hh t d (Nat.mul_right_cancel qp.pos heq)

lemma existence (hyp : PrimeKTuple) (n : ℕ) : ∃ m, OddPrimeProduct n m ∧ Good m ∧ Squarefree (2*m) := by
  induction n with
  | zero =>
    refine ⟨1,⟨by decide,by simp⟩,goodI ?_, by simpa using Nat.squarefree_two⟩
    intro d e hde
    have hd : d ∣ 2 := ⟨e,by simpa using hde.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd d hd with rfl|rfl
    · have he : e = 2 := by simpa using hde
      subst e
      decide
    · have he : e = 1 := by omega
      subst e
      decide
  | succ n ih =>
    obtain ⟨m,⟨ho,hl⟩,_,hs⟩ := ih
    have hpos : 0 < m := by obtain ⟨k,hk⟩ := ho; omega
    obtain ⟨q,hq,qp,hgood⟩ := extQ hyp (by omega : 0<2*m) (dvd_mul_right 2 m) hs
    have hcop := qp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hq) (Nat.le_of_dvd (by omega) h))
    refine ⟨m*q,⟨ho.mul (qp.odd_of_ne_two (by omega)),?_⟩,goodI (by simpa only [mul_assoc] using hgood),?_⟩
    · have heq := (Nat.perm_primeFactorsList_mul hpos.ne' qp.ne_zero).length_eq
      simpa [Nat.primeFactorsList_prime qp,hl] using heq
    · rw [← mul_assoc, Nat.squarefree_mul hcop.symm]
      exact ⟨hs,(Nat.prime_iff.mp qp).squarefree⟩

lemma sorted {m : ℕ} (hm : OddPrimeProduct 5 m) (h : Good m) : ∃ a b c r q : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ r.Prime ∧ q.Prime ∧ 3 ≤ a ∧ a < b ∧ b < c ∧ c < r ∧ r < q ∧ a*b*c*r*q=m ∧ GoodPairs (2*m) := by
  obtain ⟨ho,len⟩ := hm
  have pos : 0 < m := by obtain ⟨k,hk⟩ := ho; omega
  have parts := goodE pos h
  have sf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p hp ⟨k,hk⟩
    have hh := parts p (2*p*k) (by rw [hk]; ring)
    have hd : p ∣ p+(2*p*k) := dvd_add (dvd_refl _) (by use 2*k; ring)
    rcases hh.eq_one_or_self_of_dvd p hd with hh | hh
    · exact hp.ne_one hh
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have pos' : 0 < 2*p*k := by have := hp.pos; positivity
      omega
  have nodup := (Nat.squarefree_iff_nodup_primeFactorsList pos.ne').mp sf
  have ord := (Nat.primeFactorsList_sorted m).pairwise
  have nums : ∀ u ∈ m.primeFactorsList, u.Prime ∧ u ∣ m := fun u hu => (Nat.mem_primeFactorsList pos.ne').mp hu
  have product := Nat.prod_primeFactorsList pos.ne'
  rcases L : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨r, _ | ⟨q, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp [L] at len
  simp only [L,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at nums
  rw [L] at nodup ord product
  simp [List.pairwise_cons] at nodup ord
  obtain ⟨⟨pa,da⟩,⟨pb,_⟩,⟨pc,_⟩,⟨pr,_⟩,pq,_⟩ := nums
  refine ⟨a,b,c,r,q,pa,pb,pc,pr,pq,?_,?_,?_,?_,?_,?_,parts⟩
  · have := pa.two_le
    by_contra! ha
    have he : a = 2 := by omega
    rw [he] at da
    obtain ⟨k,hk⟩ := ho
    obtain ⟨l,hl⟩ := da
    omega
  · grind
  · grind
  · grind
  · grind
  · simpa [mul_assoc] using product
end Cd

namespace T
open Cd

def divis : List ℕ → List ℕ
  | [] => [1]
  | p::ps => divis ps ++ (divis ps).map (p*·)

lemma dvd_divis (xs : List ℕ) (d : ℕ) (hd : d ∈ divis xs) : d ∣ xs.prod := by
  induction xs generalizing d with
  | nil => simpa [divis] using hd
  | cons x xs ih =>
    simp only [divis,List.mem_append,List.mem_map] at hd
    rcases hd with hd | ⟨y,hy,rfl⟩
    · exact (ih d hd).trans (dvd_mul_left _ _)
    · exact Nat.mul_dvd_mul_left _ (ih y hy)

def moduli : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
def allP := moduli ++ [127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229]
def table : List (Nat × Nat) := eval% moduli.map fun p => (p, (List.range p).foldr (fun j m => ((j^(p-2))%p) + 256*m) 0)

lemma table_bounds : ∀ t ∈ table, 2 ≤ t.1 ∧ t.1 ≤ 113 := by decide +kernel

def mask (N c p inv : Nat) (L : List Nat) :=
  let bad := L.foldl (fun m d =>
    let e := N/d
    let j := (p - (e * ((inv >>> (8*(d%p))) % 256)) % p) % p
    if (d*j+e)%p == 0 then m ||| (1 <<< j) else m) (if p ≤ c then 1 else 0)
  ((1 <<< p)-1) ^^^ bad

lemma mask_on {N c p inv z : ℕ} {L : List ℕ} (hp : 0 < p) (hn : p ≤ c → ¬p ∣ z)
    (H : ∀ d ∈ L, ¬p ∣ d*z+N/d) : (mask N c p inv L).testBit (z%p) = true := by
  let step := fun (m d : ℕ) =>
    let j := (p - (N/d * ((inv >>> (8*(d%p))) % 256)) % p) % p
    if (d*j+N/d)%p == 0 then m ||| (1 <<< j) else m
  have hf : ∀ (l : List ℕ) (s : ℕ), (∀ d ∈ l, ¬p ∣ d*z+N/d) → s.testBit (z%p) = false → (l.foldl step s).testBit (z%p) = false := by
    intro l; induction l with
    | nil => simp
    | cons d l ih =>
      intro s h hs
      apply ih _ (fun y hy => h y (by simp [hy]))
      dsimp [step]
      split
      · rename_i he
        rw [Nat.testBit_or,hs,Nat.one_shiftLeft,Nat.testBit_two_pow]
        simp only [Bool.false_or,decide_eq_false_iff_not]
        intro eq
        rw [eq] at he
        have hc := ((Nat.mod_modEq z p).mul_left d).add (Nat.ModEq.refl (N/d))
        exact h d (by simp) (Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm hc) (eq_of_beq he)))
      · exact hs
  have hs : (if p ≤ c then 1 else 0 : ℕ).testBit (z%p) = false := by
    split
    · rename_i hh
      change ((2^0 : Nat).testBit (z%p)) = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm (fun h => hn hh (Nat.dvd_of_mod_eq_zero h)))
    · simp
  change (((1 <<< p)-1) ^^^ (L.foldl step _)).testBit (z%p) = true
  rw [Nat.testBit_xor, hf L _ H hs, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp [Nat.mod_lt z hp]

def rep (w p n : ℕ) := ((2^(n*p)-1)/(2^p-1))*(w%2^p)
def geo (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^p*geo p n + 1

lemma geo_spec (p n : ℕ) : (2^p-1)*geo p n + 1 = 2^(n*p) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    have h : 1 ≤ (2:ℕ)^p := Nat.one_le_pow _ _ (by decide)
    calc
      _ = 2^p*((2^p-1)*geo p n)+((2^p-1)+1) := by simp only [geo]; ring
      _ = _ := by rw [Nat.sub_add_cancel h, Nat.succ_mul,pow_add,← ih]; ring

lemma rep_on {w p n z : ℕ} (hp : 0 < p) (hz : z < n*p) (ho : w.testBit (z%p) = true) : (rep w p n).testBit z = true := by
  have h : (2^p-1)*geo p n = 2^(n*p)-1 := by have := geo_spec p n; omega
  have hpos : 0 < 2^p-1 := by have := Nat.one_lt_two_pow hp.ne'; omega
  let b := w%2^p
  change (((2^(n*p)-1)/(2^p-1))*b).testBit z = true
  rw [← h, Nat.mul_div_cancel_left _ hpos]
  have hb : b < 2^p := Nat.mod_lt _ (by positivity)
  have hon : b.testBit (z%p) = true := by simp [b,Nat.testBit_mod_two_pow,Nat.mod_lt z hp,ho]
  clear h ho
  induction n generalizing z with
  | zero => simp at hz
  | succ n ih =>
    rw [geo,add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb]
    split
    · rename_i h; simpa [Nat.mod_eq_of_lt h] using hon
    · rename_i h
      apply ih
      · rw [Nat.succ_mul] at hz; omega
      · rwa [← Nat.mod_eq_sub_mod (by omega : p ≤ z)]

def stage (acc off hi p w : Nat) :=
  let v := off%p
  let n := (hi+v)/p+1
  acc &&& (rep w p n >>> v)

lemma stage_on {acc off hi p w i : ℕ} (hp : 0 < p) (hi' : i ≤ hi) (on : acc.testBit i = true) (hw : w.testBit ((off+i)%p) = true) : (stage acc off hi p w).testBit i = true := by
  rw [stage,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  refine ⟨on,rep_on hp ?_ ?_⟩
  · have h := Nat.mod_lt (hi+off%p) hp
    have he := Nat.mod_add_div (hi+off%p) p
    rw [Nat.succ_mul,Nat.mul_comm ((hi+off%p)/p)]
    omega
  · simpa only [Nat.mod_add_mod] using hw

def sieve (off hi : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t::ts, acc => if acc == 0 then 0 else sieve off hi ts (stage acc off hi t.1 t.2)

lemma sieve_on {off hi i : ℕ} (hl : i ≤ hi) (ts : List (ℕ × ℕ)) (H : ∀ t ∈ ts, 0 < t.1 ∧ t.2.testBit ((off+i)%t.1) = true) (acc : ℕ) (on : acc.testBit i = true) : (sieve off hi ts acc).testBit i = true := by
  induction ts generalizing acc with
  | nil => exact on
  | cons t ts ih =>
    have hn : acc ≠ 0 := by rintro rfl; simp at on
    simp only [sieve,beq_iff_eq,hn,if_false]
    have ht := H t (by simp)
    exact ih (fun u hu => H u (by simp [hu])) _ (stage_on ht.1 hl on ht.2)

def P : Nat := eval% allP.prod
def fac : Nat := eval% Nat.factorial 4500

set_option maxRecDepth 20000 in
lemma fac_eq : fac = Nat.factorial 4500 := by decide +kernel

def small (L : List Nat) (N z : Nat) :=
  L.any fun d => let s := d*z+N/d
                 let g := s.gcd P
                 decide (1 < g ∧ g < s) || (s == g && allP.any (fun p => decide (1 < p ∧ p < s ∧ s%p = 0)))

lemma small_no {L : List ℕ} {N z : ℕ} (H : ∀ d ∈ L, Nat.Prime (d*z+N/d)) : small L N z = false := by
  apply List.any_eq_false.mpr
  intro d hd hit
  let s := d*z+N/d
  have pp : s.Prime := H d hd
  rcases Bool.or_eq_true_iff.mp hit with g | p
  · obtain ⟨lo,hi⟩ := of_decide_eq_true g
    have := pp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left s P)
    change 1 < s.gcd P at lo
    change s.gcd P < s at hi
    omega
  · obtain ⟨t,_,ht⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp p).2
    obtain ⟨low,hi,h⟩ := of_decide_eq_true ht
    rcases pp.eq_one_or_self_of_dvd t (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega

def factor (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | k+1, d => if n < d*d then n else if n%d==0 then d else factor n k (d+1)

lemma factor_prime {q : ℕ} (qp : q.Prime) (fuel d : ℕ) (hd : 2≤d) : factor q fuel d = q := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    simp only [factor]
    split
    · rfl
    split
    · rename_i h
      exact (qp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero (eq_of_beq h))).resolve_left (by omega)
    · exact ih _ (by omega)

lemma minPair {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (rq : r < q) : (r*q).minFac = r := by
  have := rp.two_le
  have hp := Nat.minFac_prime (show r*q ≠ 1 by nlinarith)
  have hl := Nat.minFac_le_of_dvd rp.two_le (dvd_mul_right r q)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (r*q)) with h|h
  · exact (rp.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
  · have := (qp.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
    omega

lemma factor_pair {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (rq : r < q) (fuel d : ℕ) (hd : 2 ≤ d) (hr : d ≤ r) (room : r < d + fuel) : factor (r*q) fuel d = r := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    have hl := (Nat.mul_le_mul hr (hr.trans rq.le))
    rw [factor,if_neg (not_lt.mpr hl)]
    split
    · rename_i h
      have le := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero (eq_of_beq h))
      rw [minPair rp qp rq] at le; omega
    · rename_i h
      have : d ≠ r := by rintro rfl; simp at h
      exact ih _ (by omega) (by omega) (by omega)

def single (a b c z : Nat) : Bool :=
  z.gcd fac == 1 || (let N := 2*a*b*c
  let L := divis [2,a,b,c]
  let r := factor z 5000 2
  let q := z/r
  decide (r ≤ c ∨ q ≤ r) || small (L ++ L.map (r*·)) (r*N) q || decide (factor q 5000 2 ≠ q))

lemma forms {N z M : ℕ} (h : N*z=M) (H : GoodPairs M) {d : ℕ} (hd : d ∣ N) : Nat.Prime (d*z+N/d) := by
  apply H
  calc
    _ = d*(N/d)*z := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd,h]

lemma single_no {a b c r q : ℕ} (rp : r.Prime) (qp : q.Prime) (cr : c<r) (rq : r<q) (rmax : r≤4500) (H : GoodPairs (2*(a*b*c*r*q))) : single a b c (r*q) = false := by
  have hd := Nat.dvd_factorial rp.pos rmax
  rw [← fac_eq] at hd
  have hg : (r*q).gcd fac ≠ 1 := fun h => rp.not_dvd_one (h ▸ Nat.dvd_gcd (dvd_mul_right r q) hd)
  have hs : small (divis (r::[2,a,b,c])) (r*(2*a*b*c)) q = false := by
    apply small_no
    intro d hd
    apply forms (by ring : r*(2*a*b*c)*q = 2*(a*b*c*r*q)) H
    simpa [mul_assoc] using dvd_divis _ _ hd
  simp only [divis] at hs
  simp [single, hg, factor_pair rp qp rq 5000 2 (by decide) rp.two_le (by omega), Nat.mul_div_cancel_left _ rp.pos,not_le.mpr cr,not_le.mpr rq, factor_prime qp 5000 2 (by decide)]
  exact hs

def walk (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, i, m => m == 0 || f i
  | k+1, i, m => if m == 0 then true else
      let h := 2^k
      walk f k i (m % 2^h) && walk f k (i+h) (m >>> h)

lemma walk_sound {f : ℕ → Bool} (k i m j : ℕ) (hl : j < 2^k) (hon : m.testBit j = true) (H : walk f k i m = true) : f (i+j) = true := by
  have hm : m ≠ 0 := by rintro rfl; simp at hon
  induction k generalizing i m j with
  | zero =>
    have : j=0 := by simpa using hl
    simpa [walk,hm,this] using H
  | succ k ih =>
    simp only [walk,beq_iff_eq,hm,if_false,Bool.and_eq_true] at H
    by_cases hj : j < 2^k
    · have hb : (m % 2^(2^k)).testBit j = true := by simp [Nat.testBit_mod_two_pow,hj,hon]
      exact ih _ _ j hj hb H.1 (by rintro he; simp [he] at hb)
    · have hj' : j-2^k < 2^k := by rw [pow_succ] at hl; omega
      have he : 2^k+(j-2^k)=j := by omega
      have hb : (m >>> 2^k).testBit (j-2^k) = true := by rwa [Nat.testBit_shiftRight,he]
      simpa [Nat.add_assoc,he] using ih _ _ _ hj' hb H.2 (by rintro h; simp [h] at hb)

def block (a b c k : Nat) :=
  let off := c*c+1+k*262144
  let top := 2000000000/(a*b*c)
  let hi := min 262143 (top-off)
  let tbl := table.map fun (p,inv) => (p, mask (2*a*b*c) c p inv (divis [2,a,b,c]))
  let m := sieve off hi tbl ((1 <<< (hi+1))-1)
  walk (single a b c) 18 off m

def tri (a b c : Nat) := (List.range ((2000000000/(a*b*c) - (c*c+1))/262144+1)).all (block a b c)

lemma tri_no {a b c r q : ℕ} (rp : r.Prime) (qp : q.Prime) (cpos : 7 ≤ c) (cr : c<r) (rq : r<q) (abc : 105 ≤ a*b*c) (rmax : r≤4500) (bound : a*b*c*r*q ≤ 2000000000) (good : GoodPairs (2*(a*b*c*r*q))) (ok : tri a b c = true) : False := by
  let z := r*q
  let top := 2000000000/(a*b*c)
  let k := (z-(c*c+1))/262144
  let off := c*c+1+k*262144
  let i := (z-(c*c+1))%262144
  let hi := min 262143 (top-off)
  have zle : z ≤ top := (Nat.le_div_iff_mul_le (by omega : 0 < a*b*c)).mpr (by dsimp [z]; nlinarith only [bound])
  have zlo : c*c < z := Nat.mul_lt_mul_of_lt_of_lt cr (lt_trans cr rq)
  have splitz : off+i=z := by dsimp [off,i,k]; omega
  have ilt : i < 262144 := Nat.mod_lt _ (by decide)
  have ih : i ≤ hi := le_min (by omega) (by omega)
  have bk := List.all_eq_true.mp ok k (List.mem_range.mpr (by change k < (top-(c*c+1))/262144+1; dsimp [k]; omega))
  let N := 2*a*b*c
  let L := divis [2,a,b,c]
  let tbl := table.map fun (p,inv) => (p,mask N c p inv L)
  let m := sieve off hi tbl ((1 <<< (hi+1))-1)
  change walk (single a b c) 18 off m = true at bk
  have nz : N*z = 2*(a*b*c*r*q) := by dsimp [N,z]; ring
  have hh : ∀ t ∈ tbl, 0 < t.1 ∧ t.2.testBit ((off+i)%t.1) = true := by
    intro t ht
    obtain ⟨⟨p,inv⟩,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨pmin,pmax⟩ := table_bounds (p,inv) hp
    change 2 ≤ p at pmin
    change p ≤ 113 at pmax
    change 0 < p ∧ (mask N c p inv L).testBit ((off+i)%p) = true
    rw [splitz]
    refine ⟨by omega,mask_on (by omega) ?_ ?_⟩
    · intro pc pd
      have hh := Nat.minFac_le_of_dvd pmin pd
      change (r*q).minFac ≤ p at hh
      rw [minPair rp qp rq] at hh; omega
    · intro d hd hdiv
      have hdvd : d ∣ N := by simpa [N,mul_assoc] using dvd_divis [2,a,b,c] d hd
      rcases (forms nz good hdvd).eq_one_or_self_of_dvd p hdiv with he|he
      · omega
      · have eqn : (d*z)*(N/d) = 2*(a*b*c*r*q) := by calc
              _ = (d*(N/d))*z := by ring
              _ = _ := by rw [Nat.mul_div_cancel' hdvd,nz]
        have big := Nat.mul_le_mul (Nat.mul_le_mul abc (show 8≤r by omega)) (show 9≤q by omega)
        have ar := four_mul_le_sq_add (d*z) (N/d)
        rw [Nat.mul_assoc,eqn,← he] at ar
        have sq := Nat.pow_le_pow_left pmax 2
        omega
  have on : m.testBit i = true := sieve_on ih tbl hh _ (by rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega))
  have yes := walk_sound 18 off m i ilt on bk
  rw [splitz] at yes
  have no := single_no rp qp cr rq rmax good
  exact Bool.noConfusion (yes.symm.trans no)

def primes := (List.range 512).filter (fun p => decide (3 ≤ p ∧ p.Prime))
def rightP (a b : Nat) := primes.filter fun c => decide (b < c ∧ a*b*c^3 ≤ 2000000000)
def triples := primes.flatMap fun a => (primes.filter fun b => decide (a < b ∧ a*b^4 ≤ 2000000000)).flatMap fun b => (rightP a b).map (fun c => (a,b,c))
def groupOK (ts : List (ℕ × ℕ × ℕ)) := ts.all fun (a,b,c) => tri a b c

set_option maxRecDepth 20000 in
def groups : List (List (ℕ × ℕ × ℕ)) := eval% triples.toChunks 6

set_option maxRecDepth 20000 in
lemma grouped : groups.flatten = triples := by decide +kernel

lemma consOK {α : Type} {a : α} {l : List α} {p : α → Bool} (h : p a = true) (hs : l.all p = true) : (a::l).all p = true := by simp [h,hs]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem total : groups.all groupOK = true := by
  unfold groups
  repeat
    refine consOK ?_ ?_
    · as_aux_lemma => decide +kernel
  rfl

lemma prefixBounds {a b c r q : ℕ} (hb : b.Prime) (hc : c.Prime) (la : 3 ≤ a) (ab : a<b) (bc : b<c) (cr : c<r) (rq : r<q) (bound : a*b*c*r*q ≤ 2000000000) : 7 ≤ c ∧ 105 ≤ a*b*c ∧ r ≤ 4500 ∧ c<512 ∧ a*b^4 ≤ 2000000000 ∧ a*b*c^3 ≤ 2000000000 := by
  have b5 : 5 ≤ b := by
    by_contra! h
    have hx : b=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (hx ▸ hb)
  have c7 : 7 ≤ c := by
    by_contra! h
    have hx : c=6 := by omega
    exact (by decide : ¬Nat.Prime 6) (hx ▸ hc)
  have lab := Nat.mul_le_mul la b5
  have labc := Nat.mul_le_mul lab c7
  have cc := Nat.mul_le_mul_left (a*b*c) (Nat.mul_le_mul cr.le (lt_trans cr rq).le)
  have cub : a*b*c^3 ≤ 2000000000 := by nlinarith only [bound,cc]
  refine ⟨c7,labc,?_,?_,?_,cub⟩
  · by_contra! hh
    have hx := Nat.mul_le_mul (Nat.mul_le_mul labc (show 4500 ≤ r by omega)) (show 4500 ≤ q by omega)
    omega
  · by_contra! hh
    have hx := Nat.mul_le_mul lab (Nat.pow_le_pow_left hh 3)
    omega
  · have hx := Nat.mul_le_mul_left (a*b) (Nat.pow_le_pow_left bc.le 3)
    nlinarith only [hx,cub]

lemma prefixMem {a b c : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (la : 3 ≤ a) (ab : a<b) (bc : b<c) (mx : c<512) (h₁ : a*b^4 ≤ 2000000000) (h₂ : a*b*c^3 ≤ 2000000000) : (a,b,c) ∈ triples := by
  have helper (p : ℕ) (hl : 3 ≤ p) (hu : p < 512) (hp : p.Prime) : p ∈ primes := List.mem_filter.mpr ⟨List.mem_range.mpr hu,decide_eq_true ⟨hl,hp⟩⟩
  exact List.mem_flatMap.mpr ⟨a,helper a la (by omega) pa,List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨helper b (by omega) (by omega) pb,decide_eq_true ⟨ab,h₁⟩⟩, List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨helper c (by omega) mx pc, decide_eq_true ⟨bc,h₂⟩⟩,rfl⟩⟩⟩

lemma finiteExcl (m : ℕ) (hle : m ≤ 2*10^9) (hm : OddPrimeProduct 5 m) (hg : Good m) : False := by
  obtain ⟨a,b,c,r,q,pa,pb,pc,pr,pq,la,ab,bc,cr,rq,rfl,good⟩ := sorted hm hg
  obtain ⟨c7,abc,mx,cm,quart,cub⟩ := prefixBounds pb pc la ab bc cr rq hle
  have mem := prefixMem pa pb pc la ab bc cm quart cub
  rw [← grouped] at mem
  obtain ⟨g,hg,ht⟩ := List.mem_flatten.mp mem
  have ok := List.all_eq_true.mp total g hg
  exact tri_no pr pq c7 cr rq abc mx hle good (List.all_eq_true.mp ok _ ht)
end T

theorem OMA.solution : type_of% @OMA.S_oeis_a128276.main := by
  refine ⟨T.finiteExcl,fun h n _ => ?_⟩
  obtain ⟨m,hm,hg,_⟩ := Cd.existence h n
  exact ⟨m,hm,hg⟩
