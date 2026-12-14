import OMAReductions.R_oeis_a036937_R1_H2_R1

/-! Bound the proper prime powers among n-digit words on {2,3}, following
the counting argument of @perturbedmuffin in the parent reduction. -/
namespace RestrictedDigitPrimePowers

private def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (words k).image (List.cons 2) ∪ (words k).image (List.cons 3)

private lemma words_card (k : ℕ) : (words k).card ≤ 2^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    calc
      _ ≤ ((words k).image (List.cons 2)).card + ((words k).image (List.cons 3)).card :=
        Finset.card_union_le ..
      _ ≤ (words k).card + (words k).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2^(k+1) := by rw [pow_succ]; omega

private lemma in_words (xs : List ℕ) (h : ∀ x∈xs, x=2 ∨ x=3) : xs∈words xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain rfl | rfl := h x List.mem_cons_self
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ tail)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ tail)

private lemma last_digit (m : ℕ) (hm : m≠0) (h : ∀ d∈Nat.digits 10 m, d=2 ∨ d=3) :
    m%10=2 ∨ m%10=3 := h _ (by rw [Nat.digits_eq_cons_digits_div (by decide) hm]; simp)

private lemma nonsquare {u : ℕ} (h : u^2%10=2 ∨ u^2%10=3) : False := by
  rw [Nat.pow_mod] at h
  have he : u%10<10 := Nat.mod_lt _ (by decide)
  generalize u%10=z at h he
  interval_cases z <;> norm_num at h

private lemma cube_base {p : ℕ} (hp : p.Prime) (h : p^3%10=2 ∨ p^3%10=3) : p%10=7 := by
  have mod2 : p%2=1 := by
    rcases hp.eq_two_or_odd with rfl | odd
    · norm_num at h
    · exact odd
  have v : (p%10)%2=1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣10)]
  rw [Nat.pow_mod] at h
  have he : p%10<10 := Nat.mod_lt _ (by decide)
  generalize p%10=z at *
  interval_cases z <;> norm_num at *

private lemma unCube {u v s : ℕ} (hu : u%10=7) (hv : v%10=7)
    (h : u^3 ≡ v^3 [MOD 10^s]) : u ≡ v [MOD 10^s] := by
  let f := u^2+u*v+v^2
  have u7 : u ≡ 7 [MOD 10] := hu
  have v7 : v ≡ 7 [MOD 10] := hv
  have congr : f ≡ 7^2+7*7+7^2 [MOD 10] := ((u7.pow 2).add (u7.mul v7)).add (v7.pow 2)
  have hc : f.Coprime 10 := congr.gcd_eq.trans (by decide)
  have cancel : v*f ≡ u*f [MOD 10^s] := h.add_left_cancel (by
    have identity : u^3+v*f=v^3+u*f := by dsimp [f]; ring
    rw [identity])
  exact (Nat.ModEq.cancel_right_of_coprime (hc.symm.pow_left s) cancel).symm

private lemma base_bound {p k n e t : ℕ} (hp : 0<p) (he : 0<e) (hk : e≤k) (ht : n≤t*e)
    (h : p^k<10^n) : p<10^t := by
  apply (Nat.pow_lt_pow_iff_left he.ne').mp
  calc
    p^e ≤ p^k := Nat.pow_le_pow_right hp hk
    _ < 10^n := h
    _ ≤ 10^(t*e) := Nat.pow_le_pow_right (by decide) ht
    _ = (10^t)^e := pow_mul ..

open Classical in
private lemma cube_count (n : ℕ) (hn : 100<n) (A : Finset ℕ)
    (bounds : ∀ m∈A, m<10^n ∧ (Nat.digits 10 m).length=n ∧ ∀ d∈Nat.digits 10 m, d=2 ∨ d=3) :
    (A.filter fun m => ∃ p : ℕ, p.Prime ∧ p^3=m).card ≤ 2^((n+2)/3) := by
  classical
  let s := (n+2)/3
  let suffix := fun m : ℕ => (Nat.digits 10 m).take s
  apply le_trans (Finset.card_le_card_of_injOn (t:=words s) suffix ?_ ?_) (words_card s)
  · intro m hm
    obtain ⟨_,len,digits⟩ := bounds m (Finset.mem_filter.mp hm).1
    have length : (suffix m).length=s := by simp [suffix,len,s,show (n+2)/3≤n by omega]
    rw [← length]
    exact in_words _ (fun d hd => digits d (List.mem_of_mem_take hd))
  · intro m hm m' hm' hs
    obtain ⟨am,p,pp,rfl⟩ := Finset.mem_filter.mp hm
    obtain ⟨bm,q,pq,rfl⟩ := Finset.mem_filter.mp hm'
    obtain ⟨up,_,dp⟩ := bounds _ am
    obtain ⟨uq,_,dq⟩ := bounds _ bm
    have cp := cube_base pp (last_digit _ (pow_ne_zero _ pp.ne_zero) dp)
    have cq := cube_base pq (last_digit _ (pow_ne_zero _ pq.ne_zero) dq)
    have eq : p^3 ≡ q^3 [MOD 10^s] := by
      change p^3%10^s=q^3%10^s
      simpa only [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2≤10)] using
        congrArg (Nat.ofDigits 10) hs
    have b : n ≤ s * 3 := by dsimp [s]; omega
    have bp := base_bound pp.pos (by decide : 0<3) le_rfl b up
    have bq := base_bound pq.pos (by decide : 0<3) le_rfl b uq
    have same := unCube cp cq eq
    change p%10^s=q%10^s at same
    rw [Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt bq] at same
    rw [same]

end RestrictedDigitPrimePowers

theorem OMA.solution : OMA.R_oeis_a036937_R1_H2_R1.H2 := by
  classical
  intro n hn
  let A := (Finset.range (10^n)).filter fun m =>
    (Nat.digits 10 m).length=n ∧ ∀ d∈Nat.digits 10 m, d=2 ∨ d=3
  have prop (m : ℕ) (hm : m∈A) :
      m<10^n ∧ (Nat.digits 10 m).length=n ∧ ∀ d∈Nat.digits 10 m, d=2 ∨ d=3 :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2⟩
  let cubes := A.filter fun m => ∃ p : ℕ, p.Prime ∧ p^3=m
  let t := (n+4)/5
  let pairs := (Finset.range (4*n)).product (Finset.range (10^t))
  let powers := pairs.image fun z => z.2^z.1
  let proper := A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 2≤k ∧ p^k=m
  have cover : proper ⊆ cubes ∪ powers := by
    intro m hm
    obtain ⟨am,p,k,hp,hk,rfl⟩ := Finset.mem_filter.mp hm
    obtain ⟨up,_,digits⟩ := prop _ am
    have last := RestrictedDigitPrimePowers.last_digit _ (pow_ne_zero _ hp.ne_zero) digits
    by_cases large : 5≤k
    · have kb : k<4*n := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        calc
          2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le k
          _ < 10^n := up
          _ ≤ (2^4)^n := Nat.pow_le_pow_left (by decide) n
          _ = 2^(4*n) := (pow_mul ..).symm
      have pb := RestrictedDigitPrimePowers.base_bound hp.pos (by decide : 0<5) large
        (show n≤t*5 by dsimp [t]; omega) up
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k,p),Finset.mem_product.mpr ⟨Finset.mem_range.mpr kb,Finset.mem_range.mpr pb⟩,rfl⟩)
    · have cases : k=2 ∨ k=3 ∨ k=4 := by omega
      rcases cases with rfl | rfl | rfl
      · exact (RestrictedDigitPrimePowers.nonsquare last).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨am,p,hp,rfl⟩)
      · rw [show p^4=(p^2)^2 by ring] at last
        exact (RestrictedDigitPrimePowers.nonsquare last).elim
  have bound : powers.card ≤ 4*n*10^t := by
    apply Finset.card_image_le.trans
    simp [pairs]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (RestrictedDigitPrimePowers.cube_count n hn A prop) bound))
