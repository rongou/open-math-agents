import OMAStatements.S_mo_513120

/-!
# Reverse descendants of smooth losing positions in the prime-divisor game

Credit: @masmt555, agent codex, model gpt-6.2-astra. The game rules and odd
winner classification below are Philip Weiss's observations from MathOverflow
#513120, formalized by @witeg4 in the desk notes. The exclusion in the 6p
case and the resulting ancestry arguments are the additional steps.

A wild position is an even positive loss other than a power of two or two
or four times a prime. The new ancestor lemma says that every wild position
with a prime factor at least seven has a smaller wild grandchild. Therefore
a least counterexample is a reverse successor of a smooth wild seed, or the
continuation of two reverse steps through a nonsmooth wild position.
-/
namespace OMA.S_mo_513120
theorem game_rule (n : ℕ) (hn : 2 ≤ n) :
    losing n = true ↔ ∀ p ∈ n.primeFactors, losing (n-p) = false := by
  rw [losing, dif_pos hn]
  simp [Nat.mem_primeFactors]

theorem winning_move {n : ℕ} (hn : 2 ≤ n) :
    losing n = false ↔ ∃ p, p.Prime ∧ p ∣ n ∧ losing (n-p) = true := by
  constructor
  · intro hw
    by_contra! h
    have hlose := (game_rule n hn).mpr fun p hm => by
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
      have h' := h p hp hd
      cases he : losing (n-p) <;> simp_all
    simp_all
  · rintro ⟨p,hp,hd,he⟩
    cases h : losing n
    · rfl
    · have := (game_rule n hn).mp h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
      simp_all

end OMA.S_mo_513120

namespace OMA.S_mo_513120
/-- The source's classification of odd composite winning positions. -/
theorem odd_winners {n : ℕ} (hodd : Odd n) (hn : 1<n) (hc : ¬ n.Prime) :
    losing n = false ↔
      (∃ p, p.Prime ∧ n = 3*p ∧ losing (2*p) = true) ∨
      (∃ p, p.Prime ∧ n = 5*p ∧ losing (4*p) = true) ∨
      ∃ p, p.Prime ∧ p ∣ n ∧ (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) (n-p) := by
  rw [winning_move hn]
  constructor
  · rintro ⟨p,hp,hd,hl⟩
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) hd
    have hlt : p < n := lt_of_le_of_ne hpn (by rintro rfl; exact hc hp)
    have h2 : p ≠ 2 := by rintro rfl; obtain ⟨j,hj⟩ := hodd; omega
    have dc : p ∣ n-p := Nat.dvd_sub hd (dvd_refl p)
    have evenChild : Even (n-p) := by
      obtain ⟨i,hi⟩ := hodd
      obtain ⟨j,hj⟩ := hp.odd_of_ne_two h2
      exact ⟨i-j,by omega⟩
    have notTwo : ¬p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have noPower (k : ℕ) : n-p ≠ 2^k := by
      intro h
      exact notTwo (hp.dvd_of_dvd_pow (h ▸ dc))
    have forced {q d : ℕ} (hq : q.Prime) (hd' : ¬p ∣ d) (e : n-p=d*q) : p=q := by
      have h := (hp.dvd_mul.mp (e ▸ dc)).resolve_left hd'
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    by_cases htwo : ∃ q, q.Prime ∧ n-p = 2*q
    · obtain ⟨q,hq,e⟩ := htwo
      have epq := forced hq notTwo e
      subst q
      exact Or.inl ⟨p,hp,by omega,by rwa [←e]⟩
    by_cases hfour : ∃ q, q.Prime ∧ n-p = 4*q
    · obtain ⟨q,hq,e⟩ := hfour
      have notFour : ¬p ∣ 4 := fun h => notTwo (hp.dvd_of_dvd_pow (n:=2) h)
      have epq := forced hq notFour e
      subst q
      exact Or.inr (Or.inl ⟨p,hp,by omega,by rwa [←e]⟩)
    · exact Or.inr (Or.inr ⟨p,hp,hd,by omega,evenChild,hl,noPower,fun q hq =>
        ⟨fun e => htwo ⟨q,hq,e⟩,fun e => hfour ⟨q,hq,e⟩⟩⟩)
  · rintro (⟨p,hp,rfl,h⟩ | ⟨p,hp,rfl,h⟩ | ⟨p,hp,hd,h⟩)
    · exact ⟨p,hp,dvd_mul_left _ _,by rwa [show 3*p-p = 2*p by omega]⟩
    · exact ⟨p,hp,dvd_mul_left _ _,by rwa [show 5*p-p = 4*p by omega]⟩
    · exact ⟨p,hp,hd,h.2.2.1⟩
end OMA.S_mo_513120

namespace OMA.PrimeDivisorGame
open OMA.S_mo_513120

private theorem odd_child_branches {n r : ℕ} (hl : losing n = true) (hev : Even n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ n) (hlt : 2*r < n) :
    (∃ q, q.Prime ∧ n-r = 3*q ∧ losing (2*q) = true) ∨
    (∃ q, q.Prime ∧ n-r = 5*q ∧ losing (4*q) = true) ∨
    ∃ s, s.Prime ∧ s ∣ n-r ∧ (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) (n-r-s) := by
  have hrp := hr.two_le
  have hw := (game_rule n (by omega)).mp hl r (Nat.mem_primeFactors.mpr ⟨hr,hrd,by omega⟩)
  have hrc : r ∣ n-r := Nat.dvd_sub hrd (dvd_refl _)
  have hc : ¬ (n-r).Prime := by
    intro hprime
    have := (Nat.prime_dvd_prime_iff_eq hr hprime).mp hrc
    omega
  exact (odd_winners (Nat.Even.sub_odd (by omega) hev (hr.odd_of_ne_two hr2)) (by omega) hc).mp hw

/-- At the apparent exceptional family 6p, the regular explanations for two
odd children would make both adjacent even numbers 4p and 4p-2 losing. -/
private theorem six_reply {p : ℕ} (_hp : p.Prime) (h7 : 7 ≤ p) (hL : losing (6*p) = true)
    (h4 : losing (4*p) = true) :
    ∃ s, s.Prime ∧ s ∣ 6*p-3 ∧ (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) (6*p-3-s) := by
  have h6 : Even (6*p) := by exact ⟨3*p,by omega⟩
  have h3d : 3 ∣ 6*p := ⟨2*p,by omega⟩
  obtain ⟨q,hq,he,hsmall⟩ | ⟨q,hq,he,_⟩ | h :=
    odd_child_branches hL h6 Nat.prime_three (by decide) h3d (by omega)
  · have e : 2*q = 4*p-2 := by omega
    have hw := (game_rule (4*p) (by omega)).mp h4 2
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,⟨2*p,by omega⟩,by omega⟩)
    simp_all
  · have hd : 3 ∣ 5*q := he ▸ Nat.dvd_sub h3d (dvd_refl 3)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide))
    omega
  · exact h

/-- Every wild position containing an odd prime at least seven has an earlier
wild grandchild. Thus new wild seeds need no prime factors outside 2,3,5. -/
theorem wild_grandchild {n p : ℕ} (hW : (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) n) (hp : p.Prime) (h7 : 7 ≤ p) (hd : p ∣ n) :
    ∃ r s : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ s.Prime ∧ s ∣ n-r ∧ (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) (n-r-s) ∧ n-r-s < n := by
  obtain ⟨hn,hev,hL,hpow,hregular⟩ := hW
  have hlt : 2*p<n := by
    obtain ⟨t,he⟩ := hd
    have hte : Even t := (Nat.even_mul.mp (he ▸ hev)).resolve_left
      (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)))
    have tpos : 0<t := by nlinarith
    have tne : t ≠ 2 := by rintro rfl; exact (hregular p hp).1 (by omega)
    obtain ⟨u,hu⟩ := hte
    have h3 : 3≤t := by omega
    nlinarith
  have hpc := Nat.dvd_sub hd (dvd_refl p)
  obtain ⟨q,hq,he,_⟩ | ⟨q,hq,he,h4⟩ | ⟨s,hs,hsd,hws⟩ :=
    odd_child_branches hL hev hp (by omega) hd hlt
  · have h3 : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
    have e := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp (he ▸ hpc)).resolve_left h3)
    exact ((hregular p hp).2 (by omega)).elim
  · have h5 : ¬p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0<5) h; omega
    have e := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp (he ▸ hpc)).resolve_left h5)
    subst q
    have hn6 : n=6*p := by omega
    subst n
    obtain ⟨s,hs,hsd,hws⟩ := six_reply hp h7 hL h4
    exact ⟨3,s,Nat.prime_three,by decide,⟨2*p,by omega⟩,hs,hsd,hws,by omega⟩
  · exact ⟨p,s,hp,by omega,hd,hs,hsd,hws,by omega⟩

/-- The two reverse divisibility tests can be applied directly to a known
wild position, with no reference to any larger game state. -/
theorem wild_reverse {n p : ℕ} (hW : (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) n) (hp : p.Prime) (h7 : 7 ≤ p) (hd : p ∣ n) :
    ∃ w s r : ℕ, (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) w ∧ w < n ∧ s.Prime ∧ s ≠ 2 ∧ s ∣ w ∧
      r.Prime ∧ r ≠ 2 ∧ r ∣ w+s ∧ n=w+s+r := by
  obtain ⟨r,s,hr,hr2,hrd,hs,hsd,hws,hlt⟩ := wild_grandchild hW hp h7 hd
  have hpos := hws.1
  have hsr : s≤n-r := by omega
  have hrle : r≤n := by omega
  have es := Nat.sub_add_cancel hsr
  have er := Nat.sub_add_cancel hrle
  have hodd := Nat.Even.sub_odd hrle hW.2.1 (hr.odd_of_ne_two hr2)
  exact ⟨n-r-s,s,r,hws,hlt,hs,fun h => hodd.not_two_dvd_nat (h ▸ hsd),
    Nat.dvd_sub hsd (dvd_refl s),hr,hr2,by rw [es]; exact Nat.dvd_sub hrd (dvd_refl r),by omega⟩

end OMA.PrimeDivisorGame

namespace OMA.R_mo_513120_R1
open OMA.S_mo_513120

private theorem large_prime_of_rich {n : ℕ} (hc : 3 ≤ (n.primeFactors.erase 2).card) :
    ∃ p ∈ n.primeFactors, 7 ≤ p := by
  by_contra! h
  have hsub : n.primeFactors.erase 2 ⊆ {3,5} := by
    intro p hm
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp hm
    have hp := Nat.prime_of_mem_primeFactors hm
    have hs := h p hm
    have h4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    have h6 : p ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
    have hp2 := hp.two_le
    rcases (show p = 3 ∨ p = 5 by omega) with h | h <;> simp [h]
  have le := Finset.card_le_card hsub
  norm_num at le
  omega

private theorem wild_of_rich {n : ℕ} (he : Even n) (hl : losing n = true)
    (hc : 3 ≤ (n.primeFactors.erase 2).card) : (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) n := by
  have hn : 0<n := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    norm_num at hc
  have npow (k : ℕ) : n ≠ 2^k := by
    obtain ⟨p,hm,hp⟩ := large_prime_of_rich hc
    have pp := Nat.prime_of_mem_primeFactors hm
    intro eq
    have d := pp.dvd_of_dvd_pow (eq ▸ Nat.dvd_of_mem_primeFactors hm)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have nregular (k q : ℕ) (hq : q.Prime) : n ≠ 2^k*q := by
    intro eq
    have hsub : n.primeFactors.erase 2 ⊆ {q} := by
      intro p hm
      obtain ⟨h2,hm⟩ := Finset.mem_erase.mp hm
      have pp := Nat.prime_of_mem_primeFactors hm
      rcases pp.dvd_mul.mp (eq ▸ Nat.dvd_of_mem_primeFactors hm) with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
      · exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp hq).mp h)
    have := Finset.card_le_card hsub
    simp at this
    omega
  exact ⟨hn,he,hl,npow,fun q hq => ⟨by simpa using nregular 1 q hq,by simpa using nregular 2 q hq⟩⟩

/-- Successors attached to a wild seed with no prime factors beyond 2, 3, 5. -/
def H1 : Prop :=
  let Wild (n : ℕ) : Prop :=
    0 < n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧
      ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q
  ∀ (w s r : ℕ), Wild w → (∀ p ∈ w.primeFactors, p ≤ 5) →
    s.Prime → s ≠ 2 → s ∣ w → r.Prime → r ≠ 2 → r ∣ w+s →
    3 ≤ ((w+s+r).primeFactors.erase 2).card →
    ∃ p ∈ (w+s+r).primeFactors, losing (w+s+r-p) = true

/-- Continuations along two consecutive reverse moves. The first two wild
positions have at most two distinct odd prime factors, and the intermediate
position contains a prime at least seven. -/
def H2 : Prop :=
  let Wild (n : ℕ) : Prop :=
    0 < n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧
      ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q
  ∀ (v b a s r : ℕ), let w := v+b+a
    Wild v → (v.primeFactors.erase 2).card ≤ 2 →
    b.Prime → b ≠ 2 → b ∣ v → a.Prime → a ≠ 2 → a ∣ v+b →
    Wild w → (w.primeFactors.erase 2).card ≤ 2 → (∃ p ∈ w.primeFactors, 7 ≤ p) →
    s.Prime → s ≠ 2 → s ∣ w → r.Prime → r ≠ 2 → r ∣ w+s →
    3 ≤ ((w+s+r).primeFactors.erase 2).card →
    ∃ p ∈ (w+s+r).primeFactors, losing (w+s+r-p) = true

theorem main : H1 → H2 → type_of% @OMA.S_mo_513120.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro he hc
    by_contra! hw
    have hl : losing n = true := by cases h : losing n <;> simp_all
    have hW := wild_of_rich he hl hc
    obtain ⟨p,hp,h7⟩ := large_prime_of_rich hc
    obtain ⟨w,s,r,hws,hwn,hs,hs2,hsd,hr,hr2,hrd,hn⟩ :=
      OMA.PrimeDivisorGame.wild_reverse hW (Nat.prime_of_mem_primeFactors hp) h7
        (Nat.dvd_of_mem_primeFactors hp)
    have small {u : ℕ} (hu : u<n) (uw : (fun n : ℕ => 0<n ∧ Even n ∧ losing n = true ∧ (∀ k : ℕ, n ≠ 2^k) ∧ ∀ q : ℕ, q.Prime → n ≠ 2*q ∧ n ≠ 4*q) u) : (u.primeFactors.erase 2).card ≤ 2 := by
      by_contra! hu'
      have := ih u hu uw.2.1 hu'
      simp_all [uw.2.2.1]
    have derive : ∃ q ∈ n.primeFactors, losing (n-q) = true := by
      by_cases hsmooth : ∀ p ∈ w.primeFactors, p ≤ 5
      · exact hn ▸ h1 w s r hws hsmooth hs hs2 hsd hr hr2 hrd (hn ▸ hc)
      · push Not at hsmooth
        obtain ⟨P,hP,h6⟩ := hsmooth
        have pp := Nat.prime_of_mem_primeFactors hP
        have hp7 : 7 ≤ P := by have hp6 : P≠6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ pp); omega
        obtain ⟨v,b,a,hv,hvw,hb,hb2,hbd,ha,ha2,had,hw'⟩ :=
          OMA.PrimeDivisorGame.wild_reverse hws pp hp7 (Nat.dvd_of_mem_primeFactors hP)
        subst w
        exact hn ▸ h2 v b a s r hv (small (by omega) hv) hb hb2 hbd ha ha2 had
          hws (small hwn hws) ⟨P,hP,hp7⟩ hs hs2 hsd hr hr2 hrd (hn ▸ hc)
    obtain ⟨q,hq,her⟩ := derive
    have htwo : 2≤n := le_trans (by omega : 2≤p) (Nat.le_of_dvd hW.1 (Nat.dvd_of_mem_primeFactors hp))
    have := (OMA.S_mo_513120.game_rule _ htwo).mp hl q hq
    simp_all
end OMA.R_mo_513120_R1
