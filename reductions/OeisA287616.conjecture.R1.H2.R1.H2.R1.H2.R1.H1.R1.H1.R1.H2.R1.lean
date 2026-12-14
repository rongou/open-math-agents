import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! Two genuine exact descent windows: signed denominator six and a planar rotation. The residual subcone is split at w=u. -/
open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 1500000 in
private theorem reflectSix {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (huv : v<u) (hvw : 5*v<w) (hwu : 2*w<5*u)
    (hm : (2*(u:ℤ)-v+w)%12=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t : ℤ := (2*(u:ℤ)-v+w)/6
  have ht : 6*t = 2*(u:ℤ)-v+w := by dsimp [t]; omega
  have hte : t%2=0 := by omega
  let A : ℤ := (u:ℤ)-2*t
  let B : ℤ := (v:ℤ)+3*t
  let C : ℤ := 5*t-(w:ℤ)
  let a := A.natAbs
  let b := B.natAbs
  let c := C.natAbs
  have hb : (b:ℤ)=B := Int.natAbs_of_nonneg (by dsimp [B]; omega)
  have hc : (c:ℤ)=C := Int.natAbs_of_nonneg (by dsimp [C]; omega)
  have hvodd : v%2=1 := by omega
  have hao : a%2=1 := by
    rcases le_total 0 A with ha|ha
    · have h := Int.natAbs_of_nonneg ha
      change ((a:ℤ)=A) at h
      dsimp [A] at h
      omega
    · have h := Int.ofNat_natAbs_of_nonpos ha
      change ((a:ℤ) = -A) at h
      dsimp [A] at h
      omega
  have hb6 : b%6=1 := by dsimp [B] at hb; omega
  have hc10 : c%10=1 := by dsimp [C] at hc; omega
  have hbo : b%2=1 := by omega
  have hco : c%2=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have nq : 15*A^2+5*B^2+3*C^2=120*(n:ℤ)+23 := by
    dsimp [A,B,C]
    linear_combination q + 30*t*ht
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have H : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hb, hc]
      change 15*(A.natAbs:ℤ)^2+5*B^2+3*C^2=120*(n:ℤ)+23
      simpa only [Int.natCast_natAbs, sq_abs] using nq
    exact_mod_cast H
  refine ⟨a,b,c,hQ',?_,?_⟩
  · by_contra bad
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd bad
    have pa : (p:ℤ) ∣ A := Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_left _ _))
    have yz := pd.trans (Nat.gcd_dvd_right _ _)
    have pb0 := yz.trans (Nat.gcd_dvd_left _ _)
    have pb : (p:ℤ) ∣ B := Int.ofNat_dvd_left.mpr pb0
    have pc : (p:ℤ) ∣ C := Int.ofNat_dvd_left.mpr (yz.trans (Nat.gcd_dvd_right _ _))
    have g6 : Nat.gcd 6 b = 1 := by rw [Nat.gcd_rec,hb6]; decide
    have p6 : ¬ p∣6 := by
      intro pd6
      exact hp.not_dvd_one (g6 ▸ Nat.dvd_gcd pd6 pb0)
    have p6' : ¬ (p:ℤ)∣6 := by exact_mod_cast p6
    have pinv : B+C-2*A=6*t := by dsimp [A,B,C]; omega
    have p6t : (p:ℤ) ∣ 6*t := by
      rw [← pinv]
      exact dvd_sub (dvd_add pb pc) (dvd_mul_of_dvd_right pa 2)
    have pt := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp p6t).resolve_left p6'
    have pu : (p:ℤ) ∣ (u:ℤ) := by
      have E : A+2*t=(u:ℤ) := by dsimp [A]; ring
      rw [← E]
      exact dvd_add pa (dvd_mul_of_dvd_right pt 2)
    have pv : (p:ℤ) ∣ (v:ℤ) := by
      have E : B-3*t=(v:ℤ) := by dsimp [B]; ring
      rw [← E]
      exact dvd_sub pb (dvd_mul_of_dvd_right pt 3)
    have pw : (p:ℤ) ∣ (w:ℤ) := by
      have E : 5*t-C=(w:ℤ) := by dsimp [C]; ring
      rw [← E]
      exact dvd_sub (dvd_mul_of_dvd_right pt 5) pc
    have original : p ∣ u.gcd (v.gcd w) :=
      Nat.dvd_gcd (by exact_mod_cast pu) (Nat.dvd_gcd (by exact_mod_cast pv) (by exact_mod_cast pw))
    exact hp.not_dvd_one (hg ▸ original)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hvodd hwo]
    simp [hc10, hb6, hv, hw, hr]


private theorem planarFour {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hwo : w%2=1)
    (hw : w%10=9) (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 5*v<w) (h8 : w%8=(3*v+4)%8) (hs : u%4≠((3*w-v)/4)%4) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let b := (3*w-v)/4
  let c := (5*v+w)/4
  have hn : (3*w-v)%8=4 := by omega
  have hm : (5*v+w)%8=4 := by omega
  have hb : 4*b+v=3*w := by dsimp [b]; omega
  have hc : 4*c=5*v+w := by dsimp [c]; omega
  have hbo : b%2=1 := by dsimp [b]; omega
  have hco : c%2=1 := by dsimp [c]; omega
  have hb6 : b%6=5 := by omega
  have hc10 : c%10=1 := by omega
  have hsep : u%4≠b%4 := hs
  have q : 15*(u:ℚ)^2+5*(v:ℚ)^2+3*(w:ℚ)^2=120*(n:ℚ)+23 := by exact_mod_cast hQ
  have hb' : (4*(b:ℚ)+v)=3*w := by exact_mod_cast hb
  have hc' : (4*(c:ℚ))=5*v+w := by exact_mod_cast hc
  have e : (4*(b:ℚ))=3*w-v := by linarith only [hb']
  have q' : 15*(u:ℚ)^2+5*(b:ℚ)^2+3*(c:ℚ)^2=120*(n:ℚ)+23 := by
    linear_combination q + (5/16*(4*b+3*w-v))*e +
      (3/16*(4*c+5*v+w))*hc'
  have hQ' : 15*u^2+5*b^2+3*c^2=120*n+23 := by exact_mod_cast q'
  refine ⟨u,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 4) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 4 0 0 (by push_cast; omega) da db dc
    · have h : 4*v+b=3*c := by omega
      have h' : (4*(v:ℤ)+b)=3*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 (-1) 3 (by push_cast; omega) da db dc
    · have h : 4*w=5*b+c := by omega
      have h' : (4*(w:ℤ))=5*b+c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 5 1 (by push_cast; omega) da db dc
    · intro d du _ _ dk
      have hgu : Nat.gcd 4 u = 1 := by
        rcases (show u%4=1 ∨ u%4=3 by omega) with h | h <;>
          rw [Nat.gcd_rec,h] <;> decide
      exact Nat.dvd_one.mp (hgu ▸ Nat.dvd_gcd dk du)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hc10, hb6, hv, hw, hr, hsep]

def H1 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    u%3≠w%3 →
    ¬ (u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u) →
    ¬ (5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0) →
    ¬ ((15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0) →
    w%16≠(13*v+8)%16 →
    (2*(u:ℤ)-v+w)%12≠0 →
    ¬ (w%8=(3*v+4)%8 ∧ u%4≠((3*w-v)/4)%4) →
    w≤u →
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

def H2 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    u%3≠w%3 →
    ¬ (u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u) →
    ¬ (5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0) →
    ¬ ((15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0) →
    w%16≠(13*v+8)%16 →
    (2*(u:ℤ)-v+w)%12≠0 →
    ¬ (w%8=(3*v+4)%8 ∧ u%4≠((3*w-v)/4)%4) →
    u<w →
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro low high n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8
  by_cases s : (2*(u:ℤ)-v+w)%12=0
  · exact reflectSix hQ hg hu hwo hw hv hr cone.1 cone.2.2.2.2.1 cone.2.2.2.1 s
  by_cases t : w%8=(3*v+4)%8 ∧ u%4≠((3*w-v)/4)%4
  · exact planarFour hQ hg hu hwo hw hv hr cone.2.2.2.2.1 t.1 t.2
  by_cases h : w≤u
  · exact low n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8 s t h
  · exact high n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8 s t (by omega)

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
