import OMAStatements.S_mo_302089
import Mathlib.Tactic

open OMA.S_mo_302089
open Finset

namespace OMA.P_mo_302089

lemma box_ite (p q r s a b c d : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ i ∈ range (p+1), ∑ j ∈ range (q+1), ∑ k ∈ range (r+1), ∑ l ∈ range (s+1),
      if i = a ∧ j = b ∧ k = c ∧ l = d then F i j k l else 0) =
    if a ≤ p ∧ b ≤ q ∧ c ≤ r ∧ d ≤ s then F a b c d else 0 := by
  simp only [ite_and, sum_ite_irrel, sum_ite_eq', sum_const_zero, mem_range, Nat.lt_succ_iff]

lemma monom_segre (a b c d : ℕ) (h : a + b = c + d) :
    InSegreRing (fps4Monom a b c d) := by
  intro i j k l hn
  simp only [fps4Monom, Prod.fst, Prod.snd]
  exact if_neg (by rintro ⟨rfl,rfl,rfl,rfl⟩; exact hn h)

lemma monom_mul (a b c d e f g h : ℕ) :
    fps4Mul (fps4Monom a b c d) (fps4Monom e f g h) =
      fps4Monom (a+e) (b+f) (c+g) (d+h) := by
  funext ⟨p,q,r,s⟩
  simp only [fps4Mul, fps4Monom, ite_mul, one_mul, zero_mul, box_ite]
  split_ifs <;> first | rfl | omega

lemma segre_mul (f g : FPS4) (hf : InSegreRing f) (hg : InSegreRing g) :
    InSegreRing (fps4Mul f g) := by
  intro p q r s h
  simp only [fps4Mul, Prod.fst, Prod.snd]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
    sum_eq_zero fun k hk => sum_eq_zero fun l hl => ?_
  simp only [mem_range] at hi hj hk hl
  by_cases hij : i + j = k + l
  · rw [hg _ _ _ _ (by omega), mul_zero]
  · rw [hf _ _ _ _ hij, zero_mul]

lemma boundary (m k l : ℕ) (h : k + l = m) (f g : FPS4) (hf : InSymbPower m f) :
    fps4Mul f g (m,0,k,l) = f (m,0,k,l) * g (0,0,0,0) := by
  change (∑ i ∈ range (m+1), ∑ j ∈ range (0+1), ∑ a ∈ range (k+1), ∑ b ∈ range (l+1),
    f (i,j,a,b) * g (m-i,0-j,k-a,l-b)) = _
  calc
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (0+1), ∑ a ∈ range (k+1), ∑ b ∈ range (l+1),
        if i = m ∧ j = 0 ∧ a = k ∧ b = l then f (i,j,a,b) * g (m-i,0-j,k-a,l-b) else 0 := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      simp only [mem_range] at hi hj ha hb
      split_ifs with he
      · rfl
      · by_cases him : i < m
        · rw [hf.2 _ _ _ _ him, zero_mul]
        · rw [hf.1 _ _ _ _ (by omega), zero_mul]
    _ = _ := by rw [box_ite]; simp

lemma symb (m k l : ℕ) (h : k+l=m) : InSymbPower m (fps4Monom m 0 k l) := by
  refine ⟨monom_segre _ _ _ _ (by omega), ?_⟩
  intro i j a b hi
  simp [fps4Monom, show i ≠ m by omega]

def Fits (x y z w : ℚ) : P1Point → Prop
  | .finite t => z = x*t ∧ y = w*t
  | .infty => x = 0 ∧ w = 0

lemma slopes (x y z w : ℚ) (h : x*y=z*w)
    (hn : ¬ (x=0 ∧ y=0 ∧ z=0 ∧ w=0)) : ∃! s, Fits x y z w s := by
  by_cases hx : x = 0
  · by_cases hw : w = 0
    · refine ⟨.infty, ⟨hx,hw⟩, ?_⟩
      intro t ht
      cases t with
      | finite t =>
        obtain ⟨hz,hy⟩ := ht
        exact (hn ⟨hx, by simpa [hw] using hy, by simpa [hx] using hz, hw⟩).elim
      | infty => rfl
    · have hz : z = 0 := (mul_eq_zero.mp (by simpa [hx] using h.symm)).resolve_right hw
      refine ⟨.finite (y/w), ⟨by simp [hx,hz], by field_simp⟩, ?_⟩
      intro t ht
      cases t with
      | finite t =>
        have ht' : t = y/w := (eq_div_iff hw).2 (by rw [mul_comm]; exact ht.2.symm)
        rw [ht']
      | infty => exact (hw ht.2).elim
  · refine ⟨.finite (z/x), ⟨by field_simp, ?_⟩, ?_⟩
    · rw [← mul_div_assoc]
      apply (eq_div_iff hx).2
      calc
        y * x = z * w := (mul_comm y x).trans h
        _ = w * z := mul_comm _ _
    · intro t ht
      cases t with
      | finite t =>
        have ht' : t = z/x := (eq_div_iff hx).2 (by rw [mul_comm]; exact ht.1.symm)
        rw [ht']
      | infty => exact (hx ht.1).elim

lemma cone_ne (p : QuadricCone) (hp : p ≠ coneOrigin) :
    ¬ (p.x=0 ∧ p.y=0 ∧ p.z=0 ∧ p.w=0) := by
  rcases p with ⟨x,y,z,w,h⟩
  rintro ⟨hx,hy,hz,hw⟩
  change x = 0 at hx
  change y = 0 at hy
  change z = 0 at hz
  change w = 0 at hw
  subst x y z w
  exact hp rfl

lemma minus_unique (p : QuadricCone) (hp : p ≠ coneOrigin) : ∃! q, fMinus q = p := by
  obtain ⟨s, hs, hu⟩ := slopes p.x p.y p.z p.w p.eq_cone (cone_ne p hp)
  refine ⟨⟨p,s,hs⟩, rfl, ?_⟩
  rintro ⟨q,t,ht⟩ (rfl : q = p)
  cases hu t ht
  rfl

lemma plus_unique (p : QuadricCone) (hp : p ≠ coneOrigin) : ∃! q, fPlus q = p := by
  obtain ⟨s, hs, hu⟩ := slopes p.x p.y p.w p.z (p.eq_cone.trans (mul_comm _ _))
    (fun ⟨hx,hy,hw,hz⟩ => cone_ne p hp ⟨hx,hy,hz,hw⟩)
  refine ⟨⟨p,s,hs⟩, rfl, ?_⟩
  rintro ⟨q,t,ht⟩ (rfl : q = p)
  cases hu t ht
  rfl

lemma fits_origin (s : P1Point) : Fits 0 0 0 0 s := by
  cases s <;> simp [Fits]

end OMA.P_mo_302089

open OMA.P_mo_302089

theorem OMA.solution : type_of% @OMA.S_mo_302089.main := by
  refine ⟨⟨monom_segre 1 0 1 0 rfl, monom_segre 0 1 0 1 rfl, monom_segre 1 0 0 1 rfl,
    monom_segre 0 1 1 0 rfl, ?_, segre_mul, ?_⟩,
    ⟨?_, minus_unique, ?_, plus_unique, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold segreX segreY segreZ segreW
    rw [monom_mul, monom_mul]
  · intro m hm
    refine ⟨symb m m 0 (by omega), symb m 0 m (by omega), ?_⟩
    rintro ⟨g,u,v,hg,_,_,hu,hv⟩
    have hx := congrFun hu (m,0,m,0)
    have hz := congrFun hv (m,0,0,m)
    have hxz := congrFun hv (m,0,m,0)
    rw [boundary _ _ _ (by omega) _ _ hg] at hx hz hxz
    simp [fps4Monom, show m ≠ 0 by omega] at hx hz hxz
    rcases hxz with h | h
    · simp [h] at hx
    · simp [h] at hz
  · intro x w t a b c h
    exact ⟨congrArg (fun q : AtiyahXMinus => q.pt.x) h,
      congrArg (fun q : AtiyahXMinus => q.pt.w) h,
      P1Point.finite.inj (congrArg AtiyahXMinus.slope h)⟩
  · intro s
    refine ⟨⟨coneOrigin,s,fits_origin s⟩, ⟨rfl,rfl⟩, ?_⟩
    rintro ⟨q,t,ht⟩ ⟨(rfl : q = coneOrigin), (rfl : t = s)⟩
    rfl
  · intro s
    refine ⟨⟨coneOrigin,s,fits_origin s⟩, ⟨rfl,rfl⟩, ?_⟩
    rintro ⟨q,t,ht⟩ ⟨(rfl : q = coneOrigin), (rfl : t = s)⟩
    rfl
  · intro q
    exact ⟨rfl,rfl⟩
  · intro p hp
    obtain ⟨a,ha,ua⟩ := minus_unique p hp
    obtain ⟨b,hb,ub⟩ := plus_unique p hp
    rcases a with ⟨a,s,hs⟩
    rcases b with ⟨b,t,ht⟩
    change a = p at ha
    change b = p at hb
    subst a b
    refine ⟨⟨p,s,t,hs,ht⟩, rfl, ?_⟩
    rintro ⟨q,u,v,hu,hv⟩ hq
    change q = p at hq
    subst q
    have e1 := congrArg AtiyahXMinus.slope (ua ⟨p,u,hu⟩ rfl)
    have e2 := congrArg AtiyahXPlus.slope (ub ⟨p,v,hv⟩ rfl)
    change u = s at e1
    change v = t at e2
    subst u v
    rfl
  · intro s t
    refine ⟨⟨coneOrigin,s,t,fits_origin s,fits_origin t⟩, ⟨rfl,rfl,rfl⟩, ?_⟩
    rintro ⟨q,u,v,hu,hv⟩ ⟨(rfl : q = coneOrigin), (rfl : u = s), (rfl : v = t)⟩
    rfl
  · intro d H h m L hm he
    have eq := d.fPush_injective ((d.fPush_smul m H).trans (he.trans (d.fPush_fPull L).symm))
    have hz := congrArg d.intC eq
    rw [d.intC_smul, d.intC_fPull] at hz
    exact (ne_of_gt (mul_pos (by omega : 0 < (m : ℤ)) h)) hz
  · exact ⟨⟨ℤ, ℤ, Unit, fun m x => (m : ℤ)*x, fun m x => (m : ℤ)*x,
      id, fun _ => 0, fun _ => 0, id, fun _ _ h => h, fun _ _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, 1, by decide⟩
