import OMAStatements.S_oeis_a283269

/-!
# Two binary quadratic forms for constrained three-square representations

For a prescribed linear value, projection onto its orthogonal complement gives
an exact binary norm condition. Independent signs at 5 and 7, or at 3 and 13,
recover integral coordinates. Doubling the three coordinates interchanges the
square and twice-square conditions, reducing odd two-adic exponents to one.
-/

-- Credit: @William7743
namespace OMA.R_oeis_a283269_R2
open OMA.S_oeis_a283269

private theorem norm35_choose_sign (p : ℕ) [Fact (Nat.Prime p)] (a b : ℤ)
    (h : (a : ZMod p)^2 = (b : ZMod p)^2) :
    ∃ u : ℤ, u^2 = a^2 ∧ (u : ZMod p) = (b : ZMod p) := by
  have hf : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact ⟨a, rfl, sub_eq_zero.mp h₁⟩
  · refine ⟨-a, by ring, ?_⟩
    push_cast
    linear_combination -h₂

private theorem norm35_identity (x y z : ℤ) :
    7*(3*x-y)^2+5*(x+3*y-2*z)^2 =
      70*(x^2+y^2+z^2)-2*(x+3*y+5*z)^2 := by
  ring

theorem norm35 (N t : ℤ) :
    (∃ x y z : ℤ, x^2+y^2+z^2=N ∧ x+3*y+5*z=t) ↔
      ∃ V W : ℤ, 7*V^2+5*W^2=70*N-2*t^2 := by
  constructor
  · rintro ⟨x, y, z, hN, ht⟩
    exact ⟨3*x-y, x+3*y-2*z, by rw [norm35_identity, hN, ht]⟩
  · rintro ⟨V, W, h⟩
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h7 := congrArg (fun a : ℤ => (a : ZMod 7)) h
    push_cast at h7
    have hW : (W : ZMod 7)^2 = (t : ZMod 7)^2 := by
      simp only [show (7 : ZMod 7) = 0 by decide, show (70 : ZMod 7) = 0 by decide,
        zero_mul, zero_add, zero_sub] at h7
      calc
        (W : ZMod 7)^2 = 3 * (5 * (W : ZMod 7)^2) := by
          rw [← mul_assoc, show (3 : ZMod 7)*5 = 1 by decide, one_mul]
        _ = (t : ZMod 7)^2 := by
          rw [h7, ← neg_mul, ← mul_assoc, show (3 : ZMod 7)*(-2) = 1 by decide, one_mul]
    have h5 := congrArg (fun a : ℤ => (a : ZMod 5)) h
    push_cast at h5
    have hV : (V : ZMod 5)^2 = ((3*t : ℤ) : ZMod 5)^2 := by
      push_cast
      simp only [show (5 : ZMod 5) = 0 by decide, show (70 : ZMod 5) = 0 by decide,
        zero_mul, add_zero, zero_sub] at h5
      calc
        (V : ZMod 5)^2 = 3 * (7 * (V : ZMod 5)^2) := by
          rw [← mul_assoc, show (3 : ZMod 5)*7 = 1 by decide, one_mul]
        _ = (3 * (t : ZMod 5))^2 := by
          rw [h5, ← neg_mul, ← mul_assoc, mul_pow]
          rw [show (3 : ZMod 5)*(-2) = 3^2 by decide]
    obtain ⟨v, hv, hv5⟩ := norm35_choose_sign 5 V (3*t) hV
    obtain ⟨w, hw, hw7⟩ := norm35_choose_sign 7 W t hW
    rw [← hv, ← hw] at h
    have h2 := congrArg (fun a : ℤ => (a : ZMod 2)) h
    push_cast at h2
    have hvw : (v : ZMod 2) = (w : ZMod 2) := by
      apply (show ∀ a b : ZMod 2, a^2 + b^2 = 0 → a = b by decide)
      simpa only [show (7 : ZMod 2) = 1 by decide, show (5 : ZMod 2) = 1 by decide,
        show (70 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide,
        one_mul, zero_mul, sub_zero] using h2
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w t 7).mp hw7
    have hvdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub v (3*t) 5).mp hv5
    have hpar := (ZMod.intCast_eq_intCast_iff_dvd_sub v w 2).mp hvw
    let B : ℤ := t - 5*z
    have hydiv : 10 ∣ 3*B-v := by
      dsimp [B]
      omega
    obtain ⟨y, hy⟩ := hydiv
    let x : ℤ := B - 3*y
    have ht : x+3*y+5*z=t := by
      dsimp [x, B]
      omega
    have hv' : 3*x-y=v := by
      dsimp [x]
      omega
    have hw' : x+3*y-2*z=w := by
      dsimp [x, B]
      omega
    refine ⟨x, y, z, ?_, ht⟩
    have hnorm := norm35_identity x y z
    rw [hv', hw', ht] at hnorm
    linarith

private theorem intCast_sq_sign {p : ℕ} [Fact (Nat.Prime p)] (a b : ℤ)
    (h : (a : ZMod p)^2 = (b : ZMod p)^2) :
    (a : ZMod p) = (b : ZMod p) ∨ ((-a : ℤ) : ZMod p) = (b : ZMod p) := by
  have hprod : ((a : ZMod p) - b) * ((a : ZMod p) + b) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hprod with hdiff | hsum
  · exact Or.inl (sub_eq_zero.mp hdiff)
  · right
    push_cast
    linear_combination -hsum

theorem norm26 (N t : ℤ) :
    (∃ x y z : ℤ, x^2+y^2+z^2=N ∧ x+3*y+4*z=t) ↔
      ∃ V W : ℤ, 26*V^2+W^2=78*N-3*t^2 := by
  constructor
  · rintro ⟨x,y,z,hn,ht⟩
    refine ⟨x+y-z,-7*x+5*y-2*z,?_⟩
    rw [← hn, ← ht]
    ring
  · rintro ⟨v,w,h⟩
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hw13 : (w : ZMod 13)^2 = ((6*t : ℤ) : ZMod 13)^2 := by
      have hc := congrArg (fun a : ℤ => (a : ZMod 13)) h
      push_cast at hc ⊢
      linear_combination (norm := (ring_nf; simp [show (78 : ZMod 13) = 0 by decide,
        show (39 : ZMod 13) = 0 by decide, show (26 : ZMod 13) = 0 by decide])) hc
    obtain ⟨W,hW,hmW⟩ : ∃ W : ℤ, W^2=w^2 ∧ (W : ZMod 13) = ((6*t : ℤ) : ZMod 13) := by
      rcases intCast_sq_sign w (6*t) hw13 with hpos | hneg
      · exact ⟨w,rfl,hpos⟩
      · exact ⟨-w,by ring,hneg⟩
    have h' : 26*v^2+W^2=78*N-3*t^2 := by rw [hW,h]
    have hv3 : (v : ZMod 3)^2 = ((2*W : ℤ) : ZMod 3)^2 := by
      have hc := congrArg (fun a : ℤ => (a : ZMod 3)) h'
      push_cast at hc ⊢
      linear_combination (norm := (ring_nf; simp [show (27 : ZMod 3) = 0 by decide,
        show (78 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide])) -hc
    obtain ⟨V,hV,hmV⟩ : ∃ V : ℤ, V^2=v^2 ∧ (V : ZMod 3) = ((2*W : ℤ) : ZMod 3) := by
      rcases intCast_sq_sign v (2*W) hv3 with hpos | hneg
      · exact ⟨v,rfl,hpos⟩
      · exact ⟨-v,by ring,hneg⟩
    have hVW : 26*V^2+W^2=78*N-3*t^2 := by rw [hV,h']
    have hw2 : (W : ZMod 2)^2 = (t : ZMod 2)^2 := by
      have hc := congrArg (fun a : ℤ => (a : ZMod 2)) hVW
      push_cast at hc
      linear_combination (norm := (ring_nf; simp [show (78 : ZMod 2) = 0 by decide,
        show (4 : ZMod 2) = 0 by decide, show (26 : ZMod 2) = 0 by decide])) hc
    have hm2 : (W : ZMod 2) = (t : ZMod 2) := by
      rcases intCast_sq_sign W t hw2 with hpos | hneg
      · exact hpos
      · push_cast at hneg
        linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])) hneg
    have hr13 := (ZMod.intCast_eq_intCast_iff W (6*t) 13).mp hmW
    have hr3 := (ZMod.intCast_eq_intCast_iff V (2*W) 3).mp hmV
    have hr2 := (ZMod.intCast_eq_intCast_iff W t 2).mp hm2
    unfold Int.ModEq at hr13 hr3 hr2
    obtain ⟨x,hx⟩ : 78 ∣ 3*t+26*V-7*W := by omega
    obtain ⟨y,hy⟩ : 78 ∣ 9*t+26*V+5*W := by omega
    obtain ⟨z,hz⟩ : 78 ∣ 12*t-26*V-2*W := by omega
    refine ⟨x,y,z,?_,by omega⟩
    have hs : 6084*(x^2+y^2+z^2-N)=0 := by
      linear_combination 78*hVW - congrArg (fun a : ℤ => a^2) hx -
        congrArg (fun a : ℤ => a^2) hy - congrArg (fun a : ℤ => a^2) hz
    omega

private theorem exception253_cast (p : ℕ) (n V W : ℤ)
    (h : 7 * V^2 + 5 * W^2 = n) :
    (7 * (V : ZMod p)^2 + 5 * (W : ZMod p)^2) = (n : ZMod p) := by
  have hc := congrArg (fun x : ℤ => (x : ZMod p)) h
  push_cast at hc
  exact hc

private theorem exception253_dvd (p : ℕ) (n V W : ℤ)
    [NeZero p]
    (cert : ∀ v w : ZMod p, 7 * v^2 + 5 * w^2 = 0 → v = 0 ∧ w = 0)
    (hn : (p : ℤ) ∣ n) (h : 7 * V^2 + 5 * W^2 = n) :
    ((p : ℤ)^2) ∣ n := by
  have hcast := exception253_cast p n V W h
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n p).2 hn] at hcast
  obtain ⟨hv, hw⟩ := cert _ _ hcast
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).1 hv
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd W p).1 hw
  refine ⟨7 * v^2 + 5 * w^2, ?_⟩
  rw [← h, hv, hw]
  ring

private theorem exception253_mod4 (s V W : ℤ)
    (hs : s % 2 = 0)
    (h : 7 * V^2 + 5 * W^2 = 70 * 253 - 2 * s^4) : False := by
  have he : (2 : ℤ) ∣ s := ⟨s / 2, by omega⟩
  obtain ⟨k, rfl⟩ := he
  have hcast := exception253_cast 4 _ V W h
  push_cast at hcast
  have ht : (17710 - 2 * (2 * (k : ZMod 4))^4 : ZMod 4) = 2 := by
    ring_nf
    rw [show (32 : ZMod 4) = 0 by decide, mul_zero, sub_zero]
    decide
  rw [ht] at hcast
  exact (by decide : ∀ v w : ZMod 4, 7 * v^2 + 5 * w^2 ≠ 2) _ _ hcast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem exception253_nonneg (s V W : ℤ)
    (hs : 0 ≤ s) (h : 7*V^2+5*W^2=70*253-2*s^4) : False := by
  have hs9 : s ≤ 9 := by
    by_contra! hs10
    have hs2 : 100 ≤ s^2 := by nlinarith [sq_nonneg (s - 10)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (show 0 ≤ s^2 + 100 by positivity),
      sq_nonneg V, sq_nonneg W]
  interval_cases s <;> try exact exception253_mod4 _ _ _ (by decide) h
  · have hd : (19 : ℤ)^2 ∣ 17708 :=
      exception253_dvd 19 17708 V W (by decide) (by decide) (by convert h using 1; norm_num)
    exact (by decide : ¬ (19 : ℤ)^2 ∣ 17708) hd
  · have hd : (41 : ℤ)^2 ∣ 17548 :=
      exception253_dvd 41 17548 V W (by decide) (by decide) (by convert h using 1; norm_num)
    exact (by decide : ¬ (41 : ℤ)^2 ∣ 17548) hd
  · have hn : 7*V^2+5*W^2 = 16460 := by convert h using 1; norm_num
    have hm := exception253_cast 25 16460 V W hn
    rw [show ((16460 : ℤ) : ZMod 25) = 10 by decide] at hm
    exact (by decide : ∀ v w : ZMod 25, 7 * v^2 + 5 * w^2 ≠ 10) _ _ hm
  · have hn : 7*V^2+5*W^2 = 12908 := by convert h using 1; norm_num
    have hm := exception253_cast 49 12908 V W hn
    rw [show ((12908 : ℤ) : ZMod 49) = 21 by decide] at hm
    exact (by decide : ∀ v w : ZMod 49, 7 * v^2 + 5 * w^2 ≠ 21) _ _ hm
  · have hd : (31 : ℤ)^2 ∣ 4588 :=
      exception253_dvd 31 4588 V W (by decide) (by decide) (by convert h using 1; norm_num)
    exact (by decide : ¬ (31 : ℤ)^2 ∣ 4588) hd

theorem exception253 : ¬ ∃ s V W : ℤ, 7*V^2+5*W^2=70*253-2*s^4 := by
  rintro ⟨s, V, W, h⟩
  by_cases hs : 0 ≤ s
  · exact exception253_nonneg s V W hs h
  · apply exception253_nonneg (-s) V W (by omega)
    calc
      7*V^2+5*W^2 = 70*253-2*s^4 := h
      _ = 70*253-2*(-s)^4 := by ring

private def Exists35 (N d : ℤ) :=
  ∃ x y z s : ℤ, x^2+y^2+z^2=N ∧ x+3*y+5*z=d*s^2

private theorem lift35_step (N : ℤ) (h1 : Exists35 N 1) (h2 : Exists35 N 2) :
    Exists35 (4*N) 1 ∧ Exists35 (4*N) 2 := by
  obtain ⟨x₁, y₁, z₁, s₁, hn₁, ht₁⟩ := h1
  obtain ⟨x₂, y₂, z₂, s₂, hn₂, ht₂⟩ := h2
  constructor
  · refine ⟨2*x₂, 2*y₂, 2*z₂, 2*s₂, ?_, ?_⟩
    · linear_combination 4 * hn₂
    · linear_combination 2 * ht₂
  · refine ⟨2*x₁, 2*y₁, 2*z₁, s₁, ?_, ?_⟩
    · linear_combination 4 * hn₁
    · linear_combination 2 * ht₁

theorem lift35 (m k : ℕ) (hk : Odd k)
    (h1 : Exists35 (2*(m:ℤ)) 1) (h2 : Exists35 (2*(m:ℤ)) 2) :
    Exists35 (2^k*(m:ℤ)) 1 ∧ Exists35 (2^k*(m:ℤ)) 2 := by
  obtain ⟨j, rfl⟩ := hk
  induction j with
  | zero => simpa using And.intro h1 h2
  | succ j ih =>
      have hexp : 2 * (j+1) + 1 = (2*j+1) + 2 := by omega
      have hscale : (2 : ℤ)^(2*(j+1)+1)*(m:ℤ) =
          4*(2^(2*j+1)*(m:ℤ)) := by
        rw [hexp, pow_add]
        ring
      rw [hscale]
      exact lift35_step _ ih.1 ih.2

theorem zero35 (a d : ℕ) (u v : ℤ) (hf : (a:ℤ)=3*u^2+u*v+3*v^2) :
    Exists35 (2*((a*d^2 : ℕ):ℤ)) 1 ∧ Exists35 (2*((a*d^2 : ℕ):ℤ)) 2 := by
  let x : ℤ := d*(u-2*v)
  let y : ℤ := d*(-2*u-v)
  let z : ℤ := d*(u+v)
  have hn : x^2+y^2+z^2=2*((a*d^2 : ℕ):ℤ) := by
    dsimp [x, y, z]
    rw [hf]
    ring
  have ht : x+3*y+5*z=0 := by
    dsimp [x, y, z]
    ring
  exact ⟨⟨x, y, z, 0, hn, by simpa using ht⟩, ⟨x, y, z, 0, hn, by simpa using ht⟩⟩

/-- The nonprincipal reduced form of discriminant -35 provides zero-dot witnesses. -/
def H1 : Prop :=
  ∀ a : ℕ, Odd a → (a % 5 = 2 ∨ a % 5 = 3) →
    (∃ b : ℤ, (a : ℤ) ∣ b^2 + 35) → ∃ u v : ℤ, (a : ℤ) = 3*u^2 + u*v + 3*v^2

/-- At valuation one, omit square multiples of the odd parts covered by H1. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    (¬ ∃ a d : ℕ, Odd a ∧ (a % 5 = 2 ∨ a % 5 = 3) ∧
      (∃ b : ℤ, (a : ℤ) ∣ b^2 + 35) ∧ m = a*d^2) →
    ∀ e : ℤ, e = 1 ∨ e = 2 →
      ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 140*(m : ℤ) - 2*(e*s^2)^2

/-- The odd one-mod-four targets, apart from the proved exception 253. -/
def H3 : Prop :=
  ∀ n : ℕ, n ≠ 63 → ∃ s V W : ℤ,
    7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4

/-- The 1-3-4 branch as a sum of a square and 26 times a square. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → n % 8 ≠ 7 → ∃ s V W : ℤ,
    26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a283269.main := by
  intro hclass hres hodd hlast
  have hev (k m : ℕ) (hk : Odd k) (hm : Odd m) :
      Exists35 (2^k*(m:ℤ)) 1 ∧ Exists35 (2^k*(m:ℤ)) 2 := by
    by_cases h : ∃ a d : ℕ, Odd a ∧ (a%5=2 ∨ a%5=3) ∧
        (∃ b : ℤ, (a:ℤ) ∣ b^2+35) ∧ m=a*d^2
    · obtain ⟨a,d,ha,h5,hr,rfl⟩ := h
      obtain ⟨u,v,hf⟩ := hclass a ha h5 hr
      have hz := zero35 a d u v hf
      exact lift35 _ k hk hz.1 hz.2
    · have base (e : ℤ) (hed : e=1 ∨ e=2) : Exists35 (2*(m:ℤ)) e := by
        obtain ⟨s,V,W,he⟩ := hres m hm h e hed
        obtain ⟨x,y,z,hn,ht⟩ := (norm35 (2*(m:ℤ)) (e*s^2)).2
          ⟨V,W,by linear_combination he⟩
        exact ⟨x,y,z,s,hn,ht⟩
      exact lift35 m k hk (base 1 (Or.inl rfl)) (base 2 (Or.inr rfl))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m hk hm
    obtain ⟨x,y,z,s,hn,ht⟩ := (hev k m hk hm).1
    exact ⟨x,y,z,by simpa using hn,s,by simpa [pow_two] using ht⟩
  · intro n
    constructor
    · intro hbad
      by_contra hne
      obtain ⟨s,V,W,he⟩ := hodd n hne
      obtain ⟨x,y,z,hn,ht⟩ := (norm35 (4*(n:ℤ)+1) (s^2)).2 ⟨V,W,by linear_combination he⟩
      exact hbad ⟨x,y,z,by simpa using hn,s,by simpa [pow_two] using ht⟩
    · rintro rfl ⟨x,y,z,hn,s,ht⟩
      obtain ⟨V,W,he⟩ := (norm35 253 (s^2)).1 ⟨x,y,z,by norm_num at hn; exact hn,by simpa [pow_two] using ht⟩
      exact exception253 ⟨s,V,W,by linear_combination he⟩
  · intro k m hk hm
    exact (hev k m hk hm).2
  · intro n hn h8
    obtain ⟨s,V,W,he⟩ := hlast n hn h8
    obtain ⟨x,y,z,hs,ht⟩ := (norm26 (n:ℤ) (s^2)).2 ⟨V,W,by linear_combination he⟩
    exact ⟨x,y,z,hs,s,by simpa [pow_two] using ht⟩


end OMA.R_oeis_a283269_R2
