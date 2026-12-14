import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3

-- Credit: @NotoriousPyro

/- Hardwire both unary inputs to a padded decision machine. The remaining
circuit sees only the clause mask. The lower bound is a nonuniform
hypothesis, stronger than the original uniform time lower bound. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1
open ComplexityTheory

private lemma cost (A d t : ℕ) (ht : 0 < t) :
    2 + A*(3*t+3*2^(4*t^3+12)+(2*t^4)^3+3)^d ≤ 2^((A+2+20*d)*t^3) := by
  have pos : 1 ≤ t^3 := by exact Nat.succ_le_of_lt (by positivity)
  have cube : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have h : t ≤ 2^(t^3) := cube.trans (Nat.lt_two_pow_self).le
  have a : t ≤ 2^(16*t^3) := h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 2^(4*t^3+12) ≤ (2:ℕ)^(16*t^3) := Nat.pow_le_pow_right (by decide) (by omega)
  have m : (2*t^4)^3 ≤ 2^(16*t^3) := by
    calc
      _ ≤ (2*(2^(t^3))^4)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) _
      _ = 2^((1+t^3*4)*3) := by rw [pow_mul,pow_add,pow_mul,pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have base : 3*t+3*2^(4*t^3+12)+(2*t^4)^3+3 ≤ 2^(20*t^3) := by
    have r : 2^(16*t^3+4) ≤ (2:ℕ)^(20*t^3) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at r
    omega
  have coef : A+2 ≤ 2^((A+2)*t^3) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  conv_rhs => rw [Nat.add_mul,pow_add,show 20*d*t^3 = 20*t^3*d by ring,pow_mul 2 (20*t^3) d]
  have big := Nat.pow_le_pow_left base d
  have nonzero : 1 ≤ ((2:ℕ)^(20*t^3))^d := by exact Nat.succ_le_of_lt (by positivity)
  nlinarith [Nat.mul_le_mul coef big]

def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    ∃ A d : ℕ, ∀ (a b : List Bool) (n : ℕ), 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ 2 + A*(3*a.length+3*b.length+n+3)^d ∧
        ∀ x : List Bool, x.length = n → run c x = test ((a,b),x)

def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  ∀ C : ℕ, ∃ t : ℕ, 0 < t ∧
    ¬ ∃ c : Circuit, valid ((2*t^4)^3) c ∧ c.1.length ≤ 2^(C*t^3) ∧
      ∀ mask : List Bool, mask.length=(2*t^4)^3 → (run c mask = true ↔ sat (t^4) mask)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3.H1 := by
  intro compile hard
  rintro ⟨test,fast,correct⟩
  obtain ⟨A,d,build⟩ := compile test fast
  obtain ⟨t,ht,lower⟩ := hard (A+2+20*d)
  obtain ⟨c,v,size,run⟩ := build (List.replicate t false)
    (List.replicate (2^(4*t^3+12)) false) ((2*t^4)^3) (by positivity)
  simp only [List.length_replicate] at size
  apply lower
  refine ⟨c,v,size.trans (cost A d t ht),fun x hx => ?_⟩
  rw [run x hx]
  exact correct t ht x hx

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1


