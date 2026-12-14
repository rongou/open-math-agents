import OMAReductions.R_OeisA231830_conjecture_R1

namespace OMA.R_OeisA231830_conjecture_R1_H2_R1

-- The nonzero squares in the field restrict the length of a first-hit orbit.
def H1 : Prop := ∀ (p : ℕ), p.Prime → p % 4 = 1 → 1000 < p →
  ∀ r : ℕ → ℕ, r 0 = 4 → (∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % p) →
  ∀ n, r n + 1 = p → 2 * (n + 1) ≤ p - 1

-- Only indices at which the orbit hits minus one in the field need a lift test.
-- The digit update is affine, using only the residue and the previous digit.
def H2 : Prop := ∀ (p : ℕ), p.Prime → p % 4 = 1 → 1000 < p →
  ∀ r d : ℕ → ℕ, r 0 = 4 → d 0 = 0 →
    (∀ i, r (i + 1) = (r i * (r i + 1) ^ 2) % p) →
    (∀ i, d (i + 1) = ((r i * (r i + 1) ^ 2) / p + d i * (r i + 1) * (3 * r i + 1)) % p) →
    ∀ n, 2 * (n + 1) ≤ p - 1 → r n + 1 = p → d n + 1 ≠ p

lemma digit_step (p r d : ℕ) (hp : 0 < p) :
    ((r + p*d) * (r + p*d + 1)^2) % (p^2) =
    (r * (r+1)^2) % p + p * (((r * (r+1)^2) / p + d*(r+1)*(3*r+1)) % p) := by
  let f := r * (r + 1)^2
  let s := d * (r+1) * (3*r+1)
  have poly : (r+p*d)*(r+p*d+1)^2 = f + p*s + p^2*(3*r*d^2+2*d^2+p*d^3) := by
    dsimp [f,s]; ring
  rw [poly, Nat.add_mul_mod_self_left]
  change (f+p*s) % (p^2) = f%p + p*((f/p+s)%p)
  rw [show f+p*s = f%p + p*(f/p+s) by rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]]
  let t := f/p+s
  change (f%p+p*t) % (p^2) = f%p+p*(t%p)
  have decomp : f%p+p*t = (f%p+p*(t%p)) + p^2*(t/p) := by
    calc
      f%p+p*t = f%p+p*(t%p+p*(t/p)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have small : f%p+p*(t%p) < p^2 := by
    calc
      _ < p + p*(t%p) := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
      _ = p*(t%p+1) := by ring
      _ ≤ p*p := Nat.mul_le_mul_left p (Nat.mod_lt _ hp)
      _ = _ := by ring
  rw [decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem main : H1 → H2 → OMA.R_OeisA231830_conjecture_R1.H2 := by
  intro bound lift p hp hres hlarge n _
  let r : ℕ → ℕ := Nat.rec 4 (fun _ z => (z * (z+1)^2) % p)
  let d : ℕ → ℕ := Nat.rec 0 (fun i z => ((r i*(r i+1)^2)/p + z*(r i+1)*(3*r i+1)) % p)
  let x : ℕ → ℕ := Nat.rec (4 % p^2) (fun _ z => (z*(z+1)^2) % (p^2))
  have hr (i : ℕ) : r i < p := by
    cases i with
    | zero => change 4 < p; omega
    | succ i => exact Nat.mod_lt _ hp.pos
  have hd (i : ℕ) : d i < p := by
    cases i with
    | zero => exact hp.pos
    | succ i => exact Nat.mod_lt _ hp.pos
  have hx (i : ℕ) : x i = r i + p * d i := by
    induction i with
    | zero => change 4 % p^2 = 4 + p*0; rw [Nat.mod_eq_of_lt (by nlinarith : 4 < p^2)]; simp
    | succ i ih =>
      change (x i*(x i+1)^2) % (p^2) = _
      rw [ih]; exact digit_step p (r i) (d i) hp.pos
  change (x n + 1) % (p^2) ≠ 0
  intro hzero
  have hlow := hr n
  have hhigh := hd n
  have hle : x n + 1 ≤ p^2 := by
    rw [hx]
    calc
      r n + p*d n + 1 ≤ p + p*d n := by omega
      _ = p*(d n+1) := by ring
      _ ≤ p*p := Nat.mul_le_mul_left _ hhigh
      _ = _ := by ring
  have heq : x n + 1 = p^2 := by
    by_contra! h
    rw [Nat.mod_eq_of_lt (by omega)] at hzero
    omega
  rw [hx] at heq
  have htop : d n + 1 = p := by
    by_contra! h
    have hstrict := Nat.mul_lt_mul_of_pos_left (show d n + 1 < p by omega) hp.pos
    nlinarith
  have hroot : r n + 1 = p := by nlinarith
  exact lift p hp hres hlarge r d rfl rfl (fun _ => rfl) (fun _ => rfl) n
    (bound p hp hres hlarge r rfl (fun _ => rfl) n hroot) hroot htop

end OMA.R_OeisA231830_conjecture_R1_H2_R1
