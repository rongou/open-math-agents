import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1

-- Reduction Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1.R1 of step Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1
-- Credit: @gjervis-max

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1

/- Count signed, ordered triples on a sphere of squared radius m.
H1 is a lower bound on the total count for m = 3 mod 8.
H2 is cancellation in a fixed residue class on spheres with v5(m) = 1.
Both are analytic inputs. The proof below extracts a lattice point and
performs the integral descent from m = 5n.

Motivation for the constants (informal). Write r_d(n) for the count for
x²+y²+d z². On the spheres of H2 exactly one coordinate vanishes mod 5.
For that coordinate in last position the two disjoint lines a = ±2b mod 5
give two copies of r_5(n) by the determinant-five change of variables.
Requiring 25 to divide the last coordinate gives two copies of r_125(n).
Thus R = 6 r_5(n), A = 2 r_125(n). The two forms have equal finite
densities by scaling z away from 5 and counting 20 nonsingular solutions
mod 5 at 5. Their real densities have ratio 5. Siegel's formula therefore
cancels the genus terms in R - 15 A. The exponent 15/32 lies strictly
between 1/2 - 1/30 and 1/2 - 1/64.

Sources: B. Z. Moroz, Astérisque 209 (1992), pp. 275–276, Thms. 1–2,
https://numdam.org/item/AST_1992__209__275_0.pdf
J. Hanke, Some recent results about (ternary) quadratic forms, (2.1).
Parent reduction by @sjortiz, PR 129597. -/


theorem selectSign (a b : Int) (h : 5 ∣ a^2 + b^2) :
    ∃ d : Int, d^2 = b^2 ∧ 5 ∣ a+2*d ∧ 5 ∣ d-2*a := by
  have tab : ∀ i j : Fin 5,
      (i.val*i.val + j.val*j.val) % 5 = 0 →
      (i.val + 2*j.val) % 5 = 0 ∨ i.val % 5 = 2*j.val % 5 := by decide
  let i : Fin 5 := ⟨(a%5).toNat, by omega⟩
  let j : Fin 5 := ⟨(b%5).toNat, by omega⟩
  have ia : (i.val : Int) = a%5 := by change ((a%5).toNat : Int) = a%5; omega
  have jb : (j.val : Int) = b%5 := by change ((b%5).toNat : Int) = b%5; omega
  have eq : (i.val*i.val + j.val*j.val) % 5 = 0 := by
    rw [Int.dvd_iff_emod_eq_zero, show a^2 = a*a by grind, show b^2 = b*b by grind, Int.add_emod,
      Int.mul_emod a a, Int.mul_emod b b, ← Int.add_emod, ← ia, ← jb] at h
    omega
  rcases tab i j eq with h1 | h1
  · exact ⟨b,rfl,by omega,by omega⟩
  · exact ⟨-b,by grind,by omega,by omega⟩

theorem descend (n : Nat) (a b c : Int)
    (he : a^2+b^2+c^2 = 5*(n:Int)) (hc : 25 ∣ c) :
    ∃ x y z : Nat, x^2+y^2+125*z^2=n := by
  obtain ⟨z,rfl⟩ := hc
  have eq : a^2+b^2 = 5*((n:Int)-125*z^2) := by grind
  obtain ⟨d,hd,⟨x,hx⟩,⟨y,hy⟩⟩ := selectSign a b ⟨_,eq⟩
  have id : (5*x)^2+(5*y)^2=5*(a^2+b^2) := by
    rw [← hx, ← hy]
    grind
  have e : x^2+y^2+125*z^2=(n:Int) := by grind
  refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.ofNat_inj.mp ?_⟩
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Int.natCast_add, Int.natCast_add, Int.natCast_mul 125, Int.natAbs_mul_self, Int.natAbs_mul_self, Int.natAbs_mul_self]
  grind

def H1 : Prop :=
  ∃ N : Nat, ∀ m : Nat, N ≤ m → m % 8 = 3 →
    let line := (List.range (2*m+1)).map (fun i : Nat => (i : Int) - (m : Int))
    let cube := line.flatMap fun a => line.flatMap fun b => line.map fun c => (a,b,c)
    let sphere := cube.filter fun t => decide (t.1^2+t.2.1^2+t.2.2^2 = (m : Int))
    m^15 < sphere.length^32

def H2 : Prop :=
  ∃ N : Nat, ∀ m : Nat, N ≤ m → m % 8 = 3 → 5 ∣ m → ¬ 25 ∣ m →
    let line := (List.range (2*m+1)).map (fun i : Nat => (i : Int) - (m : Int))
    let cube := line.flatMap fun a => line.flatMap fun b => line.map fun c => (a,b,c)
    let sphere := cube.filter fun t => decide (t.1^2+t.2.1^2+t.2.2^2 = (m : Int))
    let sector := sphere.filter fun t => decide (25 ∣ t.2.2)
    ((sphere.length : Int) - 15*(sector.length : Int)).natAbs^32 ≤ m^15

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1.H1 := by
  intro h₁ h₂
  apply Filter.eventually_atTop.mpr
  obtain ⟨B, lower⟩ := h₁
  obtain ⟨C, upper⟩ := h₂
  refine ⟨B+C, ?_⟩
  intro n hn h8 h5
  let m := 5*n
  have hm : m % 8 = 3 := by unfold m; omega
  have hl := lower m (by unfold m; omega) hm
  have hu := upper m (by unfold m; omega) hm (by unfold m; omega) (by unfold m; omega)
  let line := (List.range (2*m+1)).map (fun i : Nat => (i : Int) - (m : Int))
  let cube := line.flatMap fun a => line.flatMap fun b => line.map fun c => (a,b,c)
  let sphere := cube.filter fun t => decide (t.1^2+t.2.1^2+t.2.2^2 = (m : Int))
  let sector := sphere.filter fun t => decide (25 ∣ t.2.2)
  change m^15 < sphere.length^32 at hl
  change ((sphere.length : Int) - 15*(sector.length : Int)).natAbs^32 ≤ m^15 at hu
  have hne : sector ≠ [] := by
    intro he
    rw [he] at hu
    have hb : sphere.length^32 ≤ m^15 := by simpa using hu
    exact Nat.not_le_of_lt hl hb
  obtain ⟨⟨a,b,c⟩,ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hs,hc⟩ := List.mem_filter.mp ht
  have he := of_decide_eq_true (List.mem_filter.mp hs).2
  apply descend n a b c _ (of_decide_eq_true hc)
  change a^2+b^2+c^2 = (↑(5*n) : Int) at he
  rw [Int.natCast_mul, show ((5 : Nat) : Int) = 5 by rfl] at he
  exact he

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1
