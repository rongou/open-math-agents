import OMAStatements.S_oeis_a228858

/-!
# OEIS A228858. Integer areas with prescribed numbers of triangles

Source https://oeis.org/A228858. The semiperimeter change of variables and
the limitation of scaling by a single large prime were noted by
perturbedmuffin on the A228858 collaboration board on December 6, 2026.

We prove that for each positive odd T, an area 72 T² can be extended to
72 (T P)² with exactly one additional unordered triangle. Start with T = 1.
Write P = a b (a+6b) (a-6b) and set X = a, Y = 6b. The new triangle comes
from the identity

  (X+Y)(X-Y)³ + (X+Y)³(X-Y) + 2Y⁴ = 2X⁴.

The finite classification lemma proves uniqueness among polynomial
identities after removing common factors. To rule out coincidences at
specific values, we select a squarefree product P inside a large box.
A logarithmic weight gives four large prime factors. For fixed cofactors
we use the lattice of divisibility conditions to count each nonidentity
zero set. A separate convergent sum handles all possible new solutions
that only involve the cofactors. All prime estimates used below follow
from the factorial factorization and Chebyshev's elementary upper bound.
-/

/-! ## Finite classification of exponent patterns by testing four rational directions. -/

section
namespace Heronian

abbrev Row := ℕ × ℕ × ℕ × ℕ

def deg (p : Row) := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

def code (p : Row) := ((p.1 * 5 + p.2.1) * 5 + p.2.2.1) * 5 + p.2.2.2

def rows : List Row :=
  (List.range 5).flatMap fun i => (List.range (5 - i)).flatMap fun j =>
    (List.range (5 - i - j)).map fun k => (i,j,k,4-i-j-k)

lemma in_rows (p : Row) (h : deg p = 4) : p ∈ rows := by
  rcases p with ⟨i,j,k,l⟩
  unfold deg at h
  dsimp at h
  simp only [rows, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨i, by omega, j, by omega, k, by omega, ?_⟩
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by dsimp; omega)))

def other (p q r : Row) : Row :=
  (4-p.1-q.1-r.1,4-p.2.1-q.2.1-r.2.1,4-p.2.2.1-q.2.2.1-r.2.2.1,4-p.2.2.2-q.2.2.2-r.2.2.2)

def val (p : Row) (x y : ℤ) : ℤ :=
  x^p.1 * y^p.2.1 * (x+y)^p.2.2.1 * (x-y)^p.2.2.2

def bal (a b c d : ℤ) : Prop :=
  (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ d ≤ 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
  (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ 0 ≤ d → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)

instance (a b c d : ℤ) : Decidable (bal a b c d) := by unfold bal; infer_instance

def tests (p q r s : Row) (x y : ℤ) : Prop :=
  bal (val p x y) (val q x y) (val r x y) (val s x y)

instance (p q r s : Row) (x y : ℤ) : Decidable (tests p q r s x y) := by unfold tests; infer_instance

def good (p q r s : Row) : Prop :=
  deg s = 4 ∧ tests p q r s 1 0 ∧ tests p q r s 1 1 ∧ tests p q r s 0 1 ∧ tests p q r s (-1) 1

instance (p q r s : Row) : Decidable (good p q r s) := by unfold good; infer_instance

def cases9 : List (Row × Row × Row × Row) :=
  [((0,0,0,4),(1,3,0,0),(3,1,0,0),(0,0,4,0)),
   ((0,0,1,3),(0,0,3,1),(0,4,0,0),(4,0,0,0)),
   ((0,0,1,3),(0,3,1,0),(1,1,1,1),(3,0,1,0)),
   ((0,1,0,3),(0,1,3,0),(1,1,1,1),(3,1,0,0)),
   ((0,1,0,3),(0,3,1,0),(3,0,0,1),(1,0,3,0)),
   ((0,1,3,0),(0,3,0,1),(1,0,0,3),(3,0,1,0)),
   ((0,3,0,1),(1,1,1,1),(3,0,0,1),(0,0,3,1)),
   ((1,0,0,3),(1,1,1,1),(1,3,0,0),(1,0,3,0)),
   ((1,1,1,1),(1,1,1,1),(1,1,1,1),(1,1,1,1))]

def check9 (p q r : Row) : Bool :=
  decide (code p ≤ code q → code q ≤ code r → good p q r (other p q r) →
    (p,q,r,other p q r) ∈ cases9)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem table : (rows.all fun p => rows.all fun q => rows.all fun r => check9 p q r) = true := by
  decide +kernel

end Heronian
end

/-! ## The first two moments of the degrees force all four degrees to be four. -/

section
namespace Heronian

def Col (p q r s : Row) : Prop :=
  p.1+q.1+r.1+s.1 = 4 ∧ p.2.1+q.2.1+r.2.1+s.2.1 = 4 ∧
  p.2.2.1+q.2.2.1+r.2.2.1+s.2.2.1 = 4 ∧ p.2.2.2+q.2.2.2+r.2.2.2+s.2.2.2 = 4

def Rel (p q r s : Row) (a b c d : ℕ) : Prop :=
  ∀ x y : ℤ, (a : ℤ) * val p x y + b * val q x y + c * val r x y = d * val s x y

lemma test_of_rel {p q r s : Row} {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : Rel p q r s a b c d) (x y : ℤ) : tests p q r s x y := by
  have hp := hr x y
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have aa : ∀ z : ℤ, (a : ℤ)*z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left ha'.ne'
  have ab : ∀ z : ℤ, (b : ℤ)*z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left hb'.ne'
  have ac : ∀ z : ℤ, (c : ℤ)*z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left hc'.ne'
  have ad : ∀ z : ℤ, (d : ℤ)*z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left hd'.ne'
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have m₁ := mul_nonneg ha'.le h₁
    have m₂ := mul_nonneg hb'.le h₂
    have m₃ := mul_nonneg hc'.le h₃
    have m₄ := mul_nonpos_of_nonneg_of_nonpos hd'.le h₄
    exact ⟨aa _ (by omega), ab _ (by omega), ac _ (by omega), ad _ (by omega)⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have m₁ := mul_nonpos_of_nonneg_of_nonpos ha'.le h₁
    have m₂ := mul_nonpos_of_nonneg_of_nonpos hb'.le h₂
    have m₃ := mul_nonpos_of_nonneg_of_nonpos hc'.le h₃
    have m₄ := mul_nonneg hd'.le h₄
    exact ⟨aa _ (by omega), ab _ (by omega), ac _ (by omega), ad _ (by omega)⟩

lemma moment {A B C D u v w z : ℤ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (h0 : A+B+C=D) (h1 : A*u+B*v+C*w=D*z)
    (h2 : A*u^2+B*v^2+C*w^2=D*z^2) : u=z ∧ v=z ∧ w=z := by
  have h : A*(u-z)^2+B*(v-z)^2+C*(w-z)^2=0 := by
    linear_combination z^2 * h0 - 2*z*h1 + h2
  have hA := mul_nonneg ha.le (sq_nonneg (u-z))
  have hB := mul_nonneg hb.le (sq_nonneg (v-z))
  have hC := mul_nonneg hc.le (sq_nonneg (w-z))
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (show A*(u-z)^2=0 by omega)).resolve_left ha.ne')),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (show B*(v-z)^2=0 by omega)).resolve_left hb.ne')),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (show C*(w-z)^2=0 by omega)).resolve_left hc.ne'))⟩

lemma val_mul (p : Row) (x y t : ℤ) :
    val p (x*t) (y*t) = val p x y * t^deg p := by
  simp only [val,deg,← add_mul,← sub_mul,mul_pow,pow_add]
  ring

lemma val_pos (p : Row) : 0 < val p 2 1 := by
  unfold val
  norm_num

lemma degrees {p q r s : Row} {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (H : Col p q r s)
    (hr : Rel p q r s a b c d) : deg p = 4 ∧ deg q = 4 ∧ deg r = 4 ∧ deg s = 4 := by
  have h0 := hr 2 1
  have h1 := hr (2*2) (1*2)
  have h2 := hr (2*2^2) (1*2^2)
  simp only [val_mul,← mul_assoc] at h1 h2
  simp only [show ∀ n : ℕ, ((2:ℤ)^2)^n = (2^n)^2 from fun n => by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]] at h2
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  obtain ⟨hp,hq,hr'⟩ := moment (mul_pos ha' (val_pos p)) (mul_pos hb' (val_pos q))
    (mul_pos hc' (val_pos r)) h0 h1 h2
  have inj := pow_right_injective₀ (show (0:ℤ)<2 by decide) (by decide)
  have ep : deg p = deg s := inj hp
  have eq : deg q = deg s := inj hq
  have er : deg r = deg s := inj hr'
  unfold Col at H
  unfold deg at *
  omega

lemma table_of_rel {p q r s : Row} {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : code p ≤ code q) (h2 : code q ≤ code r)
    (H : Col p q r s) (hr : Rel p q r s a b c d) : (p,q,r,s) ∈ cases9 := by
  obtain ⟨ep,eq,er,es⟩ := degrees ha hb hc H hr
  have good' : good p q r s :=
    ⟨es,test_of_rel ha hb hc hd hr 1 0,test_of_rel ha hb hc hd hr 1 1,
      test_of_rel ha hb hc hd hr 0 1,test_of_rel ha hb hc hd hr (-1) 1⟩
  have hs : s = other p q r := by
    unfold Col at H
    unfold other
    apply Prod.ext
    · dsimp; omega
    apply Prod.ext
    · dsimp; omega
    apply Prod.ext <;> dsimp <;> omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table p (in_rows p ep)) q (in_rows q eq)) r (in_rows r er)
  rw [hs] at good' ⊢
  exact (of_decide_eq_true h) h1 h2 good'

end Heronian
end

/-! ## Five evaluations resolve the nine surviving patterns. -/

section
namespace Heronian

lemma no3 {z t : ℕ} (hz : 0 < z) (ht : 0 < t) (h : 3*z^4 = 4*t^4) : False := by
  have H := congrArg (fun m : ℕ => m.factorization 3) h
  have f : Nat.factorization 4 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp only [Nat.factorization_mul (show 3 ≠ 0 by decide) (pow_ne_zero 4 hz.ne'),
    Nat.factorization_mul (show 4 ≠ 0 by decide) (pow_ne_zero 4 ht.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Nat.prime_three.factorization_self, f, smul_eq_mul] at H
  omega

def same : Row := (1,1,1,1)

set_option maxHeartbeats 4000000 in
lemma classify {p q r s : Row} {a b c d W : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : code p ≤ code q) (h2 : code q ≤ code r)
    (H : Col p q r s) (hr : Rel p q r s a b c d)
    (hw : 0 < W) (hprod : a*b*c*d = 4*W^4)
    (hodd : p = (0,0,0,4) → 2*a ≠ W) :
    (p = same ∧ q = same ∧ r = same ∧ s = same) ∨
    (p = (0,0,1,3) ∧ q = (0,0,3,1) ∧ r = (0,4,0,0) ∧ s = (4,0,0,0) ∧
      a = W ∧ b = W ∧ c = 2*W ∧ d = 2*W) := by
  have ht := table_of_rel ha hb hc hd h1 h2 H hr
  simp only [cases9,List.mem_cons,List.not_mem_nil,or_false] at ht
  have x0 := hr 1 0
  have x1 := hr 0 1
  have x2 := hr 1 1
  have x3 := hr 2 1
  have x4 := hr 3 1
  clear hr h1 h2 H
  rcases ht with h|h|h|h|h|h|h|h|h <;> cases h <;>
    norm_num [val] at x0 x1 x2 x3 x4
  · exfalso
    apply hodd rfl
    have eb : b = 8*a := by omega
    have ec : c = 8*a := by omega
    have ed : d = a := by omega
    apply (Nat.pow_left_inj (show 4 ≠ 0 by decide)).mp
    apply Nat.mul_left_cancel (show 0 < 4 by decide)
    rw [← hprod, eb, ec, ed]
    ring
  · right
    have eb : b = a := by omega
    have ec : c = 2*a := by omega
    have ed : d = 2*a := by omega
    have ea : a = W := by
      apply (Nat.pow_left_inj (show 4 ≠ 0 by decide)).mp
      apply Nat.mul_left_cancel (show 0 < 4 by decide)
      rw [← hprod, eb, ec, ed]
      ring
    exact ⟨rfl,rfl,rfl,rfl,ea,by omega,by omega,by omega⟩
  · exfalso
    apply no3 ha hw
    rw [← hprod, show b = a by omega, show c = 3*a by omega, show d = a by omega]
    ring
  · exfalso
    apply no3 (show 0 < 2*a by omega) hw
    rw [← hprod, show b = a by omega, show c = 6*a by omega, show d = 8*a by omega]
    ring
  · exfalso; omega
  · exfalso; omega
  · exfalso
    apply no3 ha hw
    rw [← hprod, show b = 3*a by omega, show c = a by omega, show d = a by omega]
    ring
  · exfalso
    apply no3 (show 0 < 2*a by omega) hw
    rw [← hprod, show b = 6*a by omega, show c = 8*a by omega, show d = a by omega]
    ring
  · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩

end Heronian
end

/-! ## Ordered semiperimeter coordinates, finiteness and the initial count. -/

section
namespace Heronian
open OMA.S_oeis_a228858

abbrev Tri := ℕ × ℕ × ℕ

def sol (A : ℕ) : Set Tri :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 * t.2.1 * t.2.2 * (t.1 + t.2.1 + t.2.2) = A^2}

def sides (t : Tri) : Tri := (t.1+t.2.1,t.1+t.2.2,t.2.1+t.2.2)

lemma sides_mem {A : ℕ} {t : Tri} (h : t ∈ sol A) : sides t ∈ tri A := by
  rcases t with ⟨u,v,w⟩
  rcases h with ⟨hu,hv,hw,h⟩
  dsimp at *
  refine ⟨by dsimp [sides]; omega, by dsimp [sides]; omega, by dsimp [sides]; omega, ?_⟩
  dsimp [sides]
  have ht : (u:ℤ)*v*w*(u+v+w)=(A:ℤ)^2 := by exact_mod_cast h
  rw [← ht]
  ring

lemma sides_inj : Function.Injective sides := by
  rintro ⟨u,v,w⟩ ⟨a,b,c⟩ h
  simp only [sides,Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]
  omega

lemma sides_surj {A : ℕ} (ha : 0 < A) (t : Tri) (h : t ∈ tri A) :
    ∃ s, s ∈ sol A ∧ sides s = t := by
  rcases t with ⟨x,y,z⟩
  rcases h with ⟨hx,hy,hz,h⟩
  dsimp at *
  have h₁ : 0 < (x:ℤ)+y+z := by omega
  have h₂ : 0 < -(x:ℤ)+y+z := by omega
  have h₃ : 0 < (x:ℤ)-y+z := by omega
  have h₄ : 0 < (x:ℤ)+y-z := by
    by_contra! h'
    have t' := mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos h₁ h₂) h₃).le h'
    rw [← h] at t'
    have hp : 0 < 16*(A:ℤ)^2 := by positivity
    omega
  have he : ((x:ℤ)+y+z)%2=0 := by
    by_contra hn
    have o₁ : Odd ((x:ℤ)+y+z) := Int.odd_iff.mpr (by omega)
    have o₂ : Odd (-(x:ℤ)+y+z) := Int.odd_iff.mpr (by omega)
    have o₃ : Odd ((x:ℤ)-y+z) := Int.odd_iff.mpr (by omega)
    have o₄ : Odd ((x:ℤ)+y-z) := Int.odd_iff.mpr (by omega)
    have hn' := ((o₁.mul o₂).mul o₃).mul o₄
    rw [← h,Int.odd_iff] at hn'
    omega
  let u := (x+y-z)/2
  let v := (x+z-y)/2
  let w := (y+z-x)/2
  have h1 : (x:ℤ)+y+z=2*((u:ℤ)+v+w) := by unfold u v w; omega
  have h2 : -(x:ℤ)+y+z=2*(w:ℤ) := by unfold w; omega
  have h3 : (x:ℤ)-y+z=2*(v:ℤ) := by unfold v; omega
  have h4 : (x:ℤ)+y-z=2*(u:ℤ) := by unfold u; omega
  rw [h1,h2,h3,h4] at h
  refine ⟨(u,v,w), ⟨?_,?_,?_,?_⟩,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · change u*v*w*(u+v+w) = A^2
    have h' : (u:ℤ)*v*w*(u+v+w)=(A:ℤ)^2 := by linarith
    exact_mod_cast h'
  · simp only [sides,Prod.mk.injEq]; omega

lemma count_sol {A : ℕ} (ha : 0 < A) : (tri A).ncard = (sol A).ncard := by
  symm
  exact Set.ncard_congr (fun a _ => sides a) (fun _ h => sides_mem h)
    (fun _ _ _ _ h => sides_inj h) (by
      intro b hb
      obtain ⟨a,ha',e⟩ := sides_surj ha b hb
      exact ⟨a,ha',e⟩)

lemma bound_w {A u v w : ℕ} (h : (u,v,w) ∈ sol A) : w ≤ A := by
  rcases h with ⟨hu,hv,hw,h⟩
  dsimp at *
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  calc w^2 = 1*1*w*w := by ring
       _ ≤ u*v*w*(u+v+w) := by gcongr <;> omega
       _ = A^2 := h

lemma finite_sol (A : ℕ) : (sol A).Finite := by
  apply ((Set.finite_Iic A).prod ((Set.finite_Iic A).prod (Set.finite_Iic A))).subset
  rintro ⟨u,v,w⟩ h
  have h' := bound_w h
  rcases h with ⟨hu,hv,hw,_⟩
  dsimp at *
  exact ⟨show u ≤ A by omega,show v ≤ A by omega, h'⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma base_table : ((List.range 9).all fun u => (List.range 18).all fun v =>
    (List.range 73).all fun w => decide (0 < u → u ≤ v → v ≤ w →
      u*v*w*(u+v+w) = 72^2 → u=2 ∧ v=3 ∧ w=27)) = true := by
  decide +kernel

lemma count_72 : (sol 72).ncard=1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨(2,3,27),?_⟩
  ext ⟨u,v,w⟩
  constructor
  · intro h
    have hw := bound_w h
    rcases h with ⟨hp,hq,hr,h⟩
    dsimp at *
    have hu : u < 9 := by
      by_contra! hn
      have h' : 9*9*9*9 ≤ u*v*w*(u+v+w) := by gcongr <;> omega
      omega
    have hv : v < 18 := by
      by_contra! hn
      have h' : 1*18*18*18 ≤ u*v*w*(u+v+w) := by gcongr <;> omega
      omega
    simp only [Set.mem_singleton_iff,Prod.mk.injEq]
    have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp base_table
      u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)) w (List.mem_range.mpr (by omega))
    exact of_decide_eq_true H hp hq hr h
  · intro h
    simp only [Set.mem_singleton_iff,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    norm_num [sol]

end Heronian
end

/-! ## Distribute four copies of each selected prime among the four Heron factors. -/

section
namespace Heronian

def prod4 (B : Row) := B.1*B.2.1*B.2.2.1*B.2.2.2
def atom (B p : Row) (a : ℕ) :=
  a*B.1^p.1*B.2.1^p.2.1*B.2.2.1^p.2.2.1*B.2.2.2^p.2.2.2

lemma peel {p : ℕ} (hp : Nat.Prime p) (k m x y z w : ℕ) (h : x*y*z*w = p^k*m) :
    ∃ a b c d i j r l : ℕ, a*b*c*d = m ∧ i+j+r+l=k ∧
      x = p^i*a ∧ y = p^j*b ∧ z = p^r*c ∧ w = p^l*d := by
  induction k generalizing x y z w with
  | zero =>
    refine ⟨x,y,z,w,0,0,0,0,?_⟩
    simp_all
  | succ k ih =>
    rw [pow_succ',mul_assoc p (p^k) m] at h
    have hd : p ∣ x*y*z*w := ⟨_, h⟩
    simp only [hp.dvd_mul] at hd
    rcases hd with ((hx | hy) | hz) | hw
    · obtain ⟨x,rfl⟩ := hx
      rw [show p*x*y*z*w=p*(x*y*z*w) by ring] at h
      obtain ⟨a,b,c,d,i,j,r,l,hm,he,rfl,rfl,rfl,rfl⟩ := ih _ _ _ _ (Nat.mul_left_cancel hp.pos h)
      exact ⟨a,b,c,d,i+1,j,r,l,hm,by omega,by ring,rfl,rfl,rfl⟩
    · obtain ⟨y,rfl⟩ := hy
      rw [show x*(p*y)*z*w=p*(x*y*z*w) by ring] at h
      obtain ⟨a,b,c,d,i,j,r,l,hm,he,rfl,rfl,rfl,rfl⟩ := ih _ _ _ _ (Nat.mul_left_cancel hp.pos h)
      exact ⟨a,b,c,d,i,j+1,r,l,hm,by omega,rfl,by ring,rfl,rfl⟩
    · obtain ⟨z,rfl⟩ := hz
      rw [show x*y*(p*z)*w=p*(x*y*z*w) by ring] at h
      obtain ⟨a,b,c,d,i,j,r,l,hm,he,rfl,rfl,rfl,rfl⟩ := ih _ _ _ _ (Nat.mul_left_cancel hp.pos h)
      exact ⟨a,b,c,d,i,j,r+1,l,hm,by omega,rfl,rfl,by ring,rfl⟩
    · obtain ⟨w,rfl⟩ := hw
      rw [show x*y*z*(p*w)=p*(x*y*z*w) by ring] at h
      obtain ⟨a,b,c,d,i,j,r,l,hm,he,rfl,rfl,rfl,rfl⟩ := ih _ _ _ _ (Nat.mul_left_cancel hp.pos h)
      exact ⟨a,b,c,d,i,j,r,l+1,hm,by omega,rfl,rfl,rfl,by ring⟩

def Primes (B : Row) : Prop :=
  B.1.Prime ∧ B.2.1.Prime ∧ B.2.2.1.Prime ∧ B.2.2.2.Prime

lemma factor {B : Row} (hp : Primes B) {A x y z w : ℕ}
    (h : x*y*z*w=(A*prod4 B^2)^2) :
    ∃ (p q r s : Row) (a b c d : ℕ), Col p q r s ∧ a*b*c*d = A^2 ∧
      x = atom B p a ∧ y = atom B q b ∧ z = atom B r c ∧ w = atom B s d := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  rw [show (A*prod4 B^2)^2=B.1^4*(B.2.1^4*(B.2.2.1^4*(B.2.2.2^4*A^2))) by
     unfold prod4;ring] at h
  obtain ⟨x₁,y₁,z₁,w₁,i₁,j₁,k₁,l₁,hm₁,he₁,rfl,rfl,rfl,rfl⟩ := peel ha 4 _ _ _ _ _ h
  obtain ⟨x₂,y₂,z₂,w₂,i₂,j₂,k₂,l₂,hm₂,he₂,rfl,rfl,rfl,rfl⟩ := peel hb 4 _ _ _ _ _ hm₁
  obtain ⟨x₃,y₃,z₃,w₃,i₃,j₃,k₃,l₃,hm₃,he₃,rfl,rfl,rfl,rfl⟩ := peel hc 4 _ _ _ _ _ hm₂
  obtain ⟨a,b,c,d,i₄,j₄,k₄,l₄,hm₄,he₄,rfl,rfl,rfl,rfl⟩ := peel hd 4 _ _ _ _ _ hm₃
  refine ⟨(i₁,i₂,i₃,i₄),(j₁,j₂,j₃,j₄),(k₁,k₂,k₃,k₄),(l₁,l₂,l₃,l₄),
    a,b,c,d,⟨he₁,he₂,he₃,he₄⟩,hm₄,?_,?_,?_,?_⟩ <;> dsimp [atom] <;> ac_rfl

end Heronian
end

/-! ## Move from the sorted list of exponents back to the unordered factors. -/

section
namespace Heronian

def wt (p : Row) (a : ℕ) := a * 6^(p.1+p.2.2.1+p.2.2.2)

def Shape (B : Row) (T x y z : ℕ) : Prop :=
  (prod4 B ∣ x ∧ prod4 B ∣ y ∧ prod4 B ∣ z) ∨
    [x,y,z].Perm [T*B.2.2.1*B.2.2.2^3,T*B.2.2.1^3*B.2.2.2,2*T*(6*B.2.1)^4]

lemma wt_product {p q r s : Row} {a b c d T : ℕ}
    (h : Col p q r s) (hp : a*b*c*d=(72*T^2)^2) :
    wt p a * wt q b * wt r c * wt s d = 4*(6^4*T)^4 := by
  have ee : p.1+p.2.2.1+p.2.2.2 + (q.1+q.2.2.1+q.2.2.2) +
      (r.1+r.2.2.1+r.2.2.2) + (s.1+s.2.2.1+s.2.2.2) = 12 := by
    unfold Col at h; omega
  unfold wt
  calc
    _ = a*b*c*d * (6^((p.1+p.2.2.1+p.2.2.2) + (q.1+q.2.2.1+q.2.2.2) +
          (r.1+r.2.2.1+r.2.2.2) + (s.1+s.2.2.1+s.2.2.2))) := by
            simp only [pow_add]; ring
    _ = _ := by rw [ee,hp]; ring

lemma same_div (B : Row) (a : ℕ) : prod4 B ∣ atom B same a := by
  exact ⟨a,by simp [prod4,atom,same];ring⟩

def Rule (B : Row) (T d : ℕ) (s p q r : Row) (a b c : ℕ) : Prop :=
  Col p q r s → a*b*c*d=(72*T^2)^2 →
  Rel p q r s (wt p a) (wt q b) (wt r c) (wt s d) →
  Shape B T (atom B p a) (atom B q b) (atom B r c)

lemma ordered_rule {B : Row} {T : ℕ} (ht : Odd T) (d : ℕ) (s p q r : Row) (a b c : ℕ)
    (h1 : code p ≤ code q) (h2 : code q ≤ code r) : Rule B T d s p q r a b c := by
  intro h hp hr
  have t : 0 < T := by obtain ⟨k,hk⟩ := ht; omega
  have hp' : 0 < a*b*c*d := by rw [hp];positivity
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp')
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp')
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp')
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp')
  have hodd : p = (0,0,0,4) → 2*wt p a ≠ 6^4*T := by
    rintro rfl
    obtain ⟨k,hk⟩ := ht
    norm_num [wt]; omega
  have hP := wt_product h hp
  rcases classify (by unfold wt;positivity) (by unfold wt;positivity) (by unfold wt;positivity)
      (by unfold wt;positivity) h1 h2 h hr (by positivity) hP hodd with h0|hnew
  · rcases h0 with ⟨rfl,rfl,rfl,rfl⟩
    exact Or.inl ⟨same_div B a,same_div B b,same_div B c⟩
  · rcases hnew with ⟨rfl,rfl,rfl,rfl,e1,e2,e3,e4⟩
    norm_num [wt] at e1 e2 e3 e4
    have ea : a=T := by omega
    have eb : b=T := by omega
    have ec : c=2592*T := by omega
    right
    have h3 : 2592*T*B.2.1^4 = 2*T*(6*B.2.1)^4 := by ring
    simp [atom,ea,eb,ec,h3]

lemma swap_left {B : Row} {T d : ℕ} {s p q r : Row} {a b c : ℕ}
    (H : Rule B T d s q p r b a c) : Rule B T d s p q r a b c := by
  intro hc hp hr
  have hh := H (by unfold Col at *; omega) (by rw [mul_comm b a,hp]) (by
    intro x y
    rw [add_comm _ ((wt p a : ℤ)*val p x y)]
    exact hr x y)
  rcases hh with ⟨h1,h2,h3⟩ | he
  · exact Or.inl ⟨h2,h1,h3⟩
  · exact Or.inr ((List.Perm.swap _ _ _).trans he)

lemma swap_right {B : Row} {T d : ℕ} {s p q r : Row} {a b c : ℕ}
    (H : Rule B T d s p r q a c b) : Rule B T d s p q r a b c := by
  intro hc hp hr
  have hh := H (by unfold Col at *; omega) (by rw [mul_right_comm a c b,hp]) (by
    intro x y
    rw [add_right_comm]
    exact hr x y)
  rcases hh with ⟨h1,h2,h3⟩ | he
  · exact Or.inl ⟨h1,h3,h2⟩
  · exact Or.inr ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans he)

lemma any_rule {B : Row} {T : ℕ} (ht : Odd T) (d : ℕ) (s p q r : Row) (a b c : ℕ) :
    Rule B T d s p q r a b c := by
  rcases le_total (code p) (code q) with h|h
  · rcases le_total (code q) (code r) with g|g
    · exact ordered_rule ht _ _ _ _ _ _ _ _ h g
    · rcases le_total (code p) (code r) with v|v
      · exact swap_right (ordered_rule ht _ _ _ _ _ _ _ _ v g)
      · exact swap_right (swap_left (ordered_rule ht _ _ _ _ _ _ _ _ v h))
  · rcases le_total (code p) (code r) with g|g
    · exact swap_left (ordered_rule ht _ _ _ _ _ _ _ _ h g)
    · rcases le_total (code q) (code r) with v|v
      · exact swap_left (swap_right (ordered_rule ht _ _ _ _ _ _ _ _ v g))
      · exact swap_left (swap_right (swap_left (ordered_rule ht _ _ _ _ _ _ _ _ v h)))

def Quiet (B : Row) (T : ℕ) : Prop :=
  ∀ (p q r s : Row) (a b c d : ℕ), Col p q r s → a*b*c*d=(72*T^2)^2 →
   atom B p a + atom B q b + atom B r c = atom B s d →
   Rel p q r s (wt p a) (wt q b) (wt r c) (wt s d)

end Heronian
end

/-! ## A clean extension creates exactly one more solution. -/

section
namespace Heronian

def forms (a b : ℕ) : Row := (a,b,a+6*b,a-6*b)
def increment (a b T : ℕ) : Tri :=
  (2*T*(6*b)^4,T*(a+6*b)*(a-6*b)^3,T*(a+6*b)^3*(a-6*b))

def scale (P : ℕ) (t : Tri) : Tri := (t.1*P,t.2.1*P,t.2.2*P)

lemma scale_inj {P : ℕ} (hp : 0 < P) : Function.Injective (scale P) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp only [scale,Prod.mk.injEq] at h
  exact Prod.ext (Nat.mul_right_cancel hp h.1)
    (Prod.ext (Nat.mul_right_cancel hp h.2.1) (Nat.mul_right_cancel hp h.2.2))

lemma scale_sol {P A : ℕ} (hp : 0 < P) (t : Tri) :
    scale P t ∈ sol (A*P^2) ↔ t ∈ sol A := by
  rcases t with ⟨x,y,z⟩
  simp only [sol,scale,Set.mem_ofPred_eq]
  have e1 : x*P*(y*P)*(z*P)*(x*P+y*P+z*P)=x*y*z*(x+y+z)*P^4 := by ring
  have e2 : (A*P^2)^2=A^2*P^4 := by ring
  rw [e1,e2,mul_left_inj' (pow_ne_zero 4 hp.ne'),mul_le_mul_iff_left₀ hp,
    mul_le_mul_iff_left₀ hp,mul_pos_iff_of_pos_right hp]

lemma inc_sum {a b T : ℕ} (hab : 18*b < a) :
    2*T*(6*b)^4 + T*(a+6*b)*(a-6*b)^3 + T*(a+6*b)^3*(a-6*b) = 2*T*a^4 := by
  zify [show 6*b ≤ a by omega]
  ring

lemma increment_sol {a b T : ℕ} (ht : 0 < T) (hb : 0 < b) (hab : 18*b < a) :
    increment a b T ∈ sol (72*T^2*prod4 (forms a b)^2) := by
  simp only [sol,increment,Set.mem_ofPred_eq]
  have hd : 12*b ≤ a-6*b := by omega
  have hc : a-6*b ≤ a+6*b := by omega
  refine ⟨by positivity,?_,?_,?_⟩
  · calc
      2*T*(6*b)^4 ≤ T*(12*b)*(12*b)^3 := by
        ring_nf
        gcongr; norm_num
      _ ≤ T*(a+6*b)*(a-6*b)^3 := by gcongr; omega
  · calc
      T*(a+6*b)*(a-6*b)^3 = T*(a+6*b)*(a-6*b)^2*(a-6*b) := by ring
      _ ≤ T*(a+6*b)*(a+6*b)^2*(a-6*b) := by gcongr
      _ = _ := by ring
  · rw [inc_sum hab]
    dsimp [forms,prod4]
    ring

lemma new_not_old {a b T : ℕ} (hab : 18*b < a) (hba : ¬b ∣ 2*T*a^4) :
    increment a b T ∉ scale (prod4 (forms a b)) '' (sol (72*T^2)) := by
  rintro ⟨⟨x,y,z⟩,_,h⟩
  simp only [increment,scale,Prod.mk.injEq] at h
  apply hba
  rw [← inc_sum hab,← h.1,← h.2.1,← h.2.2]
  refine dvd_trans (show b ∣ prod4 (forms a b) from ?_) ?_
  · exact ⟨a*(a+6*b)*(a-6*b),by dsimp [prod4,forms];ring⟩
  · exact dvd_add (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)

lemma prod_pos {a b : ℕ} (hb : 0 < b) (hab : 18*b < a) : 0 < prod4 (forms a b) := by
  dsimp [prod4,forms]
  have hd : 0 < a-6*b := by omega
  have ha : 0 < a := by omega
  positivity

lemma shape_mem {a b T x y z : ℕ} (ht : 0 < T) (hb : 0 < b) (hab : 18*b < a)
    (he : (x,y,z) ∈ sol (72*T^2*prod4 (forms a b)^2)) (hs : Shape (forms a b) T x y z) :
    (x,y,z) ∈ insert (increment a b T) (scale (prod4 (forms a b)) '' sol (72*T^2)) := by
  rcases hs with ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩|hs
  · have hp : 0 < prod4 (forms a b) := prod_pos hb hab
    right
    refine ⟨(u,v,w),(scale_sol hp _).mp ?_,?_⟩
    · simpa only [scale,mul_comm u,mul_comm v,mul_comm w] using he
    · simp [scale,mul_comm u,mul_comm v,mul_comm w]
  · left
    rcases he with ⟨_,hx,hy,_⟩
    rcases increment_sol ht hb hab with ⟨_,hu,hv,_⟩
    dsimp [increment] at hx hy hu hv
    dsimp [forms] at hs
    have hs' : [x,y,z].Perm [2*T*(6*b)^4,T*(a+6*b)*(a-6*b)^3,T*(a+6*b)^3*(a-6*b)] :=
      hs.trans (((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
    have e := List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (by simp [List.pairwise_cons,hx,hy,hx.trans hy])
      (by simp [List.pairwise_cons,hu,hv,hu.trans hv]) hs'
    simpa [increment] using e

lemma increment_count {a b T : ℕ} (ht : 0 < T) (hb : 0 < b) (hab : 18*b < a)
    (hba : ¬b ∣ 2*T*a^4)
    (goodshape : ∀ x y z, x*y*z*(x+y+z)=(72*T^2*prod4 (forms a b)^2)^2 →
      Shape (forms a b) T x y z) :
    (sol (72*(T*prod4 (forms a b))^2)).ncard=(sol (72*T^2)).ncard + 1 := by
  have hp : 0 < prod4 (forms a b) := prod_pos hb hab
  have h : sol (72*T^2*prod4 (forms a b)^2) =
      insert (increment a b T) (scale (prod4 (forms a b)) '' sol (72*T^2)) := by
    ext ⟨x,y,z⟩
    constructor
    · intro h
      exact shape_mem ht hb hab h (goodshape x y z h.2.2.2)
    · rintro (e|⟨t,hm,e⟩)
      · rw [e]
        exact increment_sol ht hb hab
      · rw [← e]
        exact (scale_sol hp t).mpr hm
  rw [mul_pow,← mul_assoc,h,Set.ncard_insert_of_notMem (new_not_old hab hba)
    ((finite_sol _).image _), Set.ncard_image_of_injective _ (scale_inj hp)]

end Heronian
end

/-! ## The induction step reduces the theorem to constructing clean extensions. -/

section
namespace Heronian

def Family : Prop :=
  ∀ T : ℕ, Odd T → ∃ a b : ℕ,
    0 < b ∧ 18*b < a ∧ Odd (prod4 (forms a b)) ∧ ¬b ∣ 2*T*a^4 ∧
      ∀ x y z, x*y*z*(x+y+z)=(72*T^2*prod4 (forms a b)^2)^2 →
        Shape (forms a b) T x y z

lemma all_counts (family : Family) (n : ℕ) :
    ∃ T : ℕ, Odd T ∧ (sol (72*T^2)).ncard = n+1 := by
  induction n with
  | zero => exact ⟨1,odd_one,by simpa using count_72⟩
  | succ n ih =>
    obtain ⟨T,ht,hcount⟩ := ih
    obtain ⟨a,b,hb,hab,ho,hba,hsh⟩ := family T ht
    have h0 : 0 < T := by obtain ⟨k,hk⟩ := ht; omega
    exact ⟨T*prod4 (forms a b),ht.mul ho,by rw [increment_count h0 hb hab hba hsh,hcount]⟩

theorem from_family (family : Family) : type_of% @OMA.S_oeis_a228858.main := by
  intro n hn
  obtain ⟨T,ht,hcount⟩ := all_counts family (n-1)
  have h0 : 0 < T := by obtain ⟨k,hk⟩ := ht; omega
  have ha : 0 < 72*T^2 := by positivity
  exact ⟨72*T^2,ha,by rw [count_sol ha,hcount];omega⟩

end Heronian
end

/-! ## Clear the four cofactor denominators by scaling every coordinate by D^4. -/

section
namespace Heronian

def times (C B : Row) : Row :=
  (C.1*B.1,C.2.1*B.2.1,C.2.2.1*B.2.2.1,C.2.2.2*B.2.2.2)

lemma prod_times (C B : Row) : prod4 (times C B)=prod4 C*prod4 B := by
  dsimp [prod4,times];ring

def short (p : Row) : Prop := p.1 ≤ 4 ∧ p.2.1 ≤ 4 ∧ p.2.2.1 ≤ 4 ∧ p.2.2.2 ≤ 4
def pad (C p : Row) (a : ℕ) : ℕ :=
  a*C.1^(4-p.1)*C.2.1^(4-p.2.1)*C.2.2.1^(4-p.2.2.1)*C.2.2.2^(4-p.2.2.2)

lemma padded (C B p : Row) (a : ℕ) (h : short p) :
    atom (times C B) p (pad C p a)=(prod4 C)^4 * atom B p a := by
  have e (x m : ℕ) (h : m ≤ 4) : x^(4-m)*x^m=x^4 := by rw [← pow_add, Nat.sub_add_cancel h]
  dsimp [pad,atom,times,prod4]
  simp only [mul_pow]
  rw [← e _ _ h.1, ← e C.2.1 _ h.2.1, ← e C.2.2.1 _ h.2.2.1, ← e C.2.2.2 _ h.2.2.2]
  ring

lemma pad_product {C p q r s : Row} {a b c d T : ℕ} (hc : Col p q r s)
    (he : a*b*c*d = (72*T^2*prod4 C^2)^2) :
    pad C p a * pad C q b * pad C r c * pad C s d=(72*(T*prod4 C^4)^2)^2 := by
  have h1 : (4-p.1)+(4-q.1)+(4-r.1)+(4-s.1)=12 := by unfold Col at hc;omega
  have h2 : (4-p.2.1)+(4-q.2.1)+(4-r.2.1)+(4-s.2.1)=12 := by unfold Col at hc;omega
  have h3 : (4-p.2.2.1)+(4-q.2.2.1)+(4-r.2.2.1)+(4-s.2.2.1)=12 := by unfold Col at hc;omega
  have h4 : (4-p.2.2.2)+(4-q.2.2.2)+(4-r.2.2.2)+(4-s.2.2.2)=12 := by unfold Col at hc;omega
  calc
    _ = a*b*c*d * C.1^((4-p.1)+(4-q.1)+(4-r.1)+(4-s.1)) *
        C.2.1^((4-p.2.1)+(4-q.2.1)+(4-r.2.1)+(4-s.2.1)) *
        C.2.2.1^((4-p.2.2.1)+(4-q.2.2.1)+(4-r.2.2.1)+(4-s.2.2.1)) *
        C.2.2.2^((4-p.2.2.2)+(4-q.2.2.2)+(4-r.2.2.2)+(4-s.2.2.2)) := by
          simp only [pad,pow_add]
          ac_rfl
    _ = _ := by rw [he,h1,h2,h3,h4];dsimp [prod4];ring

lemma lifted_shape {C B L : Row} {T x y z : ℕ} (ht : Odd T) (ho : Odd (prod4 C))
    (hp : Primes B) (heq : L = times C B) (hq : Quiet L (T*prod4 C^4))
    (he : x*y*z*(x+y+z)=(72*T^2*prod4 L^2)^2) :
    Shape L (T*prod4 C^4) (prod4 C^4*x) (prod4 C^4*y) (prod4 C^4*z) := by
  rw [heq,prod_times,mul_pow (prod4 C) (prod4 B),← mul_assoc] at he
  obtain ⟨p,q,r,s,a,b,c,d,hcol,hprod,ex,ey,ez,es⟩ := factor hp he
  have ea := padded C B p a (by unfold short;unfold Col at hcol;omega)
  have eb := padded C B q b (by unfold short;unfold Col at hcol;omega)
  have ec := padded C B r c (by unfold short;unfold Col at hcol;omega)
  have ed := padded C B s d (by unfold short;unfold Col at hcol;omega)
  rw [← heq,← ex] at ea
  rw [← heq,← ey] at eb
  rw [← heq,← ez] at ec
  rw [← heq,← es] at ed
  have h' := pad_product hcol hprod
  have eq : atom L p (pad C p a) + atom L q (pad C q b) + atom L r (pad C r c) =
      atom L s (pad C s d) := by rw [ea,eb,ec,ed,mul_add,mul_add]
  rw [← ea,← eb,← ec]
  exact any_rule (ht.mul ho.pow) _ _ _ _ _ _ _ _ hcol h' (hq _ _ _ _ _ _ _ _ hcol h' eq)

end Heronian
end

/-! ## Strip the common factors and reduce all old solutions to the original area. -/

section
namespace Heronian

def Stable (T D : ℕ) : Prop :=
  ∀ x y z : ℕ, x*y*z*(x+y+z)=(72*T^2*D^2)^2 → D ∣ x ∧ D ∣ y ∧ D ∣ z

def Bad (T E : ℕ) : Prop :=
  1 < E ∧ ∃ x y z : ℕ, x*y*z*(x+y+z)=(72*T^2*E^2)^2 ∧
    Nat.Coprime E (Nat.gcd x (Nat.gcd y z))

lemma unscale {A D p x y z : ℕ} (hp : 0 < p)
    (he : (p*x)*(p*y)*(p*z)*(p*x+p*y+p*z)=(A*(p*D)^2)^2) :
    x*y*z*(x+y+z)=(A*D^2)^2 := by
  apply Nat.mul_left_cancel (pow_pos hp 4)
  rw [show p^4*(x*y*z*(x+y+z))=(p*x)*(p*y)*(p*z)*(p*x+p*y+p*z) by ring,he]
  ring

lemma stable_of_nobad {T D : ℕ} (hd : 0 < D) (hn : ∀ E, E ∣ D → ¬ Bad T E) : Stable T D := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro x y z he
    by_cases ho : D = 1
    · simp [ho]
    let g := Nat.gcd D (Nat.gcd x (Nat.gcd y z))
    have hg : g ≠ 1 := by
      intro h
      exact hn D (dvd_refl D) ⟨by omega,x,y,z,he,h⟩
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hd
    have hD : g ∣ D := Nat.gcd_dvd_left _ _
    have hx : g ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h' : g ∣ Nat.gcd y z := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    obtain ⟨d,ed⟩ := hD
    obtain ⟨u,eu⟩ := hx
    obtain ⟨v,ev⟩ := dvd_trans h' (Nat.gcd_dvd_left _ _)
    obtain ⟨w,ew⟩ := dvd_trans h' (Nat.gcd_dvd_right _ _)
    have hd' : 0 < d := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ed;omega)
    have hlt : d < D := by
      rw [ed]
      exact lt_mul_of_one_lt_left hd' (by omega)
    rw [eu,ev,ew,ed] at he ⊢
    obtain ⟨hu,hv,hw⟩ := ih d hlt hd'
      (fun E hE => hn E (dvd_trans hE (show d ∣ D by rw [ed]; exact dvd_mul_left d g)))
      u v w (unscale hg0 he)
    exact ⟨mul_dvd_mul_left g hu,mul_dvd_mul_left g hv,mul_dvd_mul_left g hw⟩

lemma descend_old {T D P x y z : ℕ} (hD : Stable T D) (hP : 0 < P)
    (hcop : Nat.Coprime P D) (he : x*y*z*(x+y+z)=(72*T^2*(D*P)^2)^2)
    (h : D*P ∣ D^4*x ∧ D*P ∣ D^4*y ∧ D*P ∣ D^4*z) :
    D*P ∣ x ∧ D*P ∣ y ∧ D*P ∣ z := by
  have take (w : ℕ) (hh : D*P ∣ D^4*w) : P ∣ w :=
    (hcop.pow_right 4).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left P D) hh)
  obtain ⟨u,rfl⟩ := take _ h.1
  obtain ⟨v,rfl⟩ := take _ h.2.1
  obtain ⟨w,rfl⟩ := take _ h.2.2
  rw [mul_comm D P] at he ⊢
  obtain ⟨hu,hv,hw⟩ := hD _ _ _ (unscale hP he)
  exact ⟨mul_dvd_mul_left P hu,mul_dvd_mul_left P hv,mul_dvd_mul_left P hw⟩

lemma descend_shape {T D x y z : ℕ} {B : Row} (hd : 0 < D)
    (h : [D^4*x,D^4*y,D^4*z].Perm [T*D^4*B.2.2.1*B.2.2.2^3,
      T*D^4*B.2.2.1^3*B.2.2.2,2*(T*D^4)*(6*B.2.1)^4]) : Shape B T x y z := by
  right
  have h' := h.map (fun n : ℕ => n/D^4)
  have e (a : ℕ) : D^4*a/D^4=a := Nat.mul_div_cancel_left _ (by positivity)
  simp only [List.map_cons,List.map_nil,e] at h'
  rw [show T*D^4*B.2.2.1*B.2.2.2^3=D^4*(T*B.2.2.1*B.2.2.2^3) by ring,
    show T*D^4*B.2.2.1^3*B.2.2.2=D^4*(T*B.2.2.1^3*B.2.2.2) by ring,
    show 2*(T*D^4)*(6*B.2.1)^4=D^4*(2*T*(6*B.2.1)^4) by ring,
    e,e,e] at h'
  exact h'

lemma composite_shape {C B L : Row} {T x y z : ℕ} (ht : Odd T) (ho : Odd (prod4 C))
    (hp : Primes B) (heq : L = times C B) (hq : Quiet L (T*prod4 C^4))
    (hcop : Nat.Coprime (prod4 B) (prod4 C)) (hst : Stable T (prod4 C))
    (he : x*y*z*(x+y+z)=(72*T^2*prod4 L^2)^2) : Shape L T x y z := by
  have hd : 0 < prod4 C := by obtain ⟨k,hk⟩ := ho;omega
  rcases lifted_shape ht ho hp heq hq he with h|h
  · left
    rw [heq,prod_times] at he h ⊢
    have hp0 : 0 < prod4 B := by
      obtain ⟨ha,hb,hc,hd'⟩ := hp
      exact mul_pos (mul_pos (mul_pos ha.pos hb.pos) hc.pos) hd'.pos
    exact descend_old hst hp0 hcop he h
  · exact descend_shape hd h

end Heronian
end

/-! ## An upper bound on the expected log mass of small prime factors. -/

section
open Finset Real
namespace Heronian

lemma fact_primes (n : ℕ) : n.factorial.primeFactors=n.primesLE := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  constructor
  · exact fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩
  · exact fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos n).ne'⟩

lemma floor_vp (n p : ℕ) (hp : p.Prime) : n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
  simpa using single_le_sum (s := Ico 1 (Nat.log p n + 2)) (f := fun i => n/p^i)
     (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)

lemma log_factorial_primes (n : ℕ) (_hn : 0 < n) :
    (∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p) ≤ n * log n := by
  have hprod : (∏ p ∈ n.primesLE, (p:ℝ) ^ n.factorial.factorization p) = n.factorial := by
    rw [← fact_primes]
    exact_mod_cast Nat.prod_factorization_pow_eq_self (Nat.factorial_pos n).ne'
  have hm := log_le_log (show 0 < (n.factorial:ℝ) by exact_mod_cast Nat.factorial_pos n)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [← hprod,log_prod,log_pow] at hm
  · simpa only [log_pow] using hm
  · intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2.pos
    positivity

lemma theta_le (n : ℕ) : (∑ p ∈ n.primesLE, log (p:ℝ)) ≤ log 4 * n := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

lemma prime_log_nn {p n : ℕ} (hp : p ∈ n.primesLE) : 0 ≤ log (p:ℝ) :=
  log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)

lemma log_sum_upper (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primesLE, log (p:ℝ) / p) ≤ log n + log 4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [mul_sum,mul_add]
  calc
    _ ≤ ∑ p ∈ n.primesLE, ((n.factorial.factorization p:ℝ)*log p + log p) := by
      apply sum_le_sum
      intro p hp
      have hpp := (Nat.mem_primesLE.mp hp).2
      have hlt := Nat.lt_mul_div_succ n hpp.pos
      have hdiv := floor_vp n p hpp
      have hle : n ≤ p*(n.factorial.factorization p+1) :=
        le_trans hlt.le (Nat.mul_le_mul_left _ (by omega))
      have hle' : (n:ℝ) ≤ p*((n.factorial.factorization p:ℝ)+1) := by exact_mod_cast hle
      have hpp' : (0:ℝ) < p := by exact_mod_cast hpp.pos
      calc
        _ ≤ ((p:ℝ)*((n.factorial.factorization p:ℝ)+1))*(log p/p) :=
          mul_le_mul_of_nonneg_right hle' (div_nonneg (prime_log_nn hp) hpp'.le)
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [sum_add_distrib,mul_comm (n:ℝ) (log 4)]
      exact add_le_add (log_factorial_primes _ hn) (theta_le _)

noncomputable def weight (n k : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, if p ∣ k then log p else 0

lemma weight_nn (n k : ℕ) : 0 ≤ weight n k := by
  refine sum_nonneg fun p hp => ?_
  split_ifs
  · exact prime_log_nn hp
  · exact le_rfl

lemma total_weight {α : Type} (S : Finset α) (f : α → ℕ) {n Z R : ℕ} (hn : 0 < n)
    (hz : n ≤ Z) (hR : 4 ≤ R)
    (hc : ∀ p : ℕ, p.Prime → ((S.filter fun z => p ∣ f z).card : ℝ) ≤ (Z:ℝ)^2/p+Z) :
    ∑ z ∈ S, weight n (f z) ≤ (Z:ℝ)^2*(log n+2*log R) := by
  unfold weight
  rw [sum_comm]
  have lr := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ) ≤ R by exact_mod_cast hR)
  have hl : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  have hz' : (n:ℝ) ≤ Z := by exact_mod_cast hz
  calc
    _ ≤ ∑ p ∈ n.primesLE, ((Z:ℝ)^2*(log p/p)+Z*log p) := by
      apply sum_le_sum
      intro p hp
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      calc
        _ ≤ ((Z:ℝ)^2/p+Z)*log p :=
          mul_le_mul_of_nonneg_right (hc _ (Nat.mem_primesLE.mp hp).2) (prime_log_nn hp)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have h₁ := mul_le_mul_of_nonneg_left (log_sum_upper n hn) (show (0:ℝ) ≤ Z^2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_left ((theta_le n).trans
        (mul_le_mul_of_nonneg_left hz' hl)) (show (0:ℝ) ≤ Z by positivity)
      have h₃ := mul_le_mul_of_nonneg_left lr (show (0:ℝ) ≤ Z^2 by positivity)
      linarith

end Heronian
end

/-! ## A pointwise estimate for the cofactor left after removing a largest prime. -/

section
open Finset Real
namespace Heronian

lemma weight_full {n k : ℕ} (hk : Squarefree k)
    (h : ∀ p ∈ k.primeFactors, p ≤ n) : weight n k = log k := by
  have E : (n.primesLE.filter fun p => p ∣ k) = k.primeFactors := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · exact fun hp => Nat.mem_primeFactors.mpr ⟨hp.1.2,hp.2,hk.ne_zero⟩
    · exact fun hp => ⟨⟨h _ hp,Nat.prime_of_mem_primeFactors hp⟩,Nat.dvd_of_mem_primeFactors hp⟩
  have hp : (∏ p ∈ k.primeFactors, (p:ℝ)) = k := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk]
  unfold weight
  rw [← sum_filter,E,← log_prod,hp]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma weight_mono {n i j : ℕ} (hij : i ∣ j) : weight n i ≤ weight n j := by
  refine sum_le_sum fun p hp => ?_
  by_cases h : p ∣ i
  · rw [if_pos h,if_pos (dvd_trans h hij)]
  · rw [if_neg h]
    split_ifs
    · exact prime_log_nn hp
    · exact le_rfl

lemma log_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : log a ≤ log b :=
  log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

lemma log_nat_pow (r k : ℕ) : log ((r^k : ℕ):ℝ) = k * log r := by rw [Nat.cast_pow,log_pow]

noncomputable def penalty (R n : ℕ) : ℝ :=
  36*weight (R^50000) n + 4*weight (R^75000) n + 200000*log R +
    6*weight (R^12500) n + 100*weight (R^50) n

lemma penalty_nn {R : ℕ} (hr : 1 ≤ R) (n : ℕ) : 0 ≤ penalty R n := by
  unfold penalty
  have h0 : 0 ≤ log R := log_nonneg (by exact_mod_cast hr)
  linarith [weight_nn (R^50000) n,weight_nn (R^75000) n,weight_nn (R^12500) n,weight_nn (R^50) n]

lemma log_bounded {R n k : ℕ} (hn : 0 < n) (h : n ≤ R^k) :
    log n ≤ k * log R := by simpa only [log_nat_pow] using log_nat_le hn h

set_option maxHeartbeats 800000 in
lemma leave_one {R n : ℕ} (hr : 4 ≤ R) (hs : Squarefree n) (hn : R^99999 ≤ n)
    (hm : n ≤ R^100000) (hc : penalty R n < 9597600*log R) :
    ∃ p d : ℕ, Nat.Prime p ∧ n = d*p ∧ d ≤ R^99950 ∧ 48*log d ≤ penalty R n := by
  have hr0 : 0 < R := by omega
  have lr : 0 < log R := log_pos (by exact_mod_cast (show 1<R by omega))
  have hn1 : 1<n := lt_of_lt_of_le (one_lt_pow₀ (show 1<R by omega) (by decide)) hn
  have hn0 : 0 < n := by omega
  have l₀ : 99999*log R ≤ log n := by
    have t := log_nat_le (pow_pos hr0 _) hn
    rw [log_nat_pow] at t
    norm_num at t; exact t
  have l₁ : log n ≤ 100000*log R := by
    have t := log_bounded hn0 hm
    norm_num at t; exact t
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn1.ne'
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0.ne'⟩⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image n.primeFactors id hne
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp0 := hp'.pos
  have hmax' : ∀ q, q ∈ n.primeFactors → q ≤ p := hmax
  have wt (k : ℕ) (h : p ≤ R^k) : weight (R^k) n = log n :=
    weight_full hs (fun q hq => (hmax' q hq).trans h)
  have w50 := weight_nn (R^50) n
  have w1 := weight_nn (R^12500) n
  have w2 := weight_nn (R^50000) n
  have w3 := weight_nn (R^75000) n
  unfold penalty at hc
  have hp50 : R^50 < p := by
    by_contra! h
    linarith [wt 50 h]
  obtain ⟨d,hd⟩ := Nat.dvd_of_mem_primeFactors hp
  rw [mul_comm] at hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hd;omega)
  have hdvd : d ∣ n := ⟨p,hd⟩
  have db (k l : ℕ) (e : l+k=100000) (h : R^k ≤ p) : d ≤ R^l := by
    apply (mul_le_mul_iff_left₀ (pow_pos hr0 k)).mp
    rw [← pow_add,e]
    exact (Nat.mul_le_mul_left d h).trans (hd ▸ hm)
  refine ⟨p,d,hp',hd,db 50 99950 rfl hp50.le,?_⟩
  have ls : log n = log d + log p := by
    rw [hd,Nat.cast_mul,log_mul] <;> positivity
  have lp : 0 ≤ log p := log_nonneg (by exact_mod_cast hp0)
  unfold penalty
  by_cases hsml : p ≤ R^50000
  · have we := wt 50000 hsml
    have wf := wt 75000 (hsml.trans (Nat.pow_le_pow_right hr0 (show 50000 ≤ 75000 by decide)))
    by_cases htiny : p ≤ R^12500
    · linarith [wt 12500 htiny]
    · have h' := log_nat_le (pow_pos hr0 _) (le_of_not_ge htiny)
      rw [log_nat_pow] at h'
      norm_num at h'
      linarith
  · have dmid := db 50000 50000 rfl (le_of_not_ge hsml)
    have wh : log d ≤ weight (R^50000) n := by
      have hw := weight_full (hs.squarefree_of_dvd hdvd)
        (fun q hq => (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hq)).trans dmid)
      rw [← hw];exact weight_mono hdvd
    by_cases hmid : p ≤ R^75000
    · have l := log_bounded hd0 dmid
      norm_num at l
      have hdn : 2*log d ≤ log n := by linarith [log_nat_le hd0 (dmid.trans (le_of_not_ge hsml))]
      linarith [wt 75000 hmid]
    · have l := log_bounded hd0 (db 75000 25000 rfl (le_of_not_ge hmid))
      norm_num at l
      have hdh : log d ≤ weight (R^75000) n := by
        have hw := weight_full (hs.squarefree_of_dvd hdvd)
          (fun q hq => (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hq)).trans
            (dmid.trans (Nat.pow_le_pow_right hr0 (show 50000 ≤ 75000 by decide))))
        rw [← hw]; exact weight_mono hdvd
      linarith

end Heronian
end

/-! ## An elementary progression count in a square of residue-class indices. -/

section
open Finset Real
namespace Heronian

abbrev Pt := ℕ × ℕ

def box (Z : ℕ) := range Z ×ˢ range Z
def fstVal (M r Z : ℕ) (z : Pt) := 40*M*Z+r+M*z.1
def sndVal (M s Z : ℕ) (z : Pt) := M*Z+s+M*z.2
def sample (M r s Z : ℕ) (z : Pt) := (fstVal M r Z z,sndVal M s Z z)

lemma box_iff {z : Pt} {Z : ℕ} : z ∈ box Z ↔ z.1 < Z ∧ z.2 < Z := by simp [box]

lemma sample_inj {M r s Z : ℕ} (hm : 0 < M) : Function.Injective (sample M r s Z) := by
  intro z w h
  simp only [sample,fstVal,sndVal,Prod.mk.injEq,add_right_inj] at h
  exact Prod.ext (Nat.mul_left_cancel hm h.1) (Nat.mul_left_cancel hm h.2)

lemma sample_bounds {M r s Z : ℕ} (hm : 0 < M) (hr : r < M) (hs : s < M) (_hz : 0 < Z)
    {z : Pt} (h : z ∈ box Z) :
    let a := fstVal M r Z z
    let b := sndVal M s Z z
    Z ≤ b ∧ 18*b < a ∧ a+6*b ≤ 54*M*Z := by
  obtain ⟨h1,h2⟩ := box_iff.mp h
  have h1' := Nat.mul_le_mul_left M (show z.1+1 ≤ Z by omega)
  have h2' := Nat.mul_le_mul_left M (show z.2+1 ≤ Z by omega)
  have h3 : Z ≤ M*Z := Nat.le_mul_of_pos_left _ hm
  dsimp [fstVal,sndVal]
  rw [Nat.mul_add,mul_one] at h1' h2'
  rw [mul_assoc 40,mul_assoc 54]
  omega

lemma block_inj {p u v : ℕ} (hp : 0 < p)
    (h : Nat.ModEq p u v) (he : u/p = v/p) : u=v := by
  have hu := Nat.lt_mul_div_succ u hp
  have hv := Nat.lt_mul_div_succ v hp
  rw [Nat.mul_add,mul_one,he] at hu
  rw [Nat.mul_add,mul_one,← he] at hv
  have m := Nat.mul_div_le u p
  have n := Nat.mul_div_le v p
  exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

lemma axis_count {Z M : ℕ} {S : Finset Pt} (f : Pt → ℕ) (g : Pt → Pt)
    (ig : Function.Injective g) (hg : ∀ z ∈ S, g z ∈ box Z)
    (hcop : ∀ z ∈ S, Nat.Coprime (f z) M)
    (hf : ∀ z ∈ S, ∀ w ∈ S, (g z).2 = (g w).2 →
      f z + M*(g w).1 = f w + M*(g z).1)
    (p : ℕ) (hp : p.Prime) :
    ((S.filter fun z => p ∣ f z).card : ℝ) ≤ (Z:ℝ)^2/p+Z := by
  have hB : (S.filter fun z => p ∣ f z).card ≤
      ((range (Z/p+1)) ×ˢ (range Z)).card := by
    apply card_le_card_of_injOn (fun z => ((g z).1/p,(g z).2))
    · intro z hz
      obtain ⟨hz1,hz2⟩ := box_iff.mp (hg z (mem_filter.mp hz).1)
      simp only [mem_coe,mem_product,mem_range,Nat.lt_succ_iff]
      exact ⟨Nat.div_le_div_right hz1.le,hz2⟩
    intro z hz w hw he
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    simp only [Prod.mk.injEq] at he
    have cp : Nat.Coprime p M := (hcop z hz).of_dvd_left hz'
    have mm : Nat.ModEq p (f z) (f w) :=
      (Nat.modEq_zero_iff_dvd.mpr hz').trans (Nat.modEq_zero_iff_dvd.mpr hw').symm
    have eq := hf z hz w hw he.2
    have hr : Nat.ModEq p (M*(g w).1) (M*(g z).1) :=
      mm.add_left_cancel (by rw [eq])
    exact ig (Prod.ext (block_inj hp.pos (hr.cancel_left_of_coprime cp).symm he.1) he.2)
  rw [card_product,card_range,card_range] at hB
  calc
    _ ≤ (((Z/p:ℕ):ℝ)+1)*Z := by exact_mod_cast hB
    _ ≤ ((Z:ℝ)/p+1)*Z := by gcongr;exact Nat.cast_div_le
    _ = _ := by ring

def AxisGood (Z : ℕ) (S : Finset Pt) (f : Pt → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ((S.filter fun z => p ∣ f z).card : ℝ) ≤ (Z:ℝ)^2/p+Z

lemma penalty_total {Z R : ℕ} (hr : 4 ≤ R) (he : Z=R^99999)
    {S : Finset Pt} (hs : S ⊆ box Z) {f : Pt → ℕ} (ha : AxisGood Z S f) :
    (∑ z ∈ S, penalty R (f z)) ≤ 2380292*(Z:ℝ)^2*log R := by
  have hr0 : 0 < R := by omega
  have h (k : ℕ) (hk : k ≤ 99999) :
      (∑ z ∈ S, weight (R^k) (f z)) ≤ (Z:ℝ)^2*(((k:ℝ)+2)*log R) := by
    have ht := total_weight S f (pow_pos hr0 k) (show R^k ≤ Z from he ▸ Nat.pow_le_pow_right hr0 hk) hr ha
    rwa [log_nat_pow,← add_mul] at ht
  have hs' : (S.card : ℝ) ≤ (Z:ℝ)^2 := by
    have hc := card_le_card hs
    rw [box,card_product,card_range,← pow_two] at hc
    exact_mod_cast hc
  have lr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1≤R by omega))
  have hh := mul_le_mul_of_nonneg_right hs' lr
  have t1 := h 50000 (by decide)
  have t2 := h 75000 (by decide)
  have t3 := h 12500 (by decide)
  have t4 := h 50 (by decide)
  unfold penalty
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  norm_num at t1 t2 t3 t4
  linarith

end Heronian
end

/-! ## Find a point with four large primes and a small product of cofactors. -/

section
open Finset Real
namespace Heronian

def obs (M r s Z : ℕ) (z : Pt) := forms (fstVal M r Z z) (sndVal M s Z z)

noncomputable def charge (R : ℕ) (L : Row) : ℝ :=
  penalty R L.1 + penalty R L.2.1 + penalty R L.2.2.1 + penalty R L.2.2.2

lemma div_parts (L : Row) :
    L.1 ∣ prod4 L ∧ L.2.1 ∣ prod4 L ∧ L.2.2.1 ∣ prod4 L ∧ L.2.2.2 ∣ prod4 L := by
  dsimp [prod4]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _⟩

lemma obs_axes {M r s Z : ℕ} {S : Finset Pt} (hm : 0 < M) (hr : r < M) (hs : s < M)
    (hz : 0 < Z) (sub : S ⊆ box Z)
    (hcop : ∀ z ∈ S, Nat.Coprime (prod4 (obs M r s Z z)) M) :
    AxisGood Z S (fun z => (obs M r s Z z).1) ∧
    AxisGood Z S (fun z => (obs M r s Z z).2.1) ∧
    AxisGood Z S (fun z => (obs M r s Z z).2.2.1) ∧
    AxisGood Z S (fun z => (obs M r s Z z).2.2.2) := by
  have inh : ∀ z ∈ S, id z ∈ box Z := fun _ h => sub h
  refine ⟨axis_count _ id Function.injective_id inh (fun z h => (hcop z h).of_dvd_left (div_parts _).1) ?_,
    axis_count _ Prod.swap (fun _ _ eq => congrArg Prod.swap eq)
      (fun z h => box_iff.mpr (And.symm (box_iff.mp (sub h)))) (fun z h =>
        (hcop z h).of_dvd_left (div_parts _).2.1) ?_,
    axis_count _ id Function.injective_id inh (fun z h => (hcop z h).of_dvd_left (div_parts _).2.2.1) ?_,
    axis_count _ id Function.injective_id inh (fun z h => (hcop z h).of_dvd_left (div_parts _).2.2.2) ?_⟩
  · intro z hz w hw he
    dsimp [obs,forms,fstVal]
    omega
  · intro z hz w hw he
    dsimp [obs,forms,sndVal]
    omega
  · intro z hz w hw he
    change z.2=w.2 at he
    dsimp [obs,forms,fstVal,sndVal]
    rw [he];omega
  · intro z hz' w hw he
    have h1 := (sample_bounds hm hr hs hz (sub hz')).2.1
    have h2 := (sample_bounds hm hr hs hz (sub hw)).2.1
    change z.2=w.2 at he
    dsimp [obs,forms,fstVal,sndVal] at h1 h2 ⊢
    rw [he] at h1 ⊢
    omega

lemma cheap_point {M r s Z R : ℕ} {S : Finset Pt} (hm : 0 < M) (hr : r < M) (hs : s < M)
    (hR : 4 ≤ R) (he : Z=R^99999) (sub : S ⊆ box Z)
    (hcard : 995*Z^2 ≤ 1000*S.card)
    (hcop : ∀ z ∈ S, Nat.Coprime (prod4 (obs M r s Z z)) M) :
    ∃ z ∈ S, charge R (obs M r s Z z) < 9597600*log R := by
  have hr0 : 0 < R := by omega
  have hz : 0 < Z := he.symm ▸ pow_pos hr0 99999
  obtain ⟨a,b,c,d⟩ := obs_axes hm hr hs hz sub hcop
  have h : ∑ z ∈ S, charge R (obs M r s Z z) ≤ 9521168*(Z:ℝ)^2*log R := by
    unfold charge
    simp only [sum_add_distrib]
    linarith only [penalty_total hR he sub a,penalty_total hR he sub b,
      penalty_total hR he sub c,penalty_total hR he sub d]
  by_contra! hc
  have hl : 0 < log R := log_pos (by exact_mod_cast (show 1<R by omega))
  have h1 := (sum_le_sum hc).trans h
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 : 995*(Z:ℝ)^2 ≤ 1000*S.card := by exact_mod_cast hcard
  have h3 := mul_le_mul_of_nonneg_right h2 hl.le
  have hz' : 0 < (Z:ℝ)^2*log R := by positivity
  linarith only [h1,h3,hz']

def SmallParts (R : ℕ) (C : Row) : Prop :=
  C.1 ≤ R^99950 ∧ C.2.1 ≤ R^99950 ∧ C.2.2.1 ≤ R^99950 ∧ C.2.2.2 ≤ R^99950

lemma log_mult4 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    log ((a*b*c*d:ℕ):ℝ) = log a + log b + log c + log d := by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,log_mul,log_mul,log_mul] <;> positivity

lemma extract {R : ℕ} (hr : 4 ≤ R) (L : Row) (hsub : R^99999 ≤ L.2.1)
    (hor : L.2.1 ≤ L.1 ∧ L.2.1 ≤ L.2.2.2 ∧ L.1 ≤ L.2.2.1 ∧ L.2.2.2 ≤ L.2.2.1)
    (hmax : L.2.2.1 ≤ R^100000) (hfree : Squarefree (prod4 L))
    (hcheap : charge R L < 9597600*log R) :
    ∃ C B : Row, L = times C B ∧ Primes B ∧ SmallParts R C ∧ prod4 C ≤ R^199950 := by
  have hR : 1 ≤ R := by omega
  have la := penalty_nn hR L.1
  have lb := penalty_nn hR L.2.1
  have lc := penalty_nn hR L.2.2.1
  have ld := penalty_nn hR L.2.2.2
  unfold charge at hcheap
  obtain ⟨pa,da,ha,ea,hda,wa⟩ := leave_one hr (hfree.squarefree_of_dvd (div_parts L).1)
    (by omega) (by omega) (by linarith only [hcheap,lb,lc,ld])
  obtain ⟨pb,db,hb,eb,hdb,wb⟩ := leave_one hr (hfree.squarefree_of_dvd (div_parts L).2.1)
    hsub (by omega) (by linarith only [hcheap,la,lc,ld])
  obtain ⟨pc,dc,hc,ec,hdc,wc⟩ := leave_one hr (hfree.squarefree_of_dvd (div_parts L).2.2.1)
    (by omega) hmax (by linarith only [hcheap,la,lb,ld])
  obtain ⟨pd,dd,hd,ed,hdd,wd⟩ := leave_one hr (hfree.squarefree_of_dvd (div_parts L).2.2.2)
    (by omega) (by omega) (by linarith only [hcheap,la,lb,lc])
  refine ⟨(da,db,dc,dd),(pa,pb,pc,pd),
    Prod.ext ea (Prod.ext eb (Prod.ext ec ed)),⟨ha,hb,hc,hd⟩,⟨hda,hdb,hdc,hdd⟩,?_⟩
  dsimp [prod4]
  have hp : 0 < R^99999 := pow_pos (by omega) _
  have da0 : 0 < da := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ea;omega)
  have db0 : 0 < db := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at eb;omega)
  have dc0 : 0 < dc := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ec;omega)
  have dd0 : 0 < dd := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ed;omega)
  by_contra! hx
  have hL := log_nat_le (pow_pos (show 0<R by omega) _) hx.le
  rw [log_nat_pow,log_mult4 da0 db0 dc0 dd0] at hL
  norm_num at hL
  linarith only [wa,wb,wc,wd,hcheap,hL]

end Heronian
end

/-! ## A uniform weak divisor bound. -/

section
namespace WeakDivisorPower

/-- Absorb the exponent e into 2^e after paying a constant depending only on k. -/
lemma exponent_bound (k e : ℕ) : (e + 1)^k ≤ (k + 1)^k * 2^e := by
  let t := e / (k + 1)
  have hdiv : (k + 1) * t + e % (k + 1) = e := Nat.div_add_mod _ _
  have hrem : e % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have ht : e + 1 ≤ (k + 1) * (t + 1) := by
    rw [Nat.mul_succ]
    omega
  have htk : t * k ≤ e := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right t (Nat.le_succ k)).trans (Nat.mul_div_le _ _)
  calc
    (e + 1)^k ≤ ((k + 1) * 2^t)^k :=
      Nat.pow_le_pow_left (ht.trans (Nat.mul_le_mul_left _ (show t + 1 ≤ 2^t from Nat.lt_two_pow_self))) k
    _ = (k + 1)^k * 2^(t * k) := by rw [mul_pow, pow_mul]
    _ ≤ (k + 1)^k * 2^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) htk)

/-- For p at least 2^k no constant is needed. -/
lemma prime_bound (k e p : ℕ) (hp : p.Prime) :
    (e + 1)^k ≤ (if p < 2^k then (k + 1)^k else 1) * p^e := by
  split_ifs with h
  · exact (exponent_bound k e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le e))
  · rw [one_mul]
    calc
      (e + 1)^k ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
      _ = (2^k)^e := pow_right_comm 2 e k
      _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt h) _

lemma bound (k n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ k ≤ ((k + 1)^k)^(2^k) * n := by
  have hsub : n.primeFactors.filter (fun p => p < 2^k) ⊆ Finset.range (2^k) :=
    fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2^k then (k + 1)^k else 1) * p^(n.factorization p) :=
      Finset.prod_le_prod' fun p hp =>
        prime_bound k (n.factorization p) p (Nat.prime_of_mem_primeFactors hp)
    _ = ((k + 1)^k)^(n.primeFactors.filter (fun p => p < 2^k)).card * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← Finset.prod_filter (fun p : ℕ => p < 2^k) (fun _ => (k+1)^k), Finset.prod_const]
    _ ≤ ((k + 1)^k)^(2^k) * n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hc)

end WeakDivisorPower

theorem weak_divisor_power_bound (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ k ≤ C * n := by
  exact ⟨((k + 1)^k)^(2^k), WeakDivisorPower.bound k⟩
end

/-! ## Sparse fibers imply a convergent weighted reciprocal sum. -/

section
namespace SparseDivisorTailAux

/-- The exponent k = 7m+2 pays for both divisor weights, and keeps one
    extra factor each of n and d in the denominator after taking kth roots. -/
private theorem power_bound
    {A B C m d t n : ℕ} (hB : 0 < B)
    (hd : 0 < d) (ht : 0 < t) (he : n = d * t) (hs : d ≤ t ^ m)
    (hC : ∀ u : ℕ, 0 < u → u.divisors.card ^ (4*(7*m+2)) ≤ C*u) :
    ((A * (B*d^4).divisors.card^4) * n.divisors.card^4) ^ (7*m+2) *
      d ^ (7*m+2+1) * n ≤ (A^(7*m+2)*C*C*B) * n^(7*m+2) := by
  have hn : 0 < n := he ▸ Nat.mul_pos hd ht
  have hp : d^7 ≤ t^(7*m) := by
    rw [Nat.mul_comm 7 m, pow_mul]
    exact Nat.pow_le_pow_left hs 7
  have hpow : d^(7*m+2+5)*n^2 ≤ n^(7*m+2) := by
    rw [he]
    calc
      _ = (d^(7*m)*d^7)*(d*t)^2 := by ring
      _ ≤ (d^(7*m)*t^(7*m))*(d*t)^2 := by gcongr
      _ = _ := by rw [← mul_pow, ← pow_add]
  have hu := hC (B*d^4) (by positivity)
  have hv := hC n hn
  calc
    _ = (A^(7*m+2)*(B*d^4).divisors.card^(4*(7*m+2))) *
          n.divisors.card^(4*(7*m+2)) * d^(7*m+2+1)*n := by
          simp only [mul_pow, pow_mul]
    _ ≤ (A^(7*m+2)*(C*(B*d^4))) * (C*n) * d^(7*m+2+1)*n := by gcongr
    _ = (A^(7*m+2)*C*C*B) * (d^(7*m+2+5)*n^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

private theorem root_bound
    {L n d R k : ℕ} {δ : ℝ} (hk : 0 < k) (hn : 0 < n) (hd : 0 < d)
    (hδ : 0 < δ) (hR : (R : ℝ) ≤ n * δ^k)
    (h : (L * n.divisors.card^4)^k * d^(k+1) * n ≤ R * n^k) :
    (L : ℝ) * ((n.divisors.card : ℝ)^4 / n) ≤
      δ * (1 / (d : ℝ) ^ (1 + 1 / (k : ℝ))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k+1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk'.ne']
    simp
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hn' (Real.rpow_pos_of_pos hd' _)).2
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hd'.le, hexp, Real.rpow_natCast, mul_pow δ]
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ (R : ℝ) * n^k := by exact_mod_cast h
    _ ≤ ((n : ℝ) * δ^k) * n^k := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

end SparseDivisorTailAux

theorem sparse_divisor_tail
    (divBound : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ k ≤ C*n)
    (P : ℕ → Prop) (V : ℕ → ℕ → Prop) (m A B : ℕ) (hB : 0 < B)
    (cover : ∀ n, P n → ∃ d t : ℕ, 0 < d ∧ 0 < t ∧ n = d*t ∧ d ≤ t^m ∧ V d t)
    (fiber : ∀ d : ℕ, 0 < d → ∀ U : Finset ℕ,
        (∀ t ∈ U, V d t) → U.card ≤ A * (B*d^4).divisors.card^4) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, K < n ∧ P n) →
        ∑ n ∈ S, (n.divisors.card : ℝ)^4 / n < ε := by
  classical
  intro ε hε
  let k := 7*m+2
  have hk : 0 < k := by unfold k; omega
  let z : ℕ → ℝ := fun d => 1 / (d : ℝ) ^ (1 + 1 / (k : ℝ))
  have hz (d : ℕ) : 0 ≤ z d := by unfold z; positivity
  have hsum : Summable z := by
    apply Real.summable_one_div_nat_rpow.mpr
    exact lt_add_of_pos_right _ (by positivity)
  let Z := ∑' d, z d
  have hZ : 0 ≤ Z := tsum_nonneg hz
  let δ := ε / (Z + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ * Z < ε := by
    calc
      δ * Z < δ * (Z+1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC⟩ := divBound (4*k)
  let R := A^k*C*C*B
  obtain ⟨K, hK⟩ := exists_nat_gt ((R : ℝ) / δ^k)
  refine ⟨K, ?_⟩
  intro S hS
  let w : ℕ → ℝ := fun n => (n.divisors.card : ℝ)^4 / n
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have choosePair : ∀ n : ℕ, ∃ d t : ℕ, n ∈ S →
      0 < d ∧ 0 < t ∧ n = d*t ∧ d ≤ t^m ∧ V d t := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨d,t,h⟩ := cover n (hS n hn).2
      exact ⟨d,t,fun _ => h⟩
    · exact ⟨0,0,fun h => (hn h).elim⟩
  choose f g hfg using choosePair
  have hpart (d : ℕ) (hdS : d ∈ S.image f) :
      (∑ n ∈ S with f n = d, w n) ≤ δ * z d := by
    let U := S.filter (fun n => f n = d)
    have hU (n : ℕ) (hn : n ∈ U) :
        0 < d ∧ 0 < g n ∧ n = d*g n ∧ d ≤ (g n)^m ∧ V d (g n) := by
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hn
      rw [← he]
      exact hfg n hs
    have hne : U.Nonempty := by
      obtain ⟨r, hr, e⟩ := Finset.mem_image.mp hdS
      exact ⟨r, Finset.mem_filter.mpr ⟨hr,e⟩⟩
    obtain ⟨r, hr, hmax⟩ := U.exists_max_image w hne
    obtain ⟨hd,ht,he,hs,_⟩ := hU r hr
    have hi : Set.InjOn g (U : Set ℕ) := by
      intro i hi j hj hij
      exact ((hU i hi).2.2.1.trans (congrArg (d * ·) hij)).trans (hU j hj).2.2.1.symm
    have hc := fiber d hd (U.image g) (by
      intro t h
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      exact (hU n hn).2.2.2.2)
    rw [Finset.card_image_iff.mpr hi] at hc
    have hKr := (hS r (Finset.mem_filter.mp hr).1).1
    have hr0 : 0 < r := Nat.zero_lt_of_lt hKr
    have hR : (R : ℝ) ≤ r * δ^k := by
      apply ((div_lt_iff₀ (by positivity : 0 < δ^k)).mp _).le
      exact hK.trans (by exact_mod_cast hKr)
    calc
      ∑ n ∈ U, w n ≤ (U.card : ℝ) * w r := by
        simpa only [nsmul_eq_mul] using U.sum_le_card_nsmul w (w r) hmax
      _ ≤ ((A * (B*d^4).divisors.card^4 : ℕ) : ℝ) * w r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw r)
      _ ≤ δ * z d := SparseDivisorTailAux.root_bound hk hr0 hd hδ hR
        (SparseDivisorTailAux.power_bound hB hd ht he hs hC)
  calc
    ∑ n ∈ S, w n = ∑ d ∈ S.image f, ∑ n ∈ S with f n = d, w n :=
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem f hn) w).symm
    _ ≤ ∑ d ∈ S.image f, δ * z d := Finset.sum_le_sum hpart
    _ = δ * ∑ d ∈ S.image f, z d := (Finset.mul_sum ..).symm
    _ ≤ δ * Z := mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ (fun d _ => hz d)) hδ.le
    _ < ε := hsmall
end

/-! ## A univariate polynomial bounds each fiber for an exceptional denominator. -/

section
open Finset Polynomial
namespace Heronian

def tupleSet (s : Finset ℕ) : Finset Row := s ×ˢ s ×ˢ s ×ˢ s

lemma tupleCard (s : Finset ℕ) : (tupleSet s).card=s.card^4 := by
  simp only [tupleSet,card_product];ring

def row4 := tupleSet (range 5)

lemma cardRow4 : row4.card=625 := by rw [row4,tupleCard,card_range]; decide

lemma memRow4 {p : Row} (h : deg p = 4) : p ∈ row4 := by
  unfold deg at h
  simp only [row4,tupleSet,mem_product,mem_range]
  omega

noncomputable def bp (p h : Row) : Polynomial ℤ :=
  C (h.1:ℤ) * X^p.1 + C (h.2.1:ℤ) * X^p.2.1 + C (h.2.2.1:ℤ) * X^p.2.2.1 -
    C (h.2.2.2:ℤ) * X^p.2.2.2

lemma bp_degree {p h : Row} (hp : p ∈ row4) : (bp p h).natDegree ≤ 4 := by
  simp only [row4,tupleSet,mem_product,mem_range] at hp
  unfold bp
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · apply le_trans (natDegree_add_le _ _)
    apply max_le
    · apply le_trans (natDegree_add_le _ _)
      apply max_le <;> apply le_trans (natDegree_C_mul_le _ _) <;> rw [natDegree_X_pow] <;> omega
    · apply le_trans (natDegree_C_mul_le _ _);rw [natDegree_X_pow];omega
  · apply le_trans (natDegree_C_mul_le _ _);rw [natDegree_X_pow];omega

lemma bp_ne {p h : Row} (h1 : 0 < h.1) (h2 : 0 < h.2.1) (h3 : 0 < h.2.2.1)
    (he : ¬(p.1=p.2.2.2 ∧ p.2.1=p.2.2.2 ∧ p.2.2.1=p.2.2.2)) : bp p h ≠ 0 := by
  intro h0
  have e (k : ℕ) (hk : k ≠ p.2.2.2) : k ≠ p.1 ∧ k ≠ p.2.1 ∧ k ≠ p.2.2.1 := by
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) h0
    simp only [bp,coeff_sub,coeff_add,coeff_C_mul_X_pow,if_neg hk,coeff_zero] at hc
    split_ifs at hc <;> omega
  by_cases i : p.1 = p.2.2.2
  · by_cases j : p.2.1=p.2.2.2
    · exact (e p.2.2.1 (fun r => he ⟨i,j,r⟩)).2.2 rfl
    · exact (e p.2.1 j).2.1 rfl
  · exact (e p.1 i).1 rfl

def Witness (B d t : ℕ) : Prop :=
  ∃ e ∈ row4, ∃ h ∈ tupleSet (B*d^4).divisors, bp e h ≠ 0 ∧ (bp e h).IsRoot (t:ℤ)

lemma witness_fiber (B d : ℕ) (U : Finset ℕ) (hu : ∀ t ∈ U, Witness B d t) :
    U.card ≤ 2500*(B*d^4).divisors.card^4 := by
  classical
  let S := row4 ×ˢ tupleSet (B*d^4).divisors
  let f : Row × Row → Finset ℤ := fun r => (bp r.1 r.2).roots.toFinset
  have hsub : U.map (Nat.castEmbedding (R := ℤ)) ⊆ S.biUnion f := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    obtain ⟨p,hp,h,hh,hn,hr⟩ := hu t ht
    exact mem_biUnion.mpr ⟨(p,h),mem_product.mpr ⟨hp,hh⟩,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hr)⟩
  have hcard (r : Row × Row) (hr : r ∈ S) : (f r).card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (bp_degree (mem_product.mp hr).1))
  calc
    U.card = (U.map (Nat.castEmbedding (R := ℤ))).card := (card_map _).symm
    _ ≤ (S.biUnion f).card := card_le_card hsub
    _ ≤ ∑ r ∈ S, (f r).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := sum_le_sum hcard
    _ = _ := by rw [sum_const,smul_eq_mul,show S.card=625*(B*d^4).divisors.card^4 by
                   rw [show S=row4 ×ˢ tupleSet (B*d^4).divisors by rfl,card_product,cardRow4,tupleCard]]
                ring

end Heronian
end

/-! ## Select a large group of primes with identical exponent patterns. -/

section
open Finset
namespace Heronian

lemma heavy_group {E : ℕ} (he : 1 < E) (hs : Squarefree E) (f : ℕ → Row)
    (hf : ∀ p ∈ E.primeFactors, f p ∈ row4) :
    ∃ r ∈ row4, ∃ t d : ℕ, E=d*t ∧ 1<t ∧ 0<d ∧ d≤t^625 ∧
      t = ∏ p ∈ E.primeFactors with f p=r, p ∧ ∃ p ∈ E.primeFactors, f p=r := by
  let g : Row → ℕ := fun r => ∏ p ∈ E.primeFactors with f p=r, p
  have eg : ∏ r ∈ row4, g r = E := by
    exact (prod_fiberwise_of_maps_to hf id).trans (Nat.prod_primeFactors_of_squarefree hs)
  have hn : row4.Nonempty := card_pos.mp (by rw [cardRow4];decide)
  obtain ⟨r,hr,hmax⟩ := exists_max_image row4 g hn
  have hbig : E ≤ (g r)^625 := by
    calc
      E = ∏ j ∈ row4, g j := eg.symm
      _ ≤ ∏ _ ∈ row4, g r := prod_le_prod (fun _ _ => Nat.zero_le _) hmax
      _ = _ := by rw [prod_const,cardRow4]
  have hgt : 1 < g r := by
    by_contra! hk
    have t := Nat.pow_le_pow_left hk 625
    rw [one_pow] at t
    omega
  have ht : g r ∣ E := eg ▸ dvd_prod_of_mem g hr
  obtain ⟨d,ed⟩ := ht
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ed;omega)
  refine ⟨r,hr,g r,d,ed.trans (mul_comm _ _),hgt,hd,
    le_trans (Nat.le_of_dvd (by omega : 0 < E) (by rw [ed];exact dvd_mul_left _ _)) hbig,rfl,?_⟩
  by_contra hn'
  have h0 : (E.primeFactors.filter fun p => f p=r) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun p hp => hn' ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  simp [g,h0] at hgt

lemma group_factor {x e : ℕ} {S : Finset ℕ} (hx : 0 < x)
    (he : ∀ p ∈ S, Nat.factorization x p=e) : (∏ p ∈ S, p)^e ∣ x := by
  by_cases he0 : e = 0
  · simp [he0]
  have hsub : S ⊆ x.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr ((he p hp).symm ▸ he0) : p ∈ x.primeFactors),
      Nat.dvd_of_factorization_pos ((he p hp).symm ▸ he0),hx.ne'⟩
  rw [← prod_pow,prod_congr rfl (show ∀ p ∈ S, p^e = p^(Nat.factorization x p) from
        fun p hp => by rw [he p hp])]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p^(Nat.factorization x p)) hsub).trans
    (dvd_of_eq (Nat.prod_factorization_pow_eq_self hx.ne'))

def pattern (x y z w p : ℕ) : Row :=
  (x.factorization p,y.factorization p,z.factorization p,w.factorization p)

lemma pattern_ok {x y z w B E : ℕ} (hb : 0 < B) (hs : Squarefree E) (hc : Nat.Coprime E B)
    (h : x*y*z*w=B*E^4) (p : ℕ) (hp : p ∈ E.primeFactors) :
    deg (pattern x y z w p)=4 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpe := Nat.dvd_of_mem_primeFactors hp
  have ep := Nat.factorization_eq_one_of_squarefree hs hpp hpe
  have bp := Nat.factorization_eq_zero_of_not_dvd
    (hpp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpe))
  have hh : 0 < x*y*z*w := by rw [h];exact mul_pos hb (pow_pos (Nat.pos_of_ne_zero hs.ne_zero) _)
  have hx : x ≠ 0 := by intro h';simp [h'] at hh
  have hy : y ≠ 0 := by intro h';simp [h'] at hh
  have hz : z ≠ 0 := by intro h';simp [h'] at hh
  have hw : w ≠ 0 := by intro h';simp [h'] at hh
  have ht := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hx hy) hz) hw,
    Nat.factorization_mul (mul_ne_zero hx hy) hz,Nat.factorization_mul hx hy,
    Nat.factorization_mul hb.ne' (pow_ne_zero 4 hs.ne_zero),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,bp,ep,smul_eq_mul,zero_add,mul_one] at ht
  exact ht

end Heronian
end

/-! ## Exceptional denominators satisfy the sparse-fiber criterion. -/

section
open Finset Polynomial
namespace Heronian

def baseSq (T : ℕ) := (72*T^2)^2
def Rare (T E : ℕ) : Prop := Bad T E ∧ Squarefree E ∧ Nat.Coprime E (baseSq T)

lemma pattern_unlike {x y z w E p : ℕ} (hp : p ∈ E.primeFactors)
    (hp4 : deg (pattern x y z w p)=4) (hg : E.Coprime (Nat.gcd x (Nat.gcd y z))) :
    let r := pattern x y z w p
    ¬(r.1=r.2.2.2 ∧ r.2.1=r.2.2.2 ∧ r.2.2.1=r.2.2.2) := by
  dsimp [pattern,deg] at hp4 ⊢
  intro h
  have hx := Nat.dvd_of_factorization_pos (show x.factorization p ≠ 0 by omega)
  have hy := Nat.dvd_of_factorization_pos (show y.factorization p ≠ 0 by omega)
  have hz := Nat.dvd_of_factorization_pos (show z.factorization p ≠ 0 by omega)
  exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hg.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))) (Nat.dvd_gcd hx (Nat.dvd_gcd hy hz))

lemma witness_of_group {x y z w B E d t : ℕ} {r : Row} (hb : 0 < B)
    (hd : 0 < d) (het : E=d*t) (ht : 1<t) (hprod : x*y*z*w=B*E^4)
    (hadd : x+y+z=w) (hdeg : deg r = 4)
    (hneq : ¬(r.1=r.2.2.2 ∧ r.2.1=r.2.2.2 ∧ r.2.2.1=r.2.2.2))
    (hgrp : t = ∏ p ∈ E.primeFactors with pattern x y z w p=r, p) :
    Witness B d t := by
  have he0 : 0 < E := by rw [het];positivity
  have hp : 0 < x*y*z*w := by rw [hprod];positivity
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;simp [h] at hp)
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro h;simp [h] at hp)
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro h;simp [h] at hp)
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro h;simp [h] at hp)
  let S := E.primeFactors.filter fun p => pattern x y z w p=r
  have hval (p : ℕ) (hp : p ∈ S) : pattern x y z w p=r := (mem_filter.mp hp).2
  have div (n k : ℕ) (hn : 0<n) (h : ∀ p ∈ S, n.factorization p=k) : t^k ∣ n :=
    hgrp.symm ▸ group_factor hn h
  obtain ⟨a,ea⟩ := div x r.1 hx (fun p hp => congrArg Prod.fst (hval p hp))
  obtain ⟨b,eb⟩ := div y r.2.1 hy (fun p hp => congrArg (fun e : Row => e.2.1) (hval p hp))
  obtain ⟨c,ec⟩ := div z r.2.2.1 hz (fun p hp => congrArg (fun e : Row => e.2.2.1) (hval p hp))
  obtain ⟨f,ef⟩ := div w r.2.2.2 hw (fun p hp => congrArg (fun e : Row => e.2.2.2) (hval p hp))
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h;simp [ea,h] at hx)
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro h;simp [eb,h] at hy)
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h;simp [ec,h] at hz)
  have he : prod4 (a,b,c,f)=B*d^4 := by
    dsimp [prod4]
    rw [ea,eb,ec,ef,het] at hprod
    apply Nat.mul_left_cancel (show 0 < t^4 by positivity)
    calc
      _ = t^r.1*a*(t^r.2.1*b)*(t^r.2.2.1*c)*(t^r.2.2.2*f) := by
        conv_lhs => rw [← hdeg]
        simp only [deg,pow_add]
        ring
      _ = _ := by rw [hprod];ring
  have hb0 : B*d^4 ≠ 0 := by positivity
  have hdv := div_parts (a,b,c,f)
  rw [he] at hdv
  refine ⟨r,memRow4 hdeg,(a,b,c,f),?_,bp_ne ha hb' hc hneq,?_⟩
  · simp only [tupleSet,mem_product,Nat.mem_divisors]
    exact ⟨⟨hdv.1,hb0⟩,⟨hdv.2.1,hb0⟩,⟨hdv.2.2.1,hb0⟩,⟨hdv.2.2.2,hb0⟩⟩
  · rw [ea,eb,ec,ef] at hadd
    simp only [IsRoot,bp,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero]
    rw [mul_comm (a:ℤ),mul_comm (b:ℤ),mul_comm (c:ℤ),mul_comm (f:ℤ)]
    exact_mod_cast hadd

lemma rare_cover {T E : ℕ} (ht : 0 < T) (hp : Rare T E) :
    ∃ d t : ℕ, 0 < d ∧ 0 < t ∧ E = d*t ∧ d ≤ t^625 ∧ Witness (baseSq T) d t := by
  obtain ⟨⟨he,x,y,z,hprod,hg⟩,hs,hc⟩ := hp
  have hb : 0 < baseSq T := by unfold baseSq;positivity
  have ep : x*y*z*(x+y+z)=baseSq T*E^4 := by rw [hprod];unfold baseSq;ring
  have he4 := pattern_ok hb hs hc ep
  obtain ⟨r,_,t,d,hed,hgt,hd,hle,hgrp,p,hp,hpr⟩ := heavy_group he hs _
    (fun p hp => memRow4 (he4 p hp))
  have hdeg := he4 p hp
  have hneq := pattern_unlike hp hdeg hg
  rw [hpr] at hdeg
  dsimp only at hneq
  rw [hpr] at hneq
  exact ⟨d,t,hd,by omega,hed,hle,witness_of_group hb hd hed hgt ep rfl hdeg hneq hgrp⟩

lemma rare_tail {T : ℕ} (ht : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, K < n ∧ Rare T n) →
        ∑ n ∈ S, (n.divisors.card : ℝ)^4 / n < ε :=
  sparse_divisor_tail weak_divisor_power_bound (Rare T) (Witness (baseSq T)) 625 2500
    (baseSq T) (by unfold baseSq;positivity) (fun _ => rare_cover ht) (fun d _ => witness_fiber _ d)

end Heronian
end

/-! ## Small elements of a kernel and elementary bounds for square boundaries. -/

section
/-! Three independent bounds for short integral vectors and square boundaries. -/

/-- Pigeonhole two points of the square and then minimize the height inside the kernel. -/
theorem finite_kernel_short {G : Type} [AddCommGroup G] [Fintype G]
    (f : (ℤ × ℤ) →+ G) :
    ∃ v : ℤ × ℤ, f v = 0 ∧ 0 < max v.1.natAbs v.2.natAbs ∧
      (max v.1.natAbs v.2.natAbs)^2 ≤ Fintype.card G ∧
      ∀ w : ℤ × ℤ, f w = 0 → w ≠ 0 →
        max v.1.natAbs v.2.natAbs ≤ max w.1.natAbs w.2.natAbs := by
  classical
  let t := (Fintype.card G).sqrt
  let lift : Fin (t+1) × Fin (t+1) → ℤ × ℤ :=
    fun x => ((x.1.val : ℤ), (x.2.val : ℤ))
  have size : Fintype.card G < Fintype.card (Fin (t+1) × Fin (t+1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt _
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ lift) size
  let z := lift x - lift y
  have hz : f z = 0 := by
    change f (lift x - lift y) = 0
    rw [map_sub, sub_eq_zero]
    exact heq
  have zn : z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply hne
    simpa [lift, Prod.ext_iff, Fin.ext_iff] using e
  have zle : max z.1.natAbs z.2.natAbs ≤ t := by
    dsimp [z, lift]
    omega
  have pos (w : ℤ × ℤ) (hw : w ≠ 0) : 0 < max w.1.natAbs w.2.natAbs := by
    by_contra h
    apply hw
    apply Prod.ext <;> change _ = (0 : ℤ) <;> omega
  let P (k : ℕ) := ∃ w : ℤ × ℤ, f w = 0 ∧ w ≠ 0 ∧ max w.1.natAbs w.2.natAbs = k
  have ex : ∃ k : ℕ, P k := ⟨_, z, hz, zn, rfl⟩
  obtain ⟨v, hv, vn, vm⟩ := Nat.find_spec ex
  refine ⟨v, hv, pos v vn, ?_, ?_⟩
  · have m : Nat.find ex ≤ max z.1.natAbs z.2.natAbs :=
      Nat.find_min' ex ⟨z, hz, zn, rfl⟩
    rw [vm]
    exact (Nat.pow_le_pow_left (m.trans zle) 2).trans (Nat.sqrt_le' _)
  · intro w hw hn
    rw [vm]
    exact Nat.find_min' ex ⟨w, hw, hn, rfl⟩

namespace IntegerSquareBoundary

/-- At a corner choose the vertical side. The second component is the free coordinate. -/
private def tag (h : ℕ) (v : ℤ × ℤ) : Fin 4 × ℤ :=
  if v.1 = h then (0, v.2)
  else if v.1 = -(h : ℤ) then (1, v.2)
  else if v.2 = h then (2, v.1)
  else (3, v.1)

private theorem same_side (h : ℕ) (hh : 0 < h) (v w : ℤ × ℤ)
    (hv : max v.1.natAbs v.2.natAbs = h) (hw : max w.1.natAbs w.2.natAbs = h)
    (ht : (tag h v).1 = (tag h w).1) :
    (v.1 = w.1 ∧ v.1 ≠ 0 ∧ (tag h v).2 = v.2 ∧ (tag h w).2 = w.2) ∨
    (v.2 = w.2 ∧ v.2 ≠ 0 ∧ (tag h v).2 = v.1 ∧ (tag h w).2 = w.1) := by
  unfold tag at *
  split_ifs at * <;> simp only [and_true] at * <;> omega

end IntegerSquareBoundary

open IntegerSquareBoundary in
theorem integer_square_shell (h : ℕ) (hh : 0 < h) (S : Finset (ℤ × ℤ))
    (hs : ∀ v ∈ S, max v.1.natAbs v.2.natAbs = h) :
    S.card ≤ 12*h := by
  let T := (Finset.univ : Finset (Fin 4)) ×ˢ Finset.Icc (-(h : ℤ)) (h : ℤ)
  have count : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (tag h)
    · intro v hv
      have hmax := hs v hv
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ?_⟩
      unfold tag
      split_ifs <;> simp only <;> omega
    · intro v hv w hw he
      have ht := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      rcases same_side h hh v w (hs v hv) (hs w hw) ht with
        ⟨e, _, ev, ew⟩ | ⟨e, _, ev, ew⟩
      · exact Prod.ext e (ev.symm.trans (hsnd.trans ew))
      · exact Prod.ext (ev.symm.trans (hsnd.trans ew)) e
  simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc] at count
  omega

open IntegerSquareBoundary in
theorem integer_square_line (h : ℕ) (hh : 0 < h) (S : Finset (ℤ × ℤ))
    (hs : ∀ v ∈ S, max v.1.natAbs v.2.natAbs = h)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hl : ∀ v ∈ S, a*v.1+b*v.2=0) :
    S.card ≤ 4 := by
  have count : S.card ≤ (Finset.univ : Finset (Fin 4)).card := by
    apply Finset.card_le_card_of_injOn (fun v => (tag h v).1)
    · intro v _
      exact Finset.mem_univ _
    · intro v hv w hw he
      have hv' := hl v hv
      have hw' := hl w hw
      rcases same_side h hh v w (hs v hv) (hs w hw) he with
        ⟨e, ne, _, _⟩ | ⟨e, ne, _, _⟩
      · have hb : b ≠ 0 := by
          intro bz
          rw [bz, zero_mul, add_zero] at hv'
          exact (hab.resolve_right (not_not.mpr bz)) ((mul_eq_zero.mp hv').resolve_right ne)
        rw [← e] at hw'
        exact Prod.ext e (mul_left_cancel₀ hb (add_left_cancel (hv'.trans hw'.symm)))
      · have ha : a ≠ 0 := by
          intro az
          rw [az, zero_mul, zero_add] at hv'
          exact (hab.resolve_left (not_not.mpr az)) ((mul_eq_zero.mp hv').resolve_right ne)
        rw [← e] at hw'
        exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel (hv'.trans hw'.symm))) e
  simpa using count
end

/-! ## Count zeros of a polynomial on a lattice by slicing parallel to a shortest vector. -/

section
/-! A uniform bound for separated lattice zeros, by slicing along the given vector. -/
namespace LatticePolynomialAux
open Finset

private def det (u v : ℤ) (z : ℕ × ℕ) : ℤ := u * z.2 - v * z.1

private lemma det_bound {u v : ℤ} {h X : ℕ} {z : ℕ × ℕ}
    (hu : u.natAbs ≤ h) (hv : v.natAbs ≤ h) (hz : z.1 ≤ X ∧ z.2 ≤ X) :
    (det u v z).natAbs ≤ h * (2 * X) := by
  unfold det
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  calc
    _ ≤ h*X + h*X := Nat.add_le_add (Nat.mul_le_mul hu hz.2) (Nat.mul_le_mul hv hz.1)
    _ = _ := by ring

/-- Bound the number of parallel lines using the determinant spacing. -/
private lemma levels (T : Finset ℤ) {h D X : ℕ}
    (hh : 0 < h) (hX : h ≤ X) (hD : h^2 ≤ D)
    (ht : ∀ a ∈ T, (D:ℤ) ∣ a ∧ a.natAbs ≤ h * (2 * X)) :
    T.card * h ≤ 5 * X := by
  let L : ℕ := (2 * X) / h
  have hh' : T.card ≤ (Icc (-(L:ℤ)) (L:ℤ)).card := by
    apply card_le_card_of_injOn (fun a => a / (D:ℤ))
    · intro a ha
      obtain ⟨hd,hb⟩ := ht a ha
      have hl : (a / (D:ℤ)).natAbs ≤ L := by
        apply (Nat.le_div_iff_mul_le hh).mpr
        apply Nat.le_of_mul_le_mul_left _ hh
        calc
          _ = (a / (D:ℤ)).natAbs * h^2 := by ring
          _ ≤ (a / (D:ℤ)).natAbs * D := Nat.mul_le_mul_left _ hD
          _ = a.natAbs := by
            simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
              congrArg Int.natAbs (Int.ediv_mul_cancel hd)
          _ ≤ _ := hb
      change a / (D:ℤ) ∈ Icc (-(L:ℤ)) (L:ℤ)
      exact mem_Icc.mpr (by omega)
    · intro a ha b hb he
      change a / (D:ℤ) = b / (D:ℤ) at he
      rw [← Int.ediv_mul_cancel (ht a ha).1, ← Int.ediv_mul_cancel (ht b hb).1, he]
  rw [Int.card_Icc] at hh'
  have hb : T.card ≤ 2 * L + 1 := by omega
  have hq : L*h ≤ 2*X := Nat.div_mul_le_self _ _
  calc
    _ ≤ (2*L+1)*h := Nat.mul_le_mul_right _ hb
    _ = 2*(L*h)+h := by ring
    _ ≤ _ := by omega

private lemma nat_dist_abs (a b : ℕ) :
    ((a:ℤ) - (b:ℤ)).natAbs = Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega

private lemma same_level {u v : ℤ} (hu : 0 < u.natAbs) (hv : v.natAbs ≤ u.natAbs)
    {z w : ℕ × ℕ} (he : det u v z = det u v w) :
    Nat.dist z.2 w.2 ≤ Nat.dist z.1 w.1 := by
  have eq : u*((z.2:ℤ)-w.2) = v*((z.1:ℤ)-w.1) := by
    unfold det at he
    linear_combination he
  have ha := congrArg Int.natAbs eq
  rw [Int.natAbs_mul, Int.natAbs_mul, nat_dist_abs, nat_dist_abs] at ha
  exact Nat.le_of_mul_le_mul_left (ha.le.trans (Nat.mul_le_mul_right _ hv)) hu

private lemma small_dist {x y h : ℕ} (hh : 0 < h) (he : x/h = y/h) :
    Nat.dist x y < h := by
  have h1 := Nat.div_mul_le_self x h
  have h2 := Nat.div_mul_le_self y h
  have h3 : x < (x/h+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (by omega)
  have h4 : y < (y/h+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (by omega)
  rw [he] at h1 h3
  rw [Nat.add_mul,one_mul] at h3 h4
  rcases le_total x y with hxy|hyx
  · rw [Nat.dist_eq_sub_of_le hxy]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyx]; omega

private lemma packing {u v : ℤ} {h X : ℕ} (T : Finset (ℕ × ℕ)) (hh : 0 < h)
    (hu : h = u.natAbs) (hv : v.natAbs ≤ u.natAbs)
    (hx : ∀ z ∈ T, z.1 ≤ X)
    (ht : ∀ z ∈ T, ∀ w ∈ T, det u v z = det u v w)
    (hs : ∀ z ∈ T, ∀ w ∈ T, z ≠ w →
        h ≤ max (Nat.dist z.1 w.1) (Nat.dist z.2 w.2)) :
    T.card ≤ X/h+1 := by
  have he : T.card ≤ (range (X/h+1)).card := by
    apply card_le_card_of_injOn (fun z => z.1/h)
    · intro z hz
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx z hz)))
    · intro z hz w hw he
      by_contra hn
      have hd := hs z hz w hw hn
      have hzn := same_level (hu ▸ hh) hv (ht z hz w hw)
      rw [max_eq_left hzn] at hd
      exact (small_dist hh he).not_ge hd
  simpa using he

private lemma root_count {α : Type} (T : Finset α) (f : α → ℚ) (Q : Polynomial ℚ) {d : ℕ}
    (hQ : Q ≠ 0) (hd : Q.natDegree ≤ d)
    (hi : Set.InjOn f ↑T) (hz : ∀ a ∈ T, Q.eval (f a) = 0) :
    T.card ≤ d := by
  calc
    _ ≤ Q.roots.toFinset.card := by
      apply card_le_card_of_injOn f _ hi
      intro a ha
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr (hz a ha))
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ d := hd

private def Restr (F : ℚ → ℚ → ℚ) (d : ℕ) :=
  ∀ a b r s : ℚ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
    ∀ t : ℚ, Q.eval t = F (a+r*t) (b+s*t)

private def lineY (u v l : ℤ) (t : ℚ) : ℚ := l/(u:ℚ) + ((v:ℚ)/u)*t

private lemma at_point {u v l : ℤ} (hu : (u:ℚ) ≠ 0) {z : ℕ × ℕ}
    (he : det u v z = l) : lineY u v l z.1 = z.2 := by
  subst l
  unfold lineY det
  push_cast
  field_simp
  ring

private lemma ordinary {u v l : ℤ} {F : ℚ → ℚ → ℚ} {d : ℕ} {a : ℚ}
    (T : Finset (ℕ × ℕ)) (hu : (u:ℚ) ≠ 0) (hf : Restr F d)
    (hn : F a (lineY u v l a) ≠ 0)
    (ht : ∀ z ∈ T, det u v z = l)
    (hz : ∀ z ∈ T, F (z.1 : ℚ) (z.2 : ℚ) = 0) :
    T.card ≤ d := by
  obtain ⟨Q,hQ,hq⟩ := hf 0 ((l:ℚ)/u) 1 ((v:ℚ)/u)
  simp only [one_mul,zero_add] at hq
  have hne : Q ≠ 0 := by
    intro h
    apply hn
    change F a ((l:ℚ)/u + ((v:ℚ)/u)*a) = 0
    rw [← hq,h,Polynomial.eval_zero]
  apply root_count T (fun z => (z.1:ℚ)) Q hne hQ
  · intro z hzt w hwt he
    change (z.1:ℚ) = (w.1:ℚ) at he
    have hx : z.1 = w.1 := by exact_mod_cast he
    have hy : (z.2:ℚ) = w.2 := by
      rw [← at_point hu (ht z hzt), ← at_point hu (ht w hwt), hx]
    exact Prod.ext hx (by exact_mod_cast hy)
  · intro z hzt
    rw [hq]
    change F z.1 (lineY u v l z.1) = 0
    rw [at_point hu (ht z hzt)]
    exact hz z hzt

private lemma exceptional {u v : ℤ} {F : ℚ → ℚ → ℚ} {d : ℕ} {a b : ℚ}
    (T : Finset ℤ) (hu : (u:ℚ) ≠ 0) (hf : Restr F d)
    (hn : F a b ≠ 0)
    (ht : ∀ l ∈ T, F a (lineY u v l a) = 0) :
    T.card ≤ d := by
  obtain ⟨Q,hQ,hq⟩ := hf a 0 0 1
  simp only [zero_mul,add_zero,one_mul,zero_add] at hq
  have hne : Q ≠ 0 := fun h => hn (by rw [← hq,h,Polynomial.eval_zero])
  apply root_count T (fun l => lineY u v l a) Q hne hQ
  · intro l _ m _ he
    unfold lineY at he
    have he' := (div_left_inj' hu).mp (add_right_cancel he)
    exact_mod_cast he'
  · intro l hl
    rw [hq]
    exact ht l hl

/-- Horizontal component dominant. Lines through a zero of the transversal
are bounded by packing, without testing whether the whole line vanishes. -/
private lemma oriented {d : ℕ} (S : Finset (ℕ × ℕ)) (u v : ℤ) (h D X : ℕ)
    (F : ℚ → ℚ → ℚ)
    (hu : h = u.natAbs) (hv : v.natAbs ≤ u.natAbs)
    (hh : 0 < h) (hX : h ≤ X) (hD : h^2 ≤ D)
    (hbox : ∀ z ∈ S, z.1 ≤ X ∧ z.2 ≤ X)
    (hdet : ∀ z ∈ S, (D:ℤ) ∣ u * (z.2 : ℤ) - v * (z.1 : ℤ))
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      h ≤ max (Nat.dist z.1 w.1) (Nat.dist z.2 w.2))
    (hn : ∃ x y : ℚ, F x y ≠ 0)
    (hf : Restr F d)
    (hz : ∀ z ∈ S, F (z.1 : ℚ) (z.2 : ℚ) = 0) :
    S.card * h ≤ (7*d) * X := by
  have hu0 : (u:ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  obtain ⟨a,b,hab⟩ := hn
  let mark := fun z : ℕ × ℕ => F a (lineY u v (det u v z) a) = 0
  let T := S.filter mark
  let U := S.filter (fun z => ¬ mark z)
  have hpart : T.card + U.card = S.card := card_filter_add_card_filter_not mark
  have hTlevels : (T.image (det u v)).card ≤ d := by
    apply exceptional (v:=v) _ hu0 hf hab
    intro l hl
    obtain ⟨z,hzt,rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hzt).2
  have hT : T.card ≤ (X/h+1) * (T.image (det u v)).card := by
    apply card_le_mul_card_image
    intro l _
    have hs {z} (hz' : z ∈ T.filter (fun z => det u v z = l)) : z ∈ S :=
      (mem_filter.mp (mem_filter.mp hz').1).1
    refine packing _ hh hu hv (fun z hzt => (hbox z (hs hzt)).1) ?_ ?_
    · intro z hz' w hw'
      exact (mem_filter.mp hz').2.trans (mem_filter.mp hw').2.symm
    · exact fun z hz' w hw' => hsep z (hs hz') w (hs hw')
  have hUlevels : (U.image (det u v)).card * h ≤ 5*X := by
    apply levels _ hh hX hD
    intro l hl
    obtain ⟨z,hzu,rfl⟩ := mem_image.mp hl
    have hzs := (mem_filter.mp hzu).1
    exact ⟨hdet z hzs,det_bound hu.ge (hv.trans hu.ge) (hbox z hzs)⟩
  have hU : U.card ≤ d * (U.image (det u v)).card := by
    apply card_le_mul_card_image
    intro l hl
    obtain ⟨z,hzu,rfl⟩ := mem_image.mp hl
    have hm : F a (lineY u v (det u v z) a) ≠ 0 := (mem_filter.mp hzu).2
    apply ordinary _ hu0 hf hm
    · exact fun _ ht => (mem_filter.mp ht).2
    · exact fun w ht => hz w (mem_filter.mp (mem_filter.mp ht).1).1
  have hx : (X/h+1)*h ≤ 2*X := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self X h
    omega
  rw [← hpart, Nat.add_mul]
  calc
    _ ≤ ((X/h+1)*d)*h + (d * (U.image (det u v)).card)*h :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (hT.trans (Nat.mul_le_mul_left _ hTlevels)))
        (Nat.mul_le_mul_right _ hU)
    _ = d * ((X/h+1)*h) + d * ((U.image (det u v)).card*h) := by ring
    _ ≤ d * (2*X) + d*(5*X) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hUlevels)
    _ = _ := by ring

end LatticePolynomialAux

open LatticePolynomialAux in
theorem lattice_polynomial_bound (d : ℕ) :
    ∃ K : ℕ, ∀ (S : Finset (ℕ × ℕ)) (v : ℤ × ℤ) (h D X : ℕ)
      (F : ℚ → ℚ → ℚ),
      h = max v.1.natAbs v.2.natAbs →
      0 < h → h ≤ X → h^2 ≤ D →
      (∀ z ∈ S, z.1 ≤ X ∧ z.2 ≤ X) →
      (∀ z ∈ S, (D : ℤ) ∣ v.1 * (z.2 : ℤ) - v.2 * (z.1 : ℤ)) →
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
        h ≤ max (Nat.dist z.1 w.1) (Nat.dist z.2 w.2)) →
      (∃ x y : ℚ, F x y ≠ 0) →
      (∀ a b r s : ℚ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
        ∀ t : ℚ, Q.eval t = F (a+r*t) (b+s*t)) →
      (∀ z ∈ S, F (z.1 : ℚ) (z.2 : ℚ) = 0) →
      S.card * h ≤ K * X := by
  refine ⟨7*d, ?_⟩
  intro S v h D X F hmax hh hX hD hbox hdet hsep hn hf hz
  rcases le_total v.2.natAbs v.1.natAbs with hle|hle
  · rw [max_eq_left hle] at hmax
    exact oriented S v.1 v.2 h D X F hmax hle hh hX hD hbox hdet hsep hn hf hz
  rw [max_eq_right hle] at hmax
  have hi : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := Prod.swap_injective
  rw [← Finset.card_image_of_injective S hi]
  refine oriented _ v.2 v.1 h D X (fun x y => F y x)
    hmax hle hh hX hD ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hzt
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hzt
    exact (hbox w hw).symm
  · intro z hzt
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hzt
    exact dvd_sub_comm.mp (hdet w hw)
  · intro z hzt w hwt hne
    obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hzt
    obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hwt
    rw [max_comm]
    exact hsep z hz' w hw' (fun e => hne (congrArg Prod.swap e))
  · obtain ⟨x,y,hxy⟩ := hn
    exact ⟨y,x,hxy⟩
  · exact fun a b r s => hf b a s r
  · intro z hzt
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hzt
    exact hz w hw
end

/-! ## A congruence lattice associated to the four cofactors. -/

section
namespace Heronian

abbrev Vec := ℤ × ℤ
def vec (z : Pt) : Vec := (z.1,z.2)
def htV (v : Vec) : ℕ := max v.1.natAbs v.2.natAbs
def mesh (C : Row) (v : Vec) : Prop :=
  (C.1 : ℤ) ∣ v.1 ∧ (C.2.1 : ℤ) ∣ v.2 ∧ (C.2.2.1 : ℤ) ∣ v.1+6*v.2 ∧
  (C.2.2.2 : ℤ) ∣ v.1-6*v.2

def least (C : Row) (v : Vec) : Prop :=
  mesh C v ∧ 0 < htV v ∧ htV v^2 ≤ prod4 C ∧
    ∀ w : Vec, mesh C w → w ≠ 0 → htV v ≤ htV w

def proj (C : Row) : Vec →+ ZMod C.1 × ZMod C.2.1 × ZMod C.2.2.1 × ZMod C.2.2.2 where
  toFun v := ((v.1:ZMod C.1),(v.2:ZMod C.2.1),((v.1+6*v.2:ℤ):ZMod C.2.2.1),
    ((v.1-6*v.2:ℤ):ZMod C.2.2.2))
  map_zero' := by simp [Prod.mk_zero_zero]
  map_add' v w := by
    ext <;> simp <;> ring

lemma proj_zero (C : Row) (v : Vec) : proj C v = 0 ↔ mesh C v := by
  change ((v.1:ZMod C.1),(v.2:ZMod C.2.1),((v.1+6*v.2:ℤ):ZMod C.2.2.1),
    ((v.1-6*v.2:ℤ):ZMod C.2.2.2)) = (0,0,0,0) ↔ _
  simp only [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,mesh]

lemma exists_least {C : Row} (hc : 0 < prod4 C) : ∃ v, least C v := by
  unfold prod4 at hc
  let _ : NeZero C.1 := ⟨by intro e;simp [e] at hc⟩
  let _ : NeZero C.2.1 := ⟨by intro e;simp [e] at hc⟩
  let _ : NeZero C.2.2.1 := ⟨by intro e;simp [e] at hc⟩
  let _ : NeZero C.2.2.2 := ⟨by intro e;simp [e] at hc⟩
  obtain ⟨v,he,hh,hd,hmin⟩ := finite_kernel_short (proj C)
  refine ⟨v,(proj_zero C v).mp he,hh,?_,fun w hw => hmin w ((proj_zero C w).mpr hw)⟩
  simp only [Fintype.card_prod,ZMod.card] at hd
  simpa only [prod4,htV,mul_assoc] using hd

lemma det_div {C : Row} (hs : Squarefree (prod4 C)) {v w : Vec} (hv : mesh C v) (hw : mesh C w) :
    (prod4 C:ℤ) ∣ v.1*w.2-v.2*w.1 := by
  let k := v.1*w.2-v.2*w.1
  have h1 : (C.1:ℤ) ∣ k := dvd_sub (dvd_mul_of_dvd_left hv.1 _) (dvd_mul_of_dvd_right hw.1 _)
  have h2 : (C.2.1:ℤ) ∣ k := dvd_sub (dvd_mul_of_dvd_right hw.2.1 _) (dvd_mul_of_dvd_left hv.2.1 _)
  have h3 : (C.2.2.1:ℤ) ∣ k := by
    rw [show k=(v.1+6*v.2)*w.2-v.2*(w.1+6*w.2) by dsimp [k];ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv.2.2.1 _) (dvd_mul_of_dvd_right hw.2.2.1 _)
  have h4 : (C.2.2.2:ℤ) ∣ k := by
    rw [show k=(v.1-6*v.2)*w.2-v.2*(w.1-6*w.2) by dsimp [k];ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv.2.2.2 _) (dvd_mul_of_dvd_right hw.2.2.2 _)
  unfold prod4 at hs ⊢
  have hs3 := hs.squarefree_of_dvd (dvd_mul_right _ _)
  have hs2 := hs3.squarefree_of_dvd (dvd_mul_right _ _)
  exact Int.natCast_dvd.mpr ((Nat.coprime_of_squarefree_mul hs).mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_of_squarefree_mul hs3).mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_of_squarefree_mul hs2).mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1)
        (Int.natCast_dvd.mp h2)) (Int.natCast_dvd.mp h3)) (Int.natCast_dvd.mp h4))

lemma natdist (a b : ℕ) : ((a:ℤ)-b).natAbs = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma separated {C : Row} {v : Vec} (hv : least C v) {z w : Pt}
    (hz : mesh C (vec z)) (hw : mesh C (vec w)) (hne : z ≠ w) :
    htV v ≤ max (Nat.dist z.1 w.1) (Nat.dist z.2 w.2) := by
  have he : mesh C (vec z-vec w) := by
    rw [← proj_zero,map_sub,(proj_zero C _).mpr hz,(proj_zero C _).mpr hw,sub_zero]
  have hn : vec z-vec w ≠ 0 := by
    intro h
    have t := sub_eq_zero.mp h
    simp [vec] at t
    exact hne (Prod.ext t.1 t.2)
  simpa only [htV,vec,Prod.fst_sub,Prod.snd_sub,natdist] using hv.2.2.2 _ he hn

end Heronian
end

/-! ## Nonidentity obstructions give nonzero polynomials of degree at most sixteen. -/

section
open Finset Polynomial
namespace Heronian

abbrev Mat := Row × Row × Row × Row
abbrev Eqn := Row × Mat

def matSet : Finset Mat := row4 ×ˢ row4 ×ˢ row4 ×ˢ row4

def candidates (T D : ℕ) : Finset Eqn :=
  tupleSet (baseSq (T*D^4)).divisors ×ˢ matSet

noncomputable def tmQ (p : Row) (k : ℕ) (x y : ℚ) :=
  (k:ℚ)*x^p.1*y^p.2.1*(x+6*y)^p.2.2.1*(x-6*y)^p.2.2.2

noncomputable def FnQ (t : Eqn) (x y : ℚ) :=
  tmQ t.2.1 t.1.1 x y + tmQ t.2.2.1 t.1.2.1 x y + tmQ t.2.2.2.1 t.1.2.2.1 x y -
    tmQ t.2.2.2.2 t.1.2.2.2 x y

lemma tmQ_weight (p : Row) (k : ℕ) (x y : ℤ) :
    tmQ p k (6*x) y = (((wt p k:ℤ)*val p x y:ℤ):ℚ) := by
  dsimp [tmQ,wt,val]
  push_cast
  rw [← mul_add,← mul_sub]
  simp only [mul_pow,pow_add]
  ring

lemma tmQ_nat (p : Row) (k a b : ℕ) (hab : 18*b < a) :
    tmQ p k a b = atom (forms a b) p k := by
  dsimp [forms,tmQ,atom]
  push_cast [show 6*b ≤ a by omega]
  rfl

lemma mat_mem {p q r s : Row} (hc : Col p q r s) : (p,q,r,s) ∈ matSet := by
  unfold Col at hc
  simp only [matSet,row4,tupleSet,mem_product,mem_range]
  omega

set_option maxRecDepth 6000 in
lemma cand_mem {p q r s : Row} {a b c d T D : ℕ} (ht : 0 < T) (hd : 0 < D)
    (hc : Col p q r s) (hm : a*b*c*d=(72*(T*D^4)^2)^2) :
    ((a,b,c,d),p,q,r,s) ∈ candidates T D := by
  have hdiv := div_parts (a,b,c,d)
  have h : prod4 (a,b,c,d)=baseSq (T*D^4) := hm
  have hh : baseSq (T*D^4) ≠ 0 := by unfold baseSq;positivity
  rw [h] at hdiv
  refine mem_product.mpr ⟨?_,mat_mem hc⟩
  simp only [tupleSet,mem_product,Nat.mem_divisors]
  exact ⟨⟨hdiv.1,hh⟩,⟨hdiv.2.1,hh⟩,⟨hdiv.2.2.1,hh⟩,⟨hdiv.2.2.2,hh⟩⟩

lemma obstruction {a b T D : ℕ} (ht : 0 < T) (hd : 0 < D) (hab : 18*b<a)
    (h : ¬Quiet (forms a b) (T*D^4)) :
    ∃ t ∈ candidates T D, (∃ x y, FnQ t x y ≠ 0) ∧ FnQ t a b=0 := by
  unfold Quiet Rel at h
  push Not at h
  obtain ⟨p,q,r,s,i,j,k,l,hc,hm,he,x,y,hneq⟩ := h
  refine ⟨((i,j,k,l),p,q,r,s),cand_mem ht hd hc hm,⟨6*x,y,?_⟩,?_⟩
  · simp only [FnQ,tmQ_weight,ne_eq,sub_eq_zero]
    exact_mod_cast hneq
  · simp only [FnQ,tmQ_nat _ _ _ _ hab,sub_eq_zero]
    exact_mod_cast he

noncomputable def lin (a r : ℚ) : Polynomial ℚ := C a + C r*X

lemma lin_deg (a r : ℚ) : (lin a r).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C];decide)
    ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])))

lemma eval_lin (a r x : ℚ) : (lin a r).eval x = a+r*x := by simp [lin]

lemma tmQ_poly (p : Row) (hp : p ∈ row4) (k : ℕ) (a b r s : ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ 16 ∧ ∀ t : ℚ, Q.eval t = tmQ p k (a+r*t) (b+s*t) := by
  let L₁ := lin a r
  let L₂ := lin b s
  let L₃ := lin (a+6*b) (r+6*s)
  let L₄ := lin (a-6*b) (r-6*s)
  refine ⟨C (k:ℚ)*L₁^p.1*L₂^p.2.1*L₃^p.2.2.1*L₄^p.2.2.2,?_,?_⟩
  · have hl (x u : ℚ) (n : ℕ) : ((lin x u)^n).natDegree ≤ n :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n (lin_deg x u))
    simp only [row4,tupleSet,mem_product,mem_range] at hp
    have hh := natDegree_mul_le (p := C (k:ℚ)*L₁^p.1*L₂^p.2.1*L₃^p.2.2.1) (q := L₄^p.2.2.2)
    apply hh.trans
    have a1 := natDegree_C_mul_le (k:ℚ) (L₁^p.1)
    have a2 := natDegree_mul_le (p := C (k:ℚ)*L₁^p.1) (q := L₂^p.2.1)
    have a3 := natDegree_mul_le (p := C (k:ℚ)*L₁^p.1*L₂^p.2.1) (q := L₃^p.2.2.1)
    have b1 : (L₁^p.1).natDegree ≤ p.1 := hl _ _ _
    have b2 : (L₂^p.2.1).natDegree ≤ p.2.1 := hl _ _ _
    have b3 : (L₃^p.2.2.1).natDegree ≤ p.2.2.1 := hl _ _ _
    have b4 : (L₄^p.2.2.2).natDegree ≤ p.2.2.2 := hl _ _ _
    omega
  · intro t
    simp only [L₁,L₂,L₃,L₄,tmQ,eval_mul,eval_C,eval_pow,eval_lin]
    rw [show a+6*b+(r+6*s)*t = a+r*t+6*(b+s*t) by ring,
        show a-6*b+(r-6*s)*t = a+r*t-6*(b+s*t) by ring]

set_option maxRecDepth 6000 in
lemma FnQ_poly {u : Eqn} (hu : u.2 ∈ matSet) (a b r s : ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ 16 ∧ ∀ t : ℚ, Q.eval t = FnQ u (a+r*t) (b+s*t) := by
  simp only [matSet,mem_product] at hu
  obtain ⟨A,hA,eA⟩ := tmQ_poly _ hu.1 u.1.1 a b r s
  obtain ⟨B,hB,eB⟩ := tmQ_poly _ hu.2.1 u.1.2.1 a b r s
  obtain ⟨C,hC,eC⟩ := tmQ_poly _ hu.2.2.1 u.1.2.2.1 a b r s
  obtain ⟨D,hD,eD⟩ := tmQ_poly _ hu.2.2.2 u.1.2.2.2 a b r s
  refine ⟨A+B+C-D,(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le hA hB)) hC)) hD),?_⟩
  intro t
  simp only [FnQ,eval_sub,eval_add,eA,eB,eC,eD]

end Heronian
end

/-! ## Uniform bounds for one fixed quadruple of cofactors. -/

section
open Finset
namespace Heronian

def tauBound (R : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ R^4000001 → n.divisors.card ≤ R

lemma tau_eventually : ∃ C : ℕ, ∀ R ≥ C, tauBound R := by
  obtain ⟨C,hC⟩ := weak_divisor_power_bound 4000002
  refine ⟨C,fun R hr n hn hu => ?_⟩
  apply (Nat.pow_le_pow_iff_left (show 4000002 ≠ 0 by decide)).mp
  exact (hC n hn).trans ((Nat.mul_le_mul hr hu).trans_eq (pow_succ' R 4000001).symm)

def okRow (R : ℕ) (C : Row) : Prop :=
  0 < prod4 C ∧ Squarefree (prod4 C) ∧ SmallParts R C ∧ prod4 C ≤ R^199950

def okPt (R : ℕ) (z : Pt) : Prop := z.1 ≤ R^100000 ∧ z.2 ≤ R^100000 ∧ 18*z.2<z.1

def hitRow (T : ℕ) (C : Row) (z : Pt) : Prop :=
  mesh C (vec z) ∧ ¬ Quiet (forms z.1 z.2) (T*prod4 C^4)

def hostile (R T : ℕ) (z : Pt) : Prop :=
  ∃ C : Row, okRow R C ∧ hitRow T C z

lemma countCover {α β : Type} (S : Finset α) (C : Finset β) (P : α → β → Prop)
    {h L : ℕ} (cover : ∀ a ∈ S, ∃ b ∈ C, P a b)
    (parts : ∀ b ∈ C, ∀ U : Finset α, U ⊆ S → (∀ a ∈ U, P a b) → U.card*h ≤ L) :
    S.card*h ≤ C.card*L := by
  classical
  let f : β → Finset α := fun b => S.filter fun a => P a b
  have hsub : S ⊆ C.biUnion f := by
    intro a ha
    obtain ⟨b,hb,hp⟩ := cover a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,hp⟩⟩
  have hsum := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ (∑ b ∈ C, (f b).card)*h := Nat.mul_le_mul_right h hsum
    _ ≤ ∑ _ ∈ C, L := by
      rw [sum_mul]
      exact sum_le_sum fun b hb => parts b hb (f b) (filter_subset _ _)
        (fun _ hc => (mem_filter.mp hc).2)
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma cand_count {T D R : ℕ} (ht : 0 < T) (hr : 1 ≤ R) (hb : baseSq T ≤ R)
    (hd : 0 < D) (hu : D ≤ R^199950) (htau : tauBound R) (hM : matSet.card ≤ R) :
    (candidates T D).card ≤ R^5 := by
  have hm : baseSq (T*D^4) ≤ R^4000001 := by
    calc
      baseSq (T*D^4) = baseSq T * D^16 := by unfold baseSq;ring
      _ ≤ R * (R^199950)^16 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hu _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_succ']
        exact Nat.pow_le_pow_right hr (by decide)
  have ht' := htau _ (by unfold baseSq;positivity) hm
  rw [candidates,card_product,tupleCard,pow_succ R 4]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left ht' _) hM

def PolyCost (K : ℕ) : Prop :=
  ∀ (S : Finset Pt) (v : Vec) (C : Row) (t : Eqn) (X : ℕ),
    least C v → htV v ≤ X → Squarefree (prod4 C) → t.2 ∈ matSet →
    (∀ z ∈ S, z.1 ≤ X ∧ z.2 ≤ X) → (∀ z ∈ S, mesh C (vec z)) →
    (∃ x y, FnQ t x y ≠ 0) → (∀ z ∈ S, FnQ t z.1 z.2 = 0) →
    S.card*htV v ≤ K*X

set_option maxRecDepth 6000 in
lemma poly_cost : ∃ K, PolyCost K := by
  obtain ⟨K,hK⟩ := lattice_polynomial_bound 16
  exact ⟨K,fun S v C t X hv hb hs hm hS hg hn hz =>
    hK S v (htV v) (prod4 C) X (FnQ t) rfl hv.2.1 hb hv.2.2.1 hS
      (fun _ h => det_div hs hv.1 (hg _ h))
      (fun _ h _ hw => separated hv (hg _ h) (hg _ hw)) hn (FnQ_poly hm) hz⟩

lemma least_ht {R : ℕ} {C : Row} {v : Vec} (hc : okRow R C) (hv : least C v) :
    htV v ≤ R^99975 := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  rw [← pow_mul]
  exact hv.2.2.1.trans hc.2.2.2

def Room (R T K : ℕ) : Prop :=
  100000 ≤ R ∧ 0 < T ∧ baseSq T ≤ R ∧ matSet.card ≤ R ∧ K ≤ R ∧ tauBound R ∧ PolyCost K

set_option maxRecDepth 6000 in
lemma row_count {T R K : ℕ} {C : Row} {v : Vec} {S : Finset Pt}
    (room : Room R T K) (hc : okRow R C) (hv : least C v)
    (hS : ∀ z ∈ S, okPt R z ∧ hitRow T C z) :
    S.card*htV v ≤ R^100006 := by
  classical
  obtain ⟨h0,ht,hb,hM,hK,htau,hpoly⟩ := room
  have hr : 1 ≤ R := by omega
  have hX : htV v ≤ R^100000 :=
    (least_ht hc hv).trans (Nat.pow_le_pow_right hr (by decide))
  have hcost : S.card*htV v ≤ (candidates T (prod4 C)).card * (K*R^100000) := by
    apply countCover S (candidates T (prod4 C))
      (fun z t => (∃ x y, FnQ t x y ≠ 0) ∧ FnQ t z.1 z.2 = 0)
    · exact fun z hz => obstruction ht hc.1 (hS z hz).1.2.2 (hS z hz).2.2
    intro t hmem U hsub hU
    by_cases hu : U.Nonempty
    · obtain ⟨z,hz⟩ := hu
      exact hpoly U v C t _ hv hX hc.2.1 (mem_product.mp hmem).2
        (fun x h => ⟨(hS _ (hsub h)).1.1,(hS _ (hsub h)).1.2.1⟩)
        (fun _ h => (hS _ (hsub h)).2.1) (hU _ hz).1 (fun _ h => (hU _ h).2)
    · simp [not_nonempty_iff_eq_empty.mp hu]
  calc
    _ ≤ _ := hcost
    _ ≤ R^5 * (R*R^100000) :=
      Nat.mul_le_mul (cand_count ht hr hb hc.1 hc.2.2.2 htau hM) (Nat.mul_le_mul_right _ hK)
    _ = _ := by rw [← pow_succ',← pow_add]

end Heronian
end

/-! ## For a fixed short vector, count all possible quadruples of cofactors. -/

section
open Finset
namespace Heronian

def options (R : ℕ) (x : ℤ) :=
  if x=0 then Icc 1 (R^99950) else x.natAbs.divisors

def possible (R : ℕ) (v : Vec) : Finset Row :=
  options R v.1 ×ˢ options R v.2 ×ˢ options R (v.1+6*v.2) ×ˢ options R (v.1-6*v.2)

def Clear (v : Vec) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1+6*v.2 ≠ 0 ∧ v.1-6*v.2 ≠ 0

lemma options_mem {R n : ℕ} {x : ℤ} (h : (n:ℤ) ∣ x) (hn : n ≠ 0) (hu : n ≤ R^99950) :
    n ∈ options R x := by
  unfold options
  split_ifs with hx
  · exact mem_Icc.mpr ⟨by omega,hu⟩
  · exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h,by omega⟩

lemma possible_mem {R : ℕ} {C : Row} {v : Vec} (hc : okRow R C) (hv : least C v) :
    C ∈ possible R v := by
  obtain ⟨h,_,⟨a,b,c,d⟩,_⟩ := hc
  unfold prod4 at h
  obtain ⟨va,vb,vc,vd⟩ := hv.1
  simp only [possible,mem_product]
  exact ⟨options_mem va (by intro e;simp [e] at h) a,
    options_mem vb (by intro e;simp [e] at h) b,options_mem vc (by intro e;simp [e] at h) c,
    options_mem vd (by intro e;simp [e] at h) d⟩

lemma possible_card {R : ℕ} {v : Vec} (hr : 100000 ≤ R) (ht : tauBound R)
    (hv : 0 < htV v) (hh : htV v ≤ R^99975) :
    ((Clear v → (possible R v).card ≤ R^4) ∧ (possible R v).card ≤ R^99953) := by
  have hr0 : 0 < R := by omega
  have up : 7*R^99975 ≤ R^4000001 := by
    calc
      _ ≤ R*R^99975 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right hr0 (by decide)
  unfold htV at hh hv
  have small (x : ℤ) (hx : x.natAbs ≤ 7*R^99975) (hx' : x ≠ 0) : (options R x).card ≤ R := by
    rw [options,if_neg hx']
    exact ht _ (by omega) (hx.trans up)
  have big (x : ℤ) (hx : x.natAbs ≤ 7*R^99975) : (options R x).card ≤ R^99950 := by
    by_cases h : x=0
    · rw [options,if_pos h,Nat.card_Icc];omega
    · exact (small x hx h).trans (Nat.le_self_pow (by decide) R)
  have h1 := small v.1 (by omega)
  have h2 := small v.2 (by omega)
  have h3 := small (v.1+6*v.2) (by omega)
  have h4 := small (v.1-6*v.2) (by omega)
  simp only [possible,card_product]
  have hfull (c : Clear v) :
      (options R v.1).card * ((options R v.2).card * ((options R (v.1+6*v.2)).card *
        (options R (v.1-6*v.2)).card)) ≤ R^4 := by
    have a := h1 c.1
    have b := h2 c.2.1
    have u := h3 c.2.2.1
    have d := h4 c.2.2.2
    rw [show R^4=R*(R*(R*R)) by ring]
    exact Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul u d))
  refine ⟨hfull,?_⟩
  by_cases hn : v.1 = 0
  · refine le_trans (Nat.mul_le_mul (big v.1 (by omega))
      (Nat.mul_le_mul (h2 (by omega)) (Nat.mul_le_mul (h3 (by omega)) (h4 (by omega))))) ?_
    rw [show R*(R*R)=R^3 by ring,← pow_add]
  by_cases hm : v.2 = 0
  · refine le_trans (Nat.mul_le_mul (h1 hn)
      (Nat.mul_le_mul (big v.2 (by omega)) (Nat.mul_le_mul (h3 (by omega)) (h4 (by omega))))) ?_
    rw [mul_left_comm,show R*(R*R)=R^3 by ring,← pow_add]
  by_cases hq : v.1+6*v.2=0
  · refine le_trans (Nat.mul_le_mul (h1 hn) (Nat.mul_le_mul (h2 hm)
      (Nat.mul_le_mul (big (v.1+6*v.2) (by omega)) (h4 (by omega))))) ?_
    rw [mul_left_comm R (R^99950),mul_left_comm R (R^99950),show R*(R*R)=R^3 by ring,← pow_add]
  refine le_trans (Nat.mul_le_mul (h1 hn) (Nat.mul_le_mul (h2 hm)
    (Nat.mul_le_mul (h3 hq) (big (v.1-6*v.2) (by omega))))) ?_
  rw [← pow_succ',← pow_succ',← pow_succ']

def byVec (R T : ℕ) (v : Vec) (z : Pt) : Prop :=
  ∃ C : Row, okRow R C ∧ least C v ∧ hitRow T C z

lemma vec_count {T R K : ℕ} {v : Vec} {S : Finset Pt} (room : Room R T K)
    (hv : 0 < htV v) (hh : htV v ≤ R^99975)
    (hS : ∀ z ∈ S, okPt R z ∧ byVec R T v z) :
    (Clear v → S.card*htV v ≤ R^100010) ∧ S.card*htV v ≤ R^199959 := by
  have hs : S.card*htV v ≤ (possible R v).card*R^100006 := by
    apply countCover S (possible R v)
      (fun z C => okRow R C ∧ least C v ∧ hitRow T C z)
    · intro z hz
      obtain ⟨C,hc,hv',he⟩ := (hS z hz).2
      exact ⟨C,possible_mem hc hv',hc,hv',he⟩
    intro C hC U hu hp
    by_cases hU : U.Nonempty
    · obtain ⟨z,hz⟩ := hU
      exact row_count room (hp _ hz).1 (hp _ hz).2.1 (fun w hw =>
        ⟨(hS _ (hu hw)).1,(hp _ hw).2.2⟩)
    · simp [not_nonempty_iff_eq_empty.mp hU]
  have c := possible_card room.1 room.2.2.2.2.2.1 hv hh
  constructor
  · intro h
    exact hs.trans ((Nat.mul_le_mul_right _ (c.1 h)).trans_eq (pow_add R 4 100006).symm)
  · exact hs.trans ((Nat.mul_le_mul_right _ c.2).trans_eq (pow_add R 99953 100006).symm)

end Heronian
end

/-! ## Bound the contribution from one height and separate the four exceptional directions. -/

section
open Finset Real
namespace Heronian

def normals : Finset Vec := {(1,0),(0,1),(1,6),(1,-6)}

lemma four_lines {h : ℕ} (hh : 0<h) (S : Finset Vec) (hs : ∀ v ∈ S, htV v=h)
    (hc : ∀ v ∈ S, ¬ Clear v) : S.card ≤ 16 := by
  have h : S.card*1 ≤ normals.card*4 := by
    apply countCover S normals (fun v u => u.1*v.1+u.2*v.2=0)
    · intro v hv
      have hm := hc v hv
      unfold Clear at hm
      by_cases h1 : v.1 = 0
      · exact ⟨(1,0),by simp [normals],by dsimp;omega⟩
      by_cases h2 : v.2 = 0
      · exact ⟨(0,1),by simp [normals],by dsimp;omega⟩
      by_cases h3 : v.1+6*v.2=0
      · exact ⟨(1,6),by simp [normals],by dsimp;omega⟩
      exact ⟨(1,-6),by simp [normals],by dsimp;omega⟩
    intro u hu U hsub hl
    rw [mul_one]
    have hon : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      simp only [normals,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> decide
    exact integer_square_line _ hh U (fun v hv => hs v (hsub hv)) _ _ hon hl
  rw [mul_one, show normals.card=4 by decide] at h;omega

lemma layer_count {T R K h : ℕ} (room : Room R T K) (hh : 0<h) (hu : h≤R^99975)
    (S : Finset Pt) (f : Pt → Vec) (hs : ∀ z ∈ S, htV (f z)=h)
    (hp : ∀ z ∈ S, okPt R z ∧ byVec R T (f z) z) :
    S.card*h ≤ 12*h*R^100010+16*R^199959 := by
  classical
  let V := S.image f
  let S₁ := S.filter fun z => Clear (f z)
  let S₂ := S.filter fun z => ¬ Clear (f z)
  have hsum : S₁.card+S₂.card=S.card := card_filter_add_card_filter_not _
  have hv : ∀ v ∈ V, htV v=h := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact hs z hz
  have hw : ∀ v ∈ S₂.image f, htV v=h := fun v h' => hv v (image_mono f (filter_subset _ _) h')
  have n1 : V.card ≤ 12*h := integer_square_shell _ hh V hv
  have n2 : (S₂.image f).card ≤ 16 := by
    apply four_lines hh _ hw
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hz).2
  have hbound (v : Vec) (hv : htV v=h) (U : Finset Pt) (hsub : U ⊆ S)
      (hf : ∀ z ∈ U, f z = v) :
      (Clear v → U.card*h ≤ R^100010) ∧ U.card*h ≤ R^199959 := by
    rw [← hv]
    apply vec_count room (by omega) (by omega)
    intro z hz; rw [← hf z hz]; exact hp _ (hsub hz)
  have part1 : S₁.card*h ≤ V.card*R^100010 := by
    apply countCover S₁ V (fun z v => f z=v)
    · exact fun z hz => ⟨_,mem_image_of_mem f (mem_filter.mp hz).1,rfl⟩
    intro v hv' U hu he
    by_cases hU : U.Nonempty
    · obtain ⟨z,hz⟩ := hU
      exact (hbound v (hv v hv') U (hu.trans (filter_subset _ _)) he).1
        ((he z hz) ▸ (mem_filter.mp (hu hz)).2)
    · simp [not_nonempty_iff_eq_empty.mp hU]
  have part2 : S₂.card*h ≤ (S₂.image f).card*R^199959 := by
    apply countCover S₂ (S₂.image f) (fun z v => f z=v)
    · exact fun z hz => ⟨_,mem_image_of_mem f hz,rfl⟩
    intro v hv' U hu he
    exact (hbound v (hw v hv') U (hu.trans (filter_subset _ _)) he).2
  rw [← hsum,add_mul]
  exact Nat.add_le_add (part1.trans (Nat.mul_le_mul_right _ n1))
    (part2.trans (Nat.mul_le_mul_right _ n2))

lemma harmonic_layer {R : ℕ} (hr : 100000 ≤ R) :
    (∑ h ∈ Icc 1 (R^99975), (h:ℝ)⁻¹) ≤ (R:ℝ)^2 := by
  have h := harmonic_le_one_add_log (R^99975)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,log_nat_pow] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  apply h.trans
  have hr' : 100000 ≤ (R:ℝ) := by exact_mod_cast hr
  have hl := log_le_sub_one_of_pos (show (0:ℝ)<R by linarith)
  norm_num
  nlinarith

end Heronian
end

/-! ## Sum the height bounds and remove all nonidentity obstructions. -/

section
open Finset Real
namespace Heronian

lemma divide_layer {n h R : ℕ} (hh : 0 < h)
    (hn : n*h ≤ 12*h*R^100010+16*R^199959) :
    (n:ℝ) ≤ 12*(R:ℝ)^100010 + 16*(R:ℝ)^199959*(h:ℝ)⁻¹ := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  apply (mul_le_mul_iff_left₀ hh').mp
  rw [add_mul,mul_assoc (16*(R:ℝ)^199959),inv_mul_cancel₀ hh'.ne',mul_one,
    mul_right_comm (12:ℝ) _ (h:ℝ)]
  exact_mod_cast hn

lemma absorb_layers {R n : ℕ} (hr : 100000 ≤ R)
    (hn : n ≤ (R:ℝ)^99975 * (12*(R:ℝ)^100010) + 16*(R:ℝ)^199959*(R:ℝ)^2) :
    1000*n ≤ (R^99999)^2 := by
  have hn' : n ≤ R^99975*(12*R^100010)+16*R^199959*R^2 := by exact_mod_cast hn
  have hr0 : 1 ≤ R := by omega
  rw [mul_left_comm,← pow_add,mul_assoc 16,← pow_add] at hn'
  change n ≤ 12*R^199985 + 16*R^199961 at hn'
  have lo : R^199961 ≤ R^199985 := Nat.pow_le_pow_right hr0 (by decide)
  calc
    1000*n ≤ 28000*R^199985 := by omega
    _ ≤ R*R^199985 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      rw [← pow_succ',← pow_mul]
      exact Nat.pow_le_pow_right hr0 (by decide)

lemma hostile_card {T R K : ℕ} (room : Room R T K) (S : Finset Pt)
    (hs : ∀ z ∈ S, okPt R z ∧ hostile R T z) :
    1000*S.card ≤ (R^99999)^2 := by
  classical
  have hw : ∀ z ∈ S, ∃ v : Vec, 0 < htV v ∧ htV v ≤ R^99975 ∧ byVec R T v z := by
    intro z hz
    obtain ⟨C,hc,hz'⟩ := (hs z hz).2
    obtain ⟨v,hv⟩ := exists_least hc.1
    exact ⟨v,hv.2.1,least_ht hc hv,C,hc,hv,hz'⟩
  choose! f hf hf' hfv using hw
  let H := Icc 1 (R^99975)
  let U : ℕ → Finset Pt := fun h => S.filter fun z => htV (f z)=h
  have hmem : ∀ z ∈ S, htV (f z) ∈ H := fun z hz => mem_Icc.mpr ⟨hf _ hz,hf' _ hz⟩
  have he : ∑ h ∈ H, ((U h).card:ℝ) = S.card := by
    simpa [U] using (sum_fiberwise_of_maps_to (g := fun z => htV (f z)) hmem (fun _ => (1:ℝ)))
  have hb (h : ℕ) (hh : h ∈ H) :
      ((U h).card:ℝ) ≤ 12*(R:ℝ)^100010+16*(R:ℝ)^199959*(h:ℝ)⁻¹ := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    exact divide_layer hl (layer_count room hl hu _ f (fun _ hz => (mem_filter.mp hz).2)
      (fun z hz => ⟨(hs z (mem_filter.mp hz).1).1,hfv z (mem_filter.mp hz).1⟩))
  have htot := sum_le_sum hb
  rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at htot
  have hH : H.card = R^99975 := by rw [show H=Icc 1 (R^99975) by rfl,Nat.card_Icc];omega
  rw [hH,Nat.cast_pow] at htot
  apply absorb_layers room.1
  exact htot.trans (add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_layer room.1)
    (show (0:ℝ) ≤ 16*(R:ℝ)^199959 by positivity)) _)

lemma sufficient_clean {R T K M r s Z : ℕ} (room : Room R T K)
    (hm : 0<M) (hr : r<M) (hs : s<M) (hM : 54*M≤R) (he : Z=R^99999)
    (S : Finset Pt) (hsub : S ⊆ box Z) (hcard : 999*Z^2 ≤ 1000*S.card) :
    ∃ U : Finset Pt, U ⊆ S ∧ 995*Z^2 ≤ 1000*U.card ∧
      ∀ z ∈ U, ¬hostile R T (sample M r s Z z) := by
  classical
  let f := sample M r s Z
  let W := S.filter fun z => hostile R T (f z)
  have hr0 : 0 < R := by omega
  have hz : 0 < Z := by rw [he];positivity
  have hu : 54*M*Z ≤ R^100000 := by rw [he];exact (Nat.mul_le_mul_right _ hM).trans_eq (pow_succ' R 99999).symm
  have hw : ∀ z ∈ W.image f, okPt R z ∧ hostile R T z := by
    intro z hz'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz'
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hb := sample_bounds hm hr hs hz (hsub hw)
    exact ⟨by dsimp [okPt,f,sample];omega,hw'⟩
  have he' := hostile_card room _ hw
  rw [card_image_of_injective _ (sample_inj hm),← he] at he'
  refine ⟨S \ W,sdiff_subset,?_,fun z h => ?_⟩
  · have hwsub : W ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset hwsub]
    omega
  · obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact fun h' => h2 (mem_filter.mpr ⟨h1,h'⟩)

end Heronian
end

/-! ## A squarefree sieve that avoids a sparse family of divisors. -/

section
/- Congruence classes avoiding fixed prime divisors. -/

/-- With b ≡ 1, choose a ≡ 1 at factors of k, and a ≡ 2k elsewhere.
    Thus the only multipliers to avoid in the latter case are 2 and 3. -/
theorem sparse_crt (k L K : ℕ) (hk : 0 < k) (hk6 : 6 ∣ k) (hL : 0 < L) :
    ∃ M r s : ℕ, 0 < M ∧ k ∣ M ∧ L ∣ M ∧ r < M ∧ s < M ∧
      (∀ p, p.Prime → p ≤ K → p ∣ M) ∧
      (∀ a b : ℕ, a % M = r → b % M = s → k*b ≤ a →
        Nat.Coprime (a*b*(a+k*b)*(a-k*b)) M) := by
  let M := k * L * K.factorial
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hk hL) (Nat.factorial_pos _)
  have hkM : k ∣ M := (Nat.dvd_mul_right k L).trans (Nat.dvd_mul_right _ _)
  have hLM : L ∣ M := (Nat.dvd_mul_left L k).trans (Nat.dvd_mul_right _ _)
  have h1M : 1 < M := lt_of_lt_of_le (by decide : 1 < 6)
    (Nat.le_of_dvd hM (hk6.trans hkM))
  let f := fun p : ℕ => if p ∣ k then 1 else 2*k
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset f id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)
  refine ⟨M, r % M, 1, hM, hkM, hLM, Nat.mod_lt _ hM, h1M, ?_, ?_⟩
  · intro p hp hpK
    exact (Nat.dvd_factorial hp.pos hpK).trans (Nat.dvd_mul_left _ _)
  intro a b ha hb hle
  apply Nat.coprime_of_dvd
  intro p hp hpq hpM
  have ha' : a ≡ f p [MOD p] :=
    (Nat.ModEq.of_dvd hpM (show a ≡ r [MOD M] from ha)).trans
      (hr p (Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne'⟩))
  have hb' : b ≡ 1 [MOD p] :=
    Nat.ModEq.of_dvd hpM (show b ≡ 1 [MOD M] from hb.trans (Nat.mod_eq_of_lt h1M).symm)
  have avoid {u v : ℕ} (he : u ≡ v [MOD p]) (hv : ¬p ∣ v) : ¬p ∣ u :=
    fun hu => hv ((he.dvd_iff (dvd_refl p)).mp hu)
  have hnb := avoid hb' hp.not_dvd_one
  simp only [hp.dvd_mul] at hpq
  by_cases hpk : p ∣ k
  · simp only [f, if_pos hpk] at ha'
    have hz : k*b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpk _)
    have hplus : a+k*b ≡ 1 [MOD p] := by simpa only [Nat.add_zero] using ha'.add hz
    have hminus : a-k*b ≡ 1 [MOD p] := by
      apply hz.add_right_cancel
      rw [Nat.sub_add_cancel hle, Nat.add_zero]
      exact ha'
    exact hpq.elim (fun h => h.elim (fun h' => h'.elim (avoid ha' hp.not_dvd_one) hnb)
      (avoid hplus hp.not_dvd_one)) (avoid hminus hp.not_dvd_one)
  · simp only [f, if_neg hpk] at ha'
    have h2 : ¬ p ∣ 2 := fun h => hpk (h.trans ((by decide : 2 ∣ 6).trans hk6))
    have h3 : ¬ p ∣ 3 := fun h => hpk (h.trans ((by decide : 3 ∣ 6).trans hk6))
    have h2k : ¬ p ∣ 2*k := fun h => (hp.dvd_mul.mp h).elim h2 hpk
    have h3k : ¬ p ∣ 3*k := fun h => (hp.dvd_mul.mp h).elim h3 hpk
    have he : k*b ≡ k [MOD p] := by simpa only [mul_one] using hb'.mul_left k
    have hplus : a+k*b ≡ 3*k [MOD p] := by
      rw [show 3*k = 2*k+k by ring]
      exact ha'.add he
    have hminus : a-k*b ≡ k [MOD p] := by
      apply he.add_right_cancel
      rw [Nat.sub_add_cancel hle, ← two_mul]
      exact ha'
    exact hpq.elim (fun h => h.elim (fun h' => h'.elim (avoid ha' h2k) hnb)
      (avoid hplus h3k)) (avoid hminus hpk)

/- A packing bound for primitive points whose pairwise determinants are multiples of n. -/

namespace SlopeBox

/-- Project the pair (x,y) to x/(x+y), subdividing [0,1] in steps of n/C. -/
def cell (C n x y : ℕ) : ℕ := (C*x) / ((x+y)*n)

lemma cell_bound (C n x y : ℕ) : cell C n x y ≤ C / n := by
  rw [cell, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (Nat.div_le_of_le_mul (by rw [Nat.mul_comm];gcongr;omega))

lemma close {C n x y u v : ℕ} (hn : 0 < n) (hx : 0 < x) (hu : 0 < u)
    (hpos : 0 < C) (hC : (x+y)*(u+v) ≤ C) (h : cell C n x y = cell C n u v) :
    x*v < u*y + n := by
  have hd : 0 < (x+y)*n := by positivity
  have he : 0 < u+v := by positivity
  have h₁ : C*x < (cell C n u v + 1) * ((x+y)*n) := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    rw [← h]
    exact Nat.lt_succ_self _
  have h₂ : cell C n u v * ((u+v)*n) ≤ C*u := Nat.div_mul_le_self _ _
  have h₃ : C * (x*(u+v)) < C * (u*(x+y) + n) := by
    calc
      C * (x*(u+v)) = (C*x)*(u+v) := by ring
      _ < ((cell C n u v + 1) * ((x+y)*n)) * (u+v) := Nat.mul_lt_mul_of_pos_right h₁ he
      _ = (cell C n u v * ((u+v)*n))*(x+y) + (x+y)*(u+v)*n := by ring
      _ ≤ (C*u)*(x+y) + C*n :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h₂) (Nat.mul_le_mul_right _ hC)
      _ = C * (u*(x+y) + n) := by ring
  have h₄ := (Nat.mul_lt_mul_left hpos).mp h₃
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm u x] at h₄
  omega

lemma same_slope {x y u v n : ℕ} (h₁ : x*v < u*y+n) (h₂ : u*y < x*v+n)
    (hd : (n : ℤ) ∣ (x : ℤ)*v - (u : ℤ)*y) : x*v = u*y := by
  have h₁' : (x : ℤ)*v < (u : ℤ)*y+n := by exact_mod_cast h₁
  have h₂' : (u : ℤ)*y < (x : ℤ)*v+n := by exact_mod_cast h₂
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact_mod_cast sub_eq_zero.mp he

lemma primitive_unique {x y u v : ℕ} (hx : 0 < x) (hxy : x.Coprime y)
    (huv : u.Coprime v) (he : x*v = u*y) : x = u ∧ y = v := by
  have hxu : x ∣ u := hxy.dvd_of_dvd_mul_right (by rw [← he];exact dvd_mul_right _ _)
  have hux : u ∣ x := huv.dvd_of_dvd_mul_right (by rw [he];exact dvd_mul_right _ _)
  have ht := Nat.dvd_antisymm hxu hux
  rw [← ht] at he
  exact ⟨ht,(Nat.eq_of_mul_eq_mul_left hx he).symm⟩

end SlopeBox

theorem slope_box_bound (S : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → ℕ) (n R : ℕ)
    (hn : 0 < n) (hR : 0 < R)
    (hs : ∀ z ∈ S, 0 < a z ∧ 0 < b z ∧ a z ≤ R ∧ b z ≤ R ∧ Nat.Coprime (a z) (b z))
    (hinj : ∀ z ∈ S, ∀ w ∈ S, a z = a w → b z = b w → z = w)
    (hdet : ∀ z ∈ S, ∀ w ∈ S, (n : ℤ) ∣ (a z : ℤ) * b w - (a w : ℤ) * b z) :
    S.card * n ≤ 4*R^2 + n := by
  let C := 4*R^2
  let index := fun z => SlopeBox.cell C n (a z) (b z)
  have near (z) (hz : z ∈ S) (w) (hw : w ∈ S) (he : index z = index w) :
      a z * b w < a w * b z + n := by
    apply SlopeBox.close hn (hs z hz).1 (hs w hw).1 (show 0 < C by unfold C; positivity) _ he
    calc
      _ ≤ (R+R)*(R+R) :=
        Nat.mul_le_mul (Nat.add_le_add (hs z hz).2.2.1 (hs z hz).2.2.2.1)
          (Nat.add_le_add (hs w hw).2.2.1 (hs w hw).2.2.2.1)
      _ = C := by unfold C;ring
  have hc : S.card ≤ (Finset.range (C / n + 1)).card := by
    refine Finset.card_le_card_of_injOn index (fun z _ => ?_) ?_
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (SlopeBox.cell_bound ..))
    · intro z hz w hw hzw
      have hd := SlopeBox.same_slope (near z hz w hw hzw) (near w hw z hz hzw.symm)
        (hdet z hz w hw)
      obtain ⟨ha,hb⟩ := SlopeBox.primitive_unique (hs z hz).1 (hs z hz).2.2.2.2
        (hs w hw).2.2.2.2 hd
      exact hinj z hz w hw ha hb
  rw [Finset.card_range] at hc
  calc
    _ ≤ (C/n + 1)*n := Nat.mul_le_mul_right _ hc
    _ = C/n*n + n := by ring
    _ ≤ C+n := Nat.add_le_add_right (Nat.div_mul_le_self C n) _

/- Count one residue for the second coordinate, then one residue for the first. -/

theorem ordered_box_count (S : Finset (ℕ × ℕ)) (d e Z : ℕ)
    (hd : 0 < d) (he : 0 < e) (hdZ : d ≤ Z) (heZ : e ≤ Z)
    (hz : S ⊆ (Finset.range Z ×ˢ Finset.range Z))
    (h₁ : ∀ z ∈ S, ∀ w ∈ S, z.2 % e = w.2 % e)
    (h₂ : ∀ z ∈ S, ∀ w ∈ S, z.2 = w.2 → z.1 % d = w.1 % d) :
    S.card * (d*e) ≤ 4*Z^2 := by
  let key (z : ℕ × ℕ) := (z.1 / d, z.2 / e)
  have hc : S.card ≤ (Finset.range (Z / d + 1) ×ˢ Finset.range (Z / e + 1)).card := by
    refine Finset.card_le_card_of_injOn key ?_ ?_
    · intro z hzs
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hz hzs)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hx).le)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hy).le))⟩
    · intro z hzs w hws heq
      have hf : z.1 / d = w.1 / d := congrArg Prod.fst heq
      have hs : z.2 / e = w.2 / e := congrArg Prod.snd heq
      have hy : z.2 = w.2 := by
        calc
          z.2 = z.2 % e + e * (z.2 / e) := (Nat.mod_add_div ..).symm
          _ = w.2 % e + e * (w.2 / e) := by rw [h₁ z hzs w hws, hs]
          _ = w.2 := Nat.mod_add_div ..
      refine Prod.ext ?_ hy
      calc
        z.1 = z.1 % d + d * (z.1 / d) := (Nat.mod_add_div ..).symm
        _ = w.1 % d + d * (w.1 / d) := by rw [h₂ z hzs w hws hy, hf]
        _ = w.1 := Nat.mod_add_div ..
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  have hb (m : ℕ) (hm : 0 < m) (hmZ : m ≤ Z) : (Z / m + 1) * m ≤ 2 * Z := by
    have hq := (Nat.le_div_iff_mul_le hm).mp (le_refl (Z / m))
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ (Z / d + 1) * (Z / e + 1) * (d * e) := Nat.mul_le_mul_right _ hc
    _ = ((Z / d + 1) * d) * ((Z / e + 1) * e) := by ring
    _ ≤ (2 * Z) * (2 * Z) := Nat.mul_le_mul (hb d hd hdZ) (hb e he heZ)
    _ = 4 * Z ^ 2 := by ring

/- A union bound using a summable weight on the set of forbidden indices. -/

/-- Remove points admitting any forbidden index above K, charging each removed
point to one such index. No finiteness assumption on the set of indices. -/
theorem sift_card {α : Type} (V : Finset α) (P : ℕ → Prop) (f : ℕ → ℝ)
    (bad : α → ℕ → Prop) (K X C : ℕ)
    (hsmall : ∀ T : Finset ℕ, (∀ n ∈ T, K < n ∧ P n) →
      ∑ n ∈ T, f n < 1 / ((C:ℝ)*10000))
    (hbad : ∀ n, K < n → P n → ∀ U : Finset α, U ⊆ V →
      (∀ z ∈ U, bad z n) → (U.card:ℝ) ≤ C * X * f n) :
    ∃ S : Finset α, S ⊆ V ∧ 10000 * (V.card - S.card) ≤ X ∧
      ∀ z ∈ S, ∀ n, K < n → P n → ¬ bad z n := by
  classical
  let removed := fun z : α => ∃ n, (K < n ∧ P n) ∧ bad z n
  let R := V.filter removed
  let S := V.filter (fun z => ¬ removed z)
  have parts : R.card + S.card = V.card := Finset.card_filter_add_card_filter_not removed
  have pick : ∀ z : α, z ∈ R → ∃ n, (K < n ∧ P n) ∧ bad z n :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  choose! g hg using pick
  let T := R.image g
  have hT : ∀ n ∈ T, K < n ∧ P n := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact (hg z hz).1
  let group := fun n => R.filter fun z => g z = n
  have cover : R.card = ∑ n ∈ T, (group n).card := by
    exact Finset.card_eq_sum_card_fiberwise (f:=g) (fun z hz => Finset.mem_image_of_mem g hz)
  have bound : (R.card : ℝ) ≤ (C:ℝ) * X * ∑ n ∈ T, f n := by
    rw [cover,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    apply hbad n (hT n hn).1 (hT n hn).2
    · exact fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    · intro z hz
      obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
      rw [← he]
      exact (hg z hz').2
  have weight : ((C:ℝ)*10000) * ∑ n ∈ T, f n ≤ 1 := by
    have hC : C ≠ 0 := by
      intro h
      have h0 := hsmall ∅ (by simp)
      simp [h] at h0
    have hc : 0 < (C:ℝ) * 10000 := by positivity
    exact ((lt_div_iff₀' hc).mp (hsmall T hT)).le
  refine ⟨S,Finset.filter_subset _ _,?_,?_⟩
  · rw [← parts, Nat.add_sub_cancel]
    have h : 10000 * (R.card:ℝ) ≤ X := by
      calc
        _ ≤ 10000 * ((C:ℝ)*X * ∑ n ∈ T, f n) :=
          mul_le_mul_of_nonneg_left bound (by norm_num)
        _ = (X:ℝ) * (((C:ℝ)*10000) * ∑ n ∈ T, f n) := by ring
        _ ≤ (X:ℝ) * 1 := mul_le_mul_of_nonneg_left weight (by positivity)
        _ = _ := mul_one _
    exact_mod_cast h
  · intro z hz n hn hp hb
    exact (Finset.mem_filter.mp hz).2 ⟨n,⟨hn,hp⟩,hb⟩

/- Positive integer linear forms on the box and the pairwise coprimality argument. -/

namespace SparseBox228

abbrev Point := ℕ × ℕ

structure Grid where
  k : ℕ
  M : ℕ
  r : ℕ
  s : ℕ
  Z : ℕ
  hp : 0 < M
  hk : k ∣ M
  h2 : 2 ∣ M
  hr : r < M
  hs : s < M
  hz : 0 < Z
  hcop : ∀ a b : ℕ, a % M = r → b % M = s → k*b ≤ a →
    Nat.Coprime (a*b*(a+k*b)*(a-k*b)) M

namespace Grid

variable (g : Grid)

def rect := Finset.range g.Z ×ˢ Finset.range g.Z
def A (z : Point) := (4*g.k+16)*g.M*g.Z + g.r + g.M*z.1
def B (z : Point) := g.M*g.Z + g.s + g.M*z.2
def D (z : Point) := g.A z - g.k*g.B z
def U (z : Point) := g.A z + g.k*g.B z
def Q (z : Point) := g.A z*g.B z*g.U z*g.D z
def C := (6*g.k + 20)*g.M
def R := g.C*g.Z

lemma rpos : 0 < g.R := by
  unfold R C
  have := g.hp
  have := g.hz
  positivity

lemma digits {z : Point} (hz : z ∈ g.rect) : z.1 < g.Z ∧ z.2 < g.Z := by
  simpa [rect] using hz

lemma span {x t : ℕ} (hx : x < g.Z) (ht : t < g.M) : t + g.M*x < g.M*g.Z := by
  calc
    _ < g.M*x + g.M := by omega
    _ = g.M*(x+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left g.M hx

lemma limits {z : Point} (hz : z ∈ g.rect) :
    0 < g.A z ∧ 0 < g.B z ∧ g.k*g.B z < g.A z ∧
    g.A z ≤ g.R ∧ g.B z ≤ g.R ∧ g.U z ≤ g.R ∧ g.D z ≤ g.R := by
  obtain ⟨h₁,h₂⟩ := g.digits hz
  have a := g.span h₁ g.hr
  have b := g.span h₂ g.hs
  have h : 0 < g.M * g.Z := Nat.mul_pos g.hp g.hz
  have bv : g.B z < 2*(g.M*g.Z) := by unfold B; omega
  have kb := Nat.mul_le_mul_left g.k bv.le
  have ka : g.k*g.B z < g.A z := by unfold A; nlinarith
  have au : g.U z ≤ g.R := by unfold U A R C; nlinarith
  have bu : g.B z ≤ g.R := by unfold R C; nlinarith
  unfold U at au
  have bp : 0 < g.B z := by unfold B; omega
  unfold D U
  omega

lemma cop {z : Point} (hz : z ∈ g.rect) : (g.Q z).Coprime g.M := by
  apply g.hcop (g.A z) (g.B z)
  · rw [A, Nat.add_mul_mod_self_left, mul_right_comm, mul_comm _ g.M, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt g.hr]
  · rw [B, Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt g.hs]
  · exact (g.limits hz).2.2.1.le

lemma clean {z : Point} (hz : z ∈ g.rect) (hab : (g.A z).Coprime (g.B z)) :
    (g.A z).Coprime (g.U z) ∧ (g.A z).Coprime (g.D z) ∧
    (g.B z).Coprime (g.U z) ∧ (g.B z).Coprime (g.D z) ∧
    (g.U z).Coprime (g.D z) := by
  have h := g.cop hz
  simp only [Q, Nat.coprime_mul_iff_left] at h
  have ka := (g.limits hz).2.2.1.le
  have h₀ := h.1.1.1.of_dvd_right g.hk
  have h₁ := h₀.mul_right hab
  have h₂ : (g.B z).Coprime (g.D z) := by
    have ht := Nat.coprime_add_mul_right_right (g.B z) (g.D z) g.k
    rw [D, Nat.sub_add_cancel ka] at ht
    exact ht.mp hab.symm
  refine ⟨Nat.coprime_self_add_right.mpr h₁, (Nat.coprime_self_sub_right ka).mpr h₁,
    (Nat.coprime_add_mul_right_right _ _ _).mpr hab.symm, h₂, ?_⟩
  have he : g.U z = 2 * (g.k * g.B z) + g.D z := by unfold U D; omega
  rw [he, Nat.coprime_add_self_left]
  exact (h.2.symm.of_dvd_left g.h2).mul_left ((h.2.symm.of_dvd_left g.hk).mul_left h₂)

lemma sq {z : Point} (hz : z ∈ g.rect) (hab : (g.A z).Coprime (g.B z))
    (ha : Squarefree (g.A z)) (hb : Squarefree (g.B z))
    (hu : Squarefree (g.U z)) (hd : Squarefree (g.D z)) : Squarefree (g.Q z) := by
  obtain ⟨au,ad,bu,bd,ud⟩ := g.clean hz hab
  exact (Nat.squarefree_mul ((ad.mul_left bd).mul_left ud)).mpr
    ⟨(Nat.squarefree_mul (au.mul_left bu)).mpr ⟨(Nat.squarefree_mul hab).mpr ⟨ha,hb⟩,hu⟩,hd⟩

lemma same {M u x y d : ℕ} (h : d.Coprime M)
    (he : u + M*x ≡ u + M*y [MOD d]) : x % d = y % d :=
  Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' u he)

lemma inject {z w : Point} (ha : g.A z = g.A w) (hb : g.B z = g.B w) : z = w := by
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left g.hp (Nat.add_left_cancel ha))
    (Nat.eq_of_mul_eq_mul_left g.hp (Nat.add_left_cancel hb))

end Grid
end SparseBox228

/- Split n into four factors according to the form they divide. Inside a fixed split, recover a pair of residue conditions and the determinant divisibility. -/

namespace SparseBox228.Grid

variable (g : Grid)
abbrev Bucket := ((ℕ × ℕ) × ℕ) × ℕ
def per (t : Bucket) := t.1.1.1*t.1.1.2*t.1.2
def fits (t : Bucket) (z : Point) :=
  t.1.1.1 ∣ g.A z ∧ t.1.1.2 ∣ g.U z ∧ t.1.2 ∣ g.D z ∧ t.2 ∣ g.B z
def buckets (n : ℕ) :=
  ((n.divisors ×ˢ n.divisors) ×ˢ n.divisors) ×ˢ n.divisors
lemma buckets_card (n : ℕ) : (buckets n).card = n.divisors.card ^ 4 := by
  simp only [buckets, Finset.card_product]
  ring

lemma allocate {n : ℕ} (hn : 0 < n) {z : Point} (hnz : n ∣ g.Q z) :
    ∃ t ∈ buckets n, per t*t.2 = n ∧ g.fits t z := by
  rw [Q, show g.A z*g.B z*g.U z*g.D z = g.A z*g.U z*g.D z*g.B z by ring] at hnz
  obtain ⟨v,b,hv,hb,rfl⟩ := Nat.dvd_mul.mp hnz
  obtain ⟨u,d,hu,hd,rfl⟩ := Nat.dvd_mul.mp hv
  obtain ⟨a,c,ha,hc,rfl⟩ := Nat.dvd_mul.mp hu
  refine ⟨(((a,c),d),b), ?_, rfl, ha,hc,hd,hb⟩
  simp only [buckets, Finset.mem_product, Nat.mem_divisors]
  have h0 := hn.ne'
  exact ⟨⟨⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,h0⟩,
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,h0⟩⟩,
    ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,h0⟩⟩, dvd_mul_left _ _,h0⟩

lemma factors {t : Bucket} {z : Point} (hz : z ∈ g.rect)
    (hab : (g.A z).Coprime (g.B z)) (h : g.fits t z) :
    (t.1.1.1).Coprime (t.1.1.2) ∧ (t.1.1.1*t.1.1.2).Coprime (t.1.2) ∧
    (per t).Coprime t.2 ∧ (per t*t.2).Coprime g.M := by
  obtain ⟨au,ad,bu,bd,ud⟩ := g.clean hz hab
  obtain ⟨ha,hu,hd,hb⟩ := h
  refine ⟨au.of_dvd ha hu, (ad.mul_left ud).of_dvd (mul_dvd_mul ha hu) hd,
    ((hab.mul_left bu.symm).mul_left bd.symm).of_dvd (mul_dvd_mul (mul_dvd_mul ha hu) hd) hb,
    (g.cop hz).of_dvd_left ?_⟩
  unfold per Q
  rw [show g.A z*g.B z*g.U z*g.D z = g.A z*g.U z*g.D z*g.B z by ring]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hu) hd) hb

lemma same_mod {d x y : ℕ} (hx : d ∣ x) (hy : d ∣ y) : x ≡ y [MOD d] :=
  (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm

lemma one_residue {t : Bucket} {z w : Point} (hz : z ∈ g.rect) (hw : w ∈ g.rect)
    (hab : (g.A z).Coprime (g.B z)) (hx : g.fits t z) (hy : g.fits t w) :
    z.2 % t.2 = w.2 % t.2 ∧ (z.2 = w.2 → z.1 % per t = w.1 % per t) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := g.factors hz hab hx
  obtain ⟨a,u,d,b⟩ := hx
  obtain ⟨a',u',d',b'⟩ := hy
  refine ⟨Grid.same (h₃.of_dvd_left (dvd_mul_left _ _)) (same_mod b b'), fun he => ?_⟩
  have hB : g.B z = g.B w := by simp [B,he]
  have huv := same_mod u u'
  have hdv := same_mod d d'
  unfold U at huv
  unfold D at hdv
  have hU : g.A z ≡ g.A w [MOD t.1.1.2] := by
    rw [hB] at huv
    exact Nat.ModEq.add_right_cancel' _ huv
  have hD : g.A z ≡ g.A w [MOD t.1.2] := by
    have h := hdv.add (show g.k*g.B z ≡ g.k*g.B w [MOD t.1.2] by rw [hB])
    rwa [Nat.sub_add_cancel (g.limits hz).2.2.1.le, Nat.sub_add_cancel (g.limits hw).2.2.1.le] at h
  have ha := (Nat.modEq_and_modEq_iff_modEq_mul h₁).mp ⟨same_mod a a', hU⟩
  exact Grid.same (h₃.of_dvd_left (dvd_mul_right _ _))
    ((Nat.modEq_and_modEq_iff_modEq_mul h₂).mp ⟨ha,hD⟩)

lemma determinant {t : Bucket} {z w : Point} (hz : z ∈ g.rect) (hw : w ∈ g.rect)
    (hab : (g.A z).Coprime (g.B z)) (hx : g.fits t z) (hy : g.fits t w) :
    ((per t*t.2 : ℕ) : ℤ) ∣ (g.A z : ℤ) * g.B w - (g.A w : ℤ) * g.B z := by
  obtain ⟨h₁,h₂,h₃,_⟩ := g.factors hz hab hx
  obtain ⟨a,u,d,b⟩ := hx
  obtain ⟨a',u',d',b'⟩ := hy
  have hA := same_mod (dvd_mul_of_dvd_left a (g.B w)) (dvd_mul_of_dvd_left a' (g.B z))
  have hB := same_mod (dvd_mul_of_dvd_right b' (g.A z)) (dvd_mul_of_dvd_right b (g.A w))
  have hU : g.A z*g.B w ≡ g.A w*g.B z [MOD t.1.1.2] := by
    have h := same_mod (dvd_mul_of_dvd_left u (g.B w)) (dvd_mul_of_dvd_left u' (g.B z))
    unfold U at h
    rw [add_mul, add_mul, mul_right_comm g.k (g.B z)] at h
    exact Nat.ModEq.add_right_cancel' _ h
  have hD : g.A z*g.B w ≡ g.A w*g.B z [MOD t.1.2] := by
    have h := same_mod (dvd_mul_of_dvd_left d (g.B w)) (dvd_mul_of_dvd_left d' (g.B z))
    have m := h.add (show g.k*g.B z*g.B w ≡ g.k*g.B w*g.B z [MOD t.1.2] by
      rw [mul_right_comm g.k (g.B z)])
    unfold D at m
    rwa [← add_mul, ← add_mul, Nat.sub_add_cancel (g.limits hz).2.2.1.le,
      Nat.sub_add_cancel (g.limits hw).2.2.1.le] at m
  have ha := (Nat.modEq_and_modEq_iff_modEq_mul h₁).mp ⟨hA,hU⟩
  have hd := (Nat.modEq_and_modEq_iff_modEq_mul h₂).mp ⟨ha,hD⟩
  have hd' := ((Nat.modEq_and_modEq_iff_modEq_mul h₃).mp ⟨hd,hB⟩).symm.dvd
  simpa only [Nat.cast_mul] using hd'

end SparseBox228.Grid

/- Use ordered residues for small moduli and slope spacing for large moduli. -/

namespace SparseBox228
def Ordered : Prop :=
  ∀ (S : Finset (ℕ × ℕ)) (d e Z : ℕ), 0 < d → 0 < e → d ≤ Z → e ≤ Z →
    S ⊆ (Finset.range Z ×ˢ Finset.range Z) →
    (∀ z ∈ S, ∀ w ∈ S, z.2 % e = w.2 % e) →
    (∀ z ∈ S, ∀ w ∈ S, z.2 = w.2 → z.1 % d = w.1 % d) →
    S.card * (d*e) ≤ 4*Z^2

def allowance (C : ℕ) := 4*(C+1)^2 + 1

namespace Grid
variable (g : Grid)
lemma common_count (ord : Ordered) (S : Finset Point) (hS : S ⊆ g.rect)
    (p : ℕ) (hp : 0 < p) (h : ∀ z ∈ S, p ∣ g.A z ∧ p ∣ g.B z)
    (T : ℕ) (hT : (p ≤ g.Z ∧ T = 4) ∨ T = allowance g.C) :
    S.card * p^2 ≤ T * g.Z^2 := by
  rcases S.eq_empty_or_nonempty with e|⟨v,hv⟩
  · simp [e]
  rw [pow_two p]
  rcases hT with ⟨hz,rfl⟩|rfl
  · have hm := (g.cop (hS hv)).of_dvd_left (show p ∣ g.Q v from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h v hv).1 _) _) _)
    apply ord S p p g.Z hp hp hz hz hS
    · intro z hz' w hw
      exact Grid.same hm (same_mod (h z hz').2 (h w hw).2)
    · intro z hz' w hw _
      exact Grid.same hm (same_mod (h z hz').1 (h w hw).1)
  · let f : Point → Point := fun z => (g.A z, g.B z)
    let U := S.image f
    have hi : Set.InjOn f ↑S := by
      intro z _ w _ e
      exact g.inject (congrArg Prod.fst e) (congrArg Prod.snd e)
    have he : U.card = S.card := Finset.card_image_of_injOn hi
    have hr : p ≤ g.R + 1 :=
      (Nat.le_of_dvd (g.limits (hS hv)).1 (h v hv).1).trans
        ((g.limits (hS hv)).2.2.2.1.trans (Nat.le_succ _))
    have hb : U ⊆ Finset.range (g.R+1) ×ˢ Finset.range (g.R+1) := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      have hg := g.limits (hS hz)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hg.2.2.2.1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hg.2.2.2.2.1)⟩
    have hu : ∀ u ∈ U, p ∣ u.1 ∧ p ∣ u.2 := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      exact h z hz
    rw [← he]
    refine (ord U p p (g.R+1) hp hp hr hr hb
      (fun z hz w hw => same_mod (hu z hz).2 (hu w hw).2)
      (fun z hz w hw _ => same_mod (hu z hz).1 (hu w hw).1)).trans ?_
    have hrz : g.R+1 ≤ (g.C+1)*g.Z := by unfold R; rw [add_mul, one_mul]; exact Nat.add_le_add_left g.hz _
    calc
      _ ≤ 4*((g.C+1)*g.Z)^2 := by gcongr
      _ ≤ allowance g.C * g.Z^2 := by unfold allowance; rw [mul_pow]; nlinarith

lemma fixed_count (ord : Ordered) (S : Finset Point) (hS : S ⊆ g.rect)
    (hab : ∀ z ∈ S, (g.A z).Coprime (g.B z))
    (n : ℕ) (hn : 0 < n) (hnz : n ≤ g.Z^2) (t : Bucket) (ht : per t*t.2 = n)
    (hs : ∀ z ∈ S, g.fits t z) (T : ℕ) (hT : (n ≤ g.Z ∧ T = 4) ∨ T = allowance g.C) :
    S.card * n ≤ T * g.Z^2 := by
  rcases hT with ⟨hz,rfl⟩|rfl
  · rw [← ht] at hn hz ⊢
    have he := Nat.pos_of_mul_pos_left hn
    have hd := Nat.pos_of_mul_pos_right hn
    apply ord S (per t) t.2 g.Z hd he
      ((Nat.le_mul_of_pos_right _ he).trans hz) ((Nat.le_mul_of_pos_left _ hd).trans hz) hS
    · intro z hz' w hw
      exact (g.one_residue (hS hz') (hS hw) (hab z hz') (hs z hz') (hs w hw)).1
    · intro z hz' w hw
      exact (g.one_residue (hS hz') (hS hw) (hab z hz') (hs z hz') (hs w hw)).2
  · refine (slope_box_bound S g.A g.B n g.R hn g.rpos ?_
      (fun _ _ _ _ => g.inject) ?_).trans ?_
    · intro z hz
      obtain ⟨a,b,_,ua,ub,_⟩ := g.limits (hS hz)
      exact ⟨a,b,ua,ub,hab z hz⟩
    · intro z hz w hw
      rw [← ht]
      exact g.determinant (hS hz) (hS hw) (hab z hz) (hs z hz) (hs w hw)
    · calc
        _ ≤ 4*((g.C+1)*g.Z)^2 + g.Z^2 := by unfold R; gcongr; omega
        _ = allowance g.C * g.Z^2 := by unfold allowance; ring

lemma total_count (ord : Ordered) (S : Finset Point) (hS : S ⊆ g.rect)
    (hab : ∀ z ∈ S, (g.A z).Coprime (g.B z))
    (n : ℕ) (hn : 0 < n) (hnz : n ≤ g.Z^2)
    (hs : ∀ z ∈ S, n ∣ g.Q z) (T : ℕ) (hT : (n ≤ g.Z ∧ T = 4) ∨ T = allowance g.C) :
    S.card * n ≤ T * g.Z^2 * n.divisors.card^4 := by
  classical
  let V := fun t : Bucket => S.filter fun z => per t*t.2=n ∧ g.fits t z
  have hcov : S ⊆ (buckets n).biUnion V := by
    intro z hz
    obtain ⟨t,ht,he⟩ := g.allocate hn (hs z hz)
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  have each (t : Bucket) : (V t).card * n ≤ T*g.Z^2 := by
    rcases (V t).eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    have hv : V t ⊆ S := Finset.filter_subset _ _
    exact g.fixed_count ord _ (Finset.Subset.trans hv hS)
      (fun w hw => hab w (hv hw)) n hn hnz t (Finset.mem_filter.mp hz).2.1
      (fun w hw => (Finset.mem_filter.mp hw).2.2) T hT
  calc
    _ ≤ (∑ t ∈ buckets n, (V t).card) * n :=
      Nat.mul_le_mul_right n ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ buckets n, (V t).card * n := Finset.sum_mul _ _ _
    _ ≤ ∑ _t ∈ buckets n, T*g.Z^2 := Finset.sum_le_sum fun t _ => each t
    _ = _ := by rw [Finset.sum_const, buckets_card, smul_eq_mul, mul_comm]

end Grid
end SparseBox228

/- Use two tail cutoffs so the first cutoff is independent of the chosen congruence class. -/

namespace SparseBox228

noncomputable def wt (n : ℕ) : ℝ := (n.divisors.card : ℝ)^4 / n

def cut (P : ℕ → Prop) (m : ℕ → ℕ) (K C : ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ n ∈ T, K < n ∧ P n) →
    ∑ n ∈ T, wt (m n) < 1 / ((C:ℝ)*10000)

lemma square_weight {p : ℕ} (hp : p.Prime) :
    wt (p^2) = 81 * (1 / (p:ℝ)^2) := by
  unfold wt
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_pow]
  norm_num [div_eq_mul_inv]

lemma square_cut (C : ℕ) (hc : 0 < C) : ∃ K, cut Nat.Prime (fun p => p^2) K C := by
  have h : Summable (fun p : ℕ => (81 : ℝ) * (1 / (p:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  have hε : 0 < 1 / ((C:ℝ)*10000) := by positivity
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp h (Set.Iio (1/((C:ℝ)*10000))) (gt_mem_nhds hε)
  refine ⟨S.sup id, ?_⟩
  intro T hT
  have hd : Disjoint T S := Finset.disjoint_left.mpr fun p hp hs =>
    Nat.not_le.mpr (hT p hp).1 (Finset.le_sup (f:=id) hs)
  have he : (∑ p ∈ T, wt (p^2)) = ∑ p ∈ T, (81 : ℝ) * (1 / (p:ℝ)^2) :=
    Finset.sum_congr rfl fun p hp => square_weight (hT p hp).2
  rw [he]
  exact hS T hd

lemma cut_mono {K J C : ℕ} {P : ℕ → Prop} {m : ℕ → ℕ}
    (h : cut P m K C) (hkj : K ≤ J) : cut P m J C :=
  fun T ht => h T fun n hn => ⟨lt_of_le_of_lt hkj (ht n hn).1,(ht n hn).2⟩

lemma wt_le {v m C X : ℕ} (hm : 0 < m) (h : v*m ≤ C*X*m.divisors.card^4) :
    (v:ℝ) ≤ C * (X:ℝ) * wt m := by
  unfold wt
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (m:ℝ))]
  exact_mod_cast h

lemma trim (V : Finset Point) (P : ℕ → Prop) (m : ℕ → ℕ)
    (bad : Point → ℕ → Prop) (K J X C : ℕ)
    (hj : K ≤ J) (hp : ∀ n, P n → 0 < m n)
    (ha : cut P m K 4) (hb : cut P m J C)
    (hbad : ∀ n, K < n → P n → ∀ U : Finset Point, U ⊆ V → (∀ z ∈ U, bad z n) →
      ∀ T : ℕ, (n ≤ J ∧ T = 4) ∨ T = C → U.card * m n ≤ T*X*(m n).divisors.card^4) :
    ∃ S : Finset Point, S ⊆ V ∧ 10000 * (V.card - S.card) ≤ 2*X ∧
      ∀ z ∈ S, ∀ n, K < n → P n → ¬ bad z n := by
  have hs : ∀ n, K < n → P n → ∀ U : Finset Point, U ⊆ V →
      (∀ z ∈ U, n ≤ J ∧ bad z n) → (U.card:ℝ) ≤ (4:ℕ) * (X:ℝ) * wt (m n) := by
    intro n hn hpn U hu h
    rcases U.eq_empty_or_nonempty with e|⟨z,hz⟩
    · rw [e, Finset.card_empty, Nat.cast_zero]
      unfold wt
      positivity
    exact wt_le (hp n hpn)
      (hbad n hn hpn U hu (fun z hz => (h z hz).2) 4 (.inl ⟨(h z hz).1,rfl⟩))
  obtain ⟨U,hu,hu',gu⟩ := sift_card V P _ (fun z n => n ≤ J ∧ bad z n) K X 4 ha hs
  have hl : ∀ n, J < n → P n → ∀ S : Finset Point, S ⊆ U →
      (∀ z ∈ S, bad z n) → (S.card:ℝ) ≤ C * (X:ℝ) * wt (m n) := by
    intro n hn hpn S hsu h
    exact wt_le (hp n hpn) (hbad n (lt_of_le_of_lt hj hn) hpn S
    (Finset.Subset.trans hsu hu) h C (.inr rfl))
  obtain ⟨S,hsu,hs',gs⟩ := sift_card U P _ bad J X C hb hl
  refine ⟨S, Finset.Subset.trans hsu hu, by omega, ?_⟩
  intro z hz n hn hpn h
  by_cases he : n ≤ J
  · exact gu z (hsu hz) n hn hpn ⟨he,h⟩
  · exact gs z hz n (Nat.lt_of_not_ge he) hpn h

end SparseBox228

/- Remove common prime factors, then prime squares and forbidden sparse divisors. -/

namespace SparseBox228.Grid

variable (g : Grid)

structure Plan (K J : ℕ) where
  ord : Ordered
  mon : K ≤ J
  jj : J^2 ≤ g.Z
  cap : g.C ≤ g.Z
  inc : ∀ p : ℕ, p.Prime → p ≤ K → p ∣ g.M
  qa : cut Nat.Prime (fun p => p^2) K 4
  qb : cut Nat.Prime (fun p => p^2) J (allowance g.C)

variable {K J : ℕ}

lemma big (H : g.Plan K J) {z : Point} (hz : z ∈ g.rect) {n : ℕ}
    (hn : 1 < n) (h : n ∣ g.Q z) : K < n := by
  by_contra! e
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpm := H.inc p hp ((Nat.le_of_dvd (by omega) dp).trans e)
  exact hp.coprime_iff_not_dvd.mp ((g.cop hz).of_dvd_left (dp.trans h)) hpm

lemma primitive (H : g.Plan K J) :
    ∃ V : Finset Point, V ⊆ g.rect ∧ 10000 * (g.rect.card - V.card) ≤ 2*g.Z^2 ∧
      ∀ z ∈ V, (g.A z).Coprime (g.B z) := by
  let bad := fun z p => p ∣ g.A z ∧ p ∣ g.B z
  have hbad : ∀ p : ℕ, K < p → p.Prime → ∀ U : Finset Point, U ⊆ g.rect →
      (∀ z ∈ U, bad z p) → ∀ T : ℕ, (p ≤ J ∧ T = 4) ∨ T = allowance g.C →
        U.card * p^2 ≤ T*g.Z^2*(p^2).divisors.card^4 := by
    intro p _ hp U hu hb T ht
    have ht' : (p ≤ g.Z ∧ T=4) ∨ T = allowance g.C := by
      rcases ht with ⟨h,rfl⟩|rfl
      · left
        have := H.jj
        exact ⟨by nlinarith,rfl⟩
      · exact .inr rfl
    refine (g.common_count H.ord U hu p hp.pos hb T ht').trans ?_
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    exact Nat.le_mul_of_pos_right _ (by decide)
  obtain ⟨V,hv,hn,good⟩ :=
    trim g.rect Nat.Prime (fun p => p^2) bad K J (g.Z^2) (allowance g.C)
      H.mon (fun _ hp => pow_pos hp.pos _) H.qa H.qb hbad
  refine ⟨V,hv,hn,fun z hz => Nat.coprime_of_dvd ?_⟩
  intro p hp ha hb
  have hd : p ∣ g.Q z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _
  exact good z hz p (g.big H (hv hz) hp.one_lt hd) hp ⟨ha,hb⟩

lemma remove (H : g.Plan K J) (V : Finset Point) (hv : V ⊆ g.rect)
    (hab : ∀ z ∈ V, (g.A z).Coprime (g.B z))
    (P : ℕ → Prop) (m : ℕ → ℕ) (hp : ∀ n, P n → 0 < m n)
    (hshort : ∀ n, n ≤ J → m n ≤ g.Z)
    (ha : cut P m K 4) (hb : cut P m J (allowance g.C)) :
    ∃ W : Finset Point, W ⊆ V ∧ 10000 * (V.card - W.card) ≤ 2*g.Z^2 ∧
      ∀ z ∈ W, ∀ n, K < n → P n → ¬(m n ≤ g.Z^2 ∧ m n ∣ g.Q z) := by
  apply trim V P m (fun z n => m n ≤ g.Z^2 ∧ m n ∣ g.Q z) K J (g.Z^2) (allowance g.C)
    H.mon hp ha hb
  intro n _ hn U hu h T ht
  rcases U.eq_empty_or_nonempty with e|⟨v,hv'⟩
  · simp [e]
  exact g.total_count H.ord U (Finset.Subset.trans hu hv) (fun z hz => hab z (hu hz))
    (m n) (hp n hn) (h v hv').1 (fun z hz => (h z hz).2) T
      (ht.imp_left fun he => ⟨hshort n he.1,he.2⟩)

lemma finish (H : g.Plan K J) (P : ℕ → Prop) (hp : ∀ n, P n → 1 < n)
    (ha : cut P id K 4) (hb : cut P id J (allowance g.C)) :
    ∃ S : Finset Point, S ⊆ g.rect ∧ 999*g.Z^2 ≤ 1000*S.card ∧
      ∀ z ∈ S, Squarefree (g.Q z) ∧ (g.Q z).Coprime g.M ∧
        (∀ n, n ∣ g.Q z → n ≤ g.Z^2 → ¬ P n) := by
  obtain ⟨V,hv,ev,hcop⟩ := g.primitive H
  obtain ⟨W,hw,ew,hw'⟩ := g.remove H V hv hcop Nat.Prime (fun p => p^2)
    (fun _ h => pow_pos h.pos _) (fun p h => (Nat.pow_le_pow_left h _).trans H.jj) H.qa H.qb
  obtain ⟨S,hs,es,hs'⟩ := g.remove H W (Finset.Subset.trans hw hv)
    (fun z hz => hcop z (hw hz)) P id (fun n hn => Nat.lt_trans Nat.zero_lt_one (hp n hn))
    (fun n hn => hn.trans ((show J ≤ J^2 by nlinarith).trans H.jj)) ha hb
  have sub := Finset.Subset.trans hs (Finset.Subset.trans hw hv)
  have hc : g.rect.card = g.Z^2 := by simp [rect,pow_two]
  refine ⟨S,sub,by omega,?_⟩
  intro z hz
  have hg := sub hz
  refine ⟨?_,g.cop hg,fun n hd hn hpn =>
    hs' z hz n (g.big H hg (hp n hpn) hd) hpn ⟨hn,hd⟩⟩
  have sqf (t : ℕ) (ht : 0 < t) (ht' : t ≤ g.R) (hd : t ∣ g.Q z) : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hpp h
    rw [← pow_two] at h
    have hq : p^2 ∣ g.Q z := h.trans hd
    have hpn : p ∣ g.Q z := Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) hq
    have hr : g.R ≤ g.Z^2 := by rw [R, pow_two]; exact Nat.mul_le_mul_right _ H.cap
    exact hw' z (hs hz) p (g.big H hg hpp.one_lt hpn) hpp
      ⟨(Nat.le_of_dvd ht h).trans (ht'.trans hr),hq⟩
  obtain ⟨a,b,kb,ua,ub,uu,ud⟩ := g.limits hg
  apply g.sq hg (hcop z (hw (hs hz)))
  · exact sqf _ a ua (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  · exact sqf _ b ub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  · exact sqf _ (Nat.add_pos_left a _) uu (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · exact sqf _ (Nat.sub_pos_of_lt kb) ud (dvd_mul_left _ _)

end SparseBox228.Grid

/- Choose the congruence class between the two tail cutoffs. -/

open SparseBox228 in
theorem sparse_box_sieve
    (P : ℕ → Prop) (hP : ∀ n, P n → 1 < n)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, K < n ∧ P n) →
        ∑ n ∈ S, (n.divisors.card : ℝ)^4 / n < ε)
    (k L : ℕ) (hk : 0 < k) (hk6 : 6 ∣ k) (hL : 0 < L) :
    ∃ M r s Z₀ : ℕ, 0 < M ∧ k ∣ M ∧ L ∣ M ∧ r < M ∧ s < M ∧
      ∀ Z : ℕ, Z₀ ≤ Z → ∃ S : Finset (ℕ × ℕ),
        S ⊆ (Finset.range Z ×ˢ Finset.range Z) ∧ 999*Z^2 ≤ 1000*S.card ∧
        ∀ z ∈ S,
          let a := (4*k+16)*M*Z + r + M*z.1
          let b := M*Z + s + M*z.2
          let q := a*b*(a+k*b)*(a-k*b)
          Squarefree q ∧ Nat.Coprime q M ∧
            (∀ n, n ∣ q → n ≤ Z^2 → ¬P n) := by
  have both (C : ℕ) (hc : 0 < C) :
      ∃ K, cut P id K C ∧ cut Nat.Prime (fun p => p^2) K C := by
    obtain ⟨a,ha⟩ := tail (1/((C:ℝ)*10000)) (by positivity)
    obtain ⟨b,hb⟩ := square_cut C hc
    exact ⟨max a b, cut_mono (K:=a) ha (le_max_left _ _), cut_mono hb (le_max_right _ _)⟩
  obtain ⟨K,ha,qa⟩ := both 4 (by decide)
  obtain ⟨M,r,s,hM,hkM,hLM,hr,hs,hi,hc⟩ := sparse_crt k L K hk hk6 hL
  let C := (6*k+20)*M
  obtain ⟨J₀,hb,qb⟩ := both (allowance C) (by unfold allowance; positivity)
  let J := max K J₀
  refine ⟨M,r,s,J^2+C+1,hM,hkM,hLM,hr,hs,?_⟩
  intro Z hz
  let g : Grid := ⟨k,M,r,s,Z,hM,hkM,dvd_trans (by decide : 2 ∣ 6) (hk6.trans hkM),hr,hs,
    by omega,hc⟩
  have hJ : J₀ ≤ J := le_max_right _ _
  have plan : g.Plan K J := ⟨ordered_box_count, le_max_left _ _, show J^2 ≤ Z by omega,
    show C ≤ Z by omega, hi, qa, cut_mono qb hJ⟩
  exact g.finish plan P hP ha (cut_mono hb hJ)
end

/-! ## Combine the sieve, the cofactor bound and the classification. -/

section
namespace Heronian

lemma mesh_of_times {a b : ℕ} {C B : Row} (hab : 18*b<a) (h : forms a b=times C B) :
    mesh C (vec (a,b)) := by
  simp only [forms,times,Prod.mk.injEq] at h
  dsimp [vec,mesh]
  refine ⟨Int.natCast_dvd_natCast.mpr ⟨_,h.1⟩,Int.natCast_dvd_natCast.mpr ⟨_,h.2.1⟩,?_,?_⟩
  · exact_mod_cast (show C.2.2.1 ∣ a+6*b from ⟨_,h.2.2.1⟩)
  · have hd := Int.natCast_dvd_natCast.mpr (show C.2.2.2 ∣ a-6*b from ⟨_,h.2.2.2⟩)
    push_cast [show 6*b ≤ a by omega] at hd
    exact hd

lemma extend_point {T R M a b : ℕ} (ht : Odd T) (hr : 4 ≤ R)
    (hm : 2*T ∣ M) (hh : baseSq T ∣ M)
    (hl : R^99999 ≤ b) (hab : 18*b<a) (hu : a+6*b≤R^100000)
    (hs : Squarefree (prod4 (forms a b))) (hcop : Nat.Coprime (prod4 (forms a b)) M)
    (hn : ∀ n, n ∣ prod4 (forms a b) → n ≤ (R^99999)^2 → ¬Rare T n)
    (hc : ¬hostile R T (a,b)) (hch : charge R (forms a b) < 9597600*Real.log R) :
    0 < b ∧ 18*b < a ∧ Odd (prod4 (forms a b)) ∧ ¬b ∣ 2*T*a^4 ∧
      ∀ x y z, x*y*z*(x+y+z)=(72*T^2*prod4 (forms a b)^2)^2 →
        Shape (forms a b) T x y z := by
  have hr0 : 0 < R := by omega
  have hb : 1 < b := lt_of_lt_of_le (one_lt_pow₀ (show 1<R by omega) (by decide)) hl
  have h2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 T) hm
  have hodd := Nat.coprime_two_right.mp (hcop.of_dvd_right h2)
  have hba : ¬ b ∣ 2*T*a^4 := by
    have hd : a*b ∣ prod4 (forms a b) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have ha := (Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hd)).symm
    have hx : b.Coprime (2*T) := (hcop.of_dvd_left (dvd_trans (dvd_mul_left b a) hd)).of_dvd_right hm
    exact fun h => hb.ne ((hx.mul_right (ha.pow_right 4)).eq_one_of_dvd h).symm
  refine ⟨by omega,hab,hodd,hba,?_⟩
  obtain ⟨C,B,hL,hp,hsmall,hD⟩ := extract hr (forms a b) hl (by dsimp [forms];omega) hu hs hch
  have he : prod4 (forms a b) = prod4 C * prod4 B := by rw [hL,prod_times]
  have hd : prod4 C ∣ prod4 (forms a b) := ⟨_,he⟩
  have hds := hs.squarefree_of_dvd hd
  have hd0 : 0 < prod4 C := Nat.pos_of_ne_zero hds.ne_zero
  have ho : Odd (prod4 C) := Nat.coprime_two_right.mp ((hcop.of_dvd_left hd).of_dvd_right h2)
  have hcp : Nat.Coprime (prod4 B) (prod4 C) :=
    (Nat.coprime_of_squarefree_mul (he ▸ hs : Squarefree (prod4 C*prod4 B))).symm
  have hq : Quiet (forms a b) (T*prod4 C^4) := by
    by_contra h'
    exact hc ⟨C,⟨hd0,hds,hsmall,hD⟩,mesh_of_times hab hL,h'⟩
  have hst : Stable T (prod4 C) := by
    apply stable_of_nobad hd0
    intro E hE hbad
    have hdiv := dvd_trans hE hd
    have hbound : E ≤ (R^99999)^2 := by
      rw [← pow_mul]
      exact (Nat.le_of_dvd hd0 hE).trans (hD.trans (Nat.pow_le_pow_right hr0 (by decide)))
    exact hn E hdiv hbound ⟨hbad,hs.squarefree_of_dvd hdiv,(hcop.of_dvd_left hdiv).of_dvd_right hh⟩
  exact fun _ _ _ he => composite_shape ht ho hp hL hq hcp hst he

lemma top_limit (M R Z : ℕ) (hm : 54*M ≤ R) (he : Z=R^99999) :
    54*M*Z ≤ R^100000 := by
  rw [he]
  exact (Nat.mul_le_mul_right _ hm).trans_eq (pow_succ' R 99999).symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma actual_family : Family := by
  intro T ht
  have ht0 : 0 < T := by obtain ⟨k,hk⟩ := ht; omega
  have hl : 0 < 2*T*baseSq T := by unfold baseSq; positivity
  obtain ⟨M,r,s,Z₀,hm,_,hL,hr,hs,hbox⟩ :=
    sparse_box_sieve (Rare T) (fun n h => h.1.1) (rare_tail ht0) 6 _ (by decide) dvd_rfl hl
  obtain ⟨K,hk⟩ := poly_cost
  obtain ⟨C,hC⟩ := tau_eventually
  obtain ⟨R,large⟩ : ∃ R : ℕ, 100000 ≤ R ∧ K ≤ R ∧ C ≤ R ∧ Z₀ ≤ R ∧ 54*M ≤ R ∧
      baseSq T ≤ R ∧ matSet.card ≤ R := by
    exact ⟨100000 + K + C + Z₀ + 54*M + baseSq T + matSet.card, by omega⟩
  have room : Room R T K := ⟨large.1,ht0,by omega,by omega,by omega,hC _ (by omega),hk⟩
  obtain ⟨Z,eZ⟩ : ∃ Z : ℕ, Z=R^99999 := ⟨_,rfl⟩
  have hr4 : 4 ≤ R := by omega
  have hr0 : 0 < R := by omega
  have hZ : R ≤ Z := by rw [eZ]; exact Nat.le_self_pow (by decide) _
  have hz : 0 < Z := by omega
  obtain ⟨S,hsub,hcard,hgood⟩ := hbox Z (by omega)
  have data : ∀ z ∈ S,
      Squarefree (prod4 (obs M r s Z z)) ∧ Nat.Coprime (prod4 (obs M r s Z z)) M ∧
      (∀ n, n ∣ prod4 (obs M r s Z z) → n ≤ Z^2 → ¬ Rare T n) := hgood
  obtain ⟨U,hu,hnum,hu'⟩ := sufficient_clean room hm hr hs (by omega) eZ S hsub hcard
  obtain ⟨z,hz',hcharge⟩ := cheap_point hm hr hs hr4 eZ
    (Finset.Subset.trans hu hsub) hnum (fun w hw => (data w (hu hw)).2.1)
  obtain ⟨hsq,hcop,hrare⟩ := data z (hu hz')
  have hbins : S ⊆ box Z := hsub
  obtain ⟨h1,h2,h3⟩ := @sample_bounds M r s Z hm hr hs hz z (hbins (hu hz'))
  have h4 := top_limit M R Z (by omega) eZ
  subst Z
  exact ⟨fstVal M r (R^99999) z,sndVal M s (R^99999) z,
    extend_point (M := M) ht hr4 (dvd_trans (dvd_mul_right (2*T) (baseSq T)) hL) (dvd_trans (dvd_mul_left (baseSq T) (2*T)) hL)
      h1 h2 (h3.trans h4) hsq hcop hrare (hu' z hz') hcharge⟩

end Heronian

theorem OMA.solution : type_of% @OMA.S_oeis_a228858.main := by
  exact Heronian.from_family Heronian.actual_family
end
