import OMAStatements.S_oeis_a342326

-- Problem: A342326 every n >= 1 is attained: lattice points on x^2+y^2 = 5^(2k+1) give exactly n triangular representations
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a342326.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A342326

noncomputable def pts (N : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = N)

@[simp] theorem mem_pts {N : ℤ} {p : ℤ × ℤ} :
    p ∈ pts N ↔ p.1 ^ 2 + p.2 ^ 2 = N := by
  rcases p with ⟨x, y⟩
  simp only [pts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hs (z : ℤ) : z ≤ z ^ 2 := by
    by_cases hz : 0 < z
    · have hz' : 0 ≤ z - 1 := by omega
      nlinarith [mul_nonneg hz.le hz']
    · nlinarith [sq_nonneg z]
  constructor
  · constructor <;> nlinarith [hs x, hs (-x), sq_nonneg y]
  · constructor <;> nlinarith [hs y, hs (-y), sq_nonneg x]

def turn (s : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (2*p.1-s*p.2, s*p.1+2*p.2)
def scaleFive (p : ℤ × ℤ) : ℤ × ℤ := (5*p.1, 5*p.2)

theorem turn_inj {s : ℤ} (hs : s = 1 ∨ s = -1) : Function.Injective (turn s) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  rcases hs with rfl | rfl <;> simp [turn] at h ⊢ <;> omega

theorem scaleFive_inj : Function.Injective scaleFive := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [scaleFive, Prod.mk.injEq] at h ⊢
  omega

theorem mem_turn {s : ℤ} (hs : s = 1 ∨ s = -1) (N x y : ℤ) :
    (x,y) ∈ (pts N).image (turn s) ↔
      x^2+y^2 = 5*N ∧ (5:ℤ) ∣ x-s*(2*y) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩, huv, he⟩
    simp only [mem_pts] at huv
    simp only [turn, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨?_, ⟨-s*v, ?_⟩⟩ <;> rcases hs with rfl | rfl <;> nlinarith
  · rintro ⟨hn,k,hk⟩
    have hx : x = s*(2*y)+5*k := by omega
    subst x
    refine ⟨(s*y+2*k,-s*k), mem_pts.mpr ?_, ?_⟩
    · rcases hs with rfl | rfl <;> dsimp <;> nlinarith
    · rcases hs with rfl | rfl <;> simp [turn] <;> omega

theorem mem_scaleFive (N x y : ℤ) :
    (x,y) ∈ (pts N).image scaleFive ↔
      x^2+y^2 = 25*N ∧ (5:ℤ) ∣ x ∧ (5:ℤ) ∣ y := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩, huv, he⟩
    simp only [mem_pts] at huv
    simp only [scaleFive, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨by nlinarith, ⟨u,rfl⟩, ⟨v,rfl⟩⟩
  · rintro ⟨hn, ⟨u,rfl⟩, ⟨v,rfl⟩⟩
    exact ⟨(u,v), mem_pts.mpr (by dsimp; nlinarith), rfl⟩

theorem turn_union (N : ℤ) :
    (pts N).image (turn 1) ∪ (pts N).image (turn (-1)) = pts (5*N) := by
  ext ⟨x,y⟩
  rw [Finset.mem_union, mem_turn (s := 1) (by decide), mem_turn (s := -1) (by decide), mem_pts]
  simp only [one_mul, neg_one_mul, sub_neg_eq_add]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    change x^2+y^2 = 5*N at h
    have hd : (5:ℤ) ∣ (x-2*y)*(x+2*y) := ⟨N-y^2, by nlinarith⟩
    have hp : Prime (5:ℤ) := by norm_num
    rcases hp.dvd_or_dvd hd with H | H
    · exact Or.inl ⟨h,H⟩
    · exact Or.inr ⟨h,H⟩

theorem turn_inter (N : ℤ) :
    (pts (5*N)).image (turn 1) ∩ (pts (5*N)).image (turn (-1)) =
      (pts N).image scaleFive := by
  ext ⟨x,y⟩
  rw [Finset.mem_inter, mem_turn (s := 1) (by decide), mem_turn (s := -1) (by decide), mem_scaleFive]
  simp only [one_mul, neg_one_mul, sub_neg_eq_add]
  omega

theorem pts_recurrence (N : ℤ) :
    (pts (5*(5*N))).card + (pts N).card = 2*(pts (5*N)).card := by
  have h := Finset.card_union_add_card_inter
    ((pts (5*N)).image (turn 1)) ((pts (5*N)).image (turn (-1)))
  rw [turn_union, turn_inter, Finset.card_image_of_injective _ scaleFive_inj,
    Finset.card_image_of_injective _ (turn_inj (s := 1) (by decide)),
    Finset.card_image_of_injective _ (turn_inj (s := -1) (by decide))] at h
  omega

theorem card_five (t : ℕ) : (pts (5^t)).card = 4*(t+1) := by
  have aux (s : ℕ) : (pts (5^s)).card = 4*(s+1) ∧
      (pts (5^(s+1))).card = 4*(s+2) := by
    induction s with
    | zero => decide
    | succ s ih =>
      refine ⟨ih.2, ?_⟩
      have h := pts_recurrence ((5:ℤ)^s)
      have h₁ : (5:ℤ)^(s+1) = 5*5^s := by rw [pow_succ, mul_comm]
      have h₂ : (5:ℤ)^(s+1+1) = 5*(5*5^s) := by rw [pow_succ, h₁, mul_comm]
      rw [← h₂, ← h₁] at h
      omega
  exact (aux t).1

private theorem orbit_square (x : ℤ) : x^2 % 8 ≠ 5 := by
  intro h
  have hm : x % 8 ≡ x [ZMOD 8] := Int.emod_emod _ _
  have hs := hm.pow 2
  change (x % 8)^2 % 8 = x^2 % 8 at hs
  rw [h] at hs
  have hlo := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  generalize x % 8 = r at hs hlo hhi
  interval_cases r <;> norm_num at hs

private theorem orbit_regular {x y N : ℤ} (hn : x^2+y^2 = N) (hm : N%8=5) :
    0 < |x| ∧ 0 < |y| ∧ |x| ≠ |y| := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hn
    exact orbit_square y (hn ▸ hm)
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hn
    exact orbit_square x (hn ▸ hm)
  refine ⟨abs_pos.mpr hx, abs_pos.mpr hy, ?_⟩
  intro he
  have hsq := congrArg (fun z : ℤ => z^2) he
  simp only [sq_abs] at hsq
  omega

private def orbitSign (b : Bool) (x : ℤ) : ℤ := if b then -x else x

private theorem orbit_sign_abs (x : ℤ) : orbitSign (decide (x<0)) |x| = x := by
  by_cases h : x<0
  · simp [orbitSign, h, abs_of_neg h]
  · simp [orbitSign, h, abs_of_nonneg (le_of_not_gt h)]

private theorem orbit_sign_spec (b : Bool) {x : ℤ} (hx : 0<x) :
    |orbitSign b x| = x ∧ decide (orbitSign b x < 0) = b := by
  cases b <;> simp [orbitSign, abs_of_pos hx, hx, not_lt.mpr hx.le]

private theorem orbit_sign_sq (b : Bool) (x : ℤ) : (orbitSign b x)^2 = x^2 := by
  cases b <;> simp [orbitSign]

private def orbitSwap (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ := if b then p.swap else p

private abbrev OrbitCode := (ℤ × ℤ) × Bool × Bool × Bool

private def orbitPack (p : ℤ × ℤ) : OrbitCode :=
  let b := decide (|p.2| < |p.1|)
  (orbitSwap b (|p.1|, |p.2|), b, decide (p.1<0), decide (p.2<0))

private def orbitUnpack (z : OrbitCode) : ℤ × ℤ :=
  let p := orbitSwap z.2.1 z.1
  (orbitSign z.2.2.1 p.1, orbitSign z.2.2.2 p.2)

private theorem orbit_unpack_pack (p : ℤ × ℤ) : orbitUnpack (orbitPack p) = p := by
  rcases p with ⟨x,y⟩
  by_cases h : |y| < |x| <;> simp [orbitPack, orbitUnpack, orbitSwap, h, orbit_sign_abs]

private theorem orbit_pack_unpack (z : OrbitCode) (hx : 0<z.1.1) (hxy : z.1.1<z.1.2) :
    orbitPack (orbitUnpack z) = z := by
  rcases z with ⟨⟨x,y⟩,b,c,d⟩
  change 0<x at hx
  change x<y at hxy
  have hy := lt_trans hx hxy
  cases b <;> simp [orbitPack, orbitUnpack, orbitSwap, (orbit_sign_spec _ hx).1,
    (orbit_sign_spec _ hy).1, (orbit_sign_spec _ hx).2, (orbit_sign_spec _ hy).2, hxy, not_lt.mpr hxy.le]

theorem orbit_card (N : ℤ) (hm : N%8=5) :
    (pts N).card = ((pts N).filter (fun p => 0 < p.1 ∧ p.1 < p.2)).card * 8 := by
  classical
  let C := (pts N).filter (fun p => 0 < p.1 ∧ p.1 < p.2)
  let U : Finset (Bool × Bool × Bool) := Finset.univ
  have hbij : (pts N).card = (C ×ˢ U).card := by
    apply Finset.card_bij' (fun p _ => orbitPack p) (fun z _ => orbitUnpack z)
    · rintro ⟨x,y⟩ hp
      have hn := mem_pts.mp hp
      change x^2+y^2=N at hn
      obtain ⟨hx,hy,hne⟩ := orbit_regular hn hm
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨mem_pts.mpr ?_, ?_⟩, Finset.mem_univ _⟩
      · by_cases h : |y| < |x| <;> simp [orbitPack, orbitSwap, h, sq_abs] <;> omega
      · by_cases h : |y| < |x|
        · simpa [orbitPack, orbitSwap, h] using And.intro hy h
        · have h' : |x| < |y| := by omega
          simpa [orbitPack, orbitSwap, h] using And.intro hx h'
    · rintro ⟨⟨x,y⟩,b,c,d⟩ hz
      have hn := mem_pts.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).1
      change x^2+y^2=N at hn
      apply mem_pts.mpr
      cases b <;> simp [orbitUnpack, orbitSwap, orbit_sign_sq] <;> omega
    · exact fun p _ => orbit_unpack_pack p
    · intro z hz
      have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
      exact orbit_pack_unpack z hp.1 hp.2
  simpa [C,U] using hbij

theorem orbit_mod_eight (k : ℕ) : (5:ℤ)^(2*k+1) % 8 = 5 := by
  have h : (5:ℤ)^2 ≡ 1 [ZMOD 8] := by decide
  rw [pow_add, pow_mul, pow_one]
  simpa [Int.ModEq] using (h.pow k).mul (Int.ModEq.refl (5:ℤ))

open OMA.S_oeis_a342326

theorem tri_square_identity (k : ℕ) :
    (2*(k:ℤ)+1)^2 = 8*(tri k:ℤ)+1 := by
  have eq : 2 * tri k = k * (k+1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have eq' : 2 * (tri k : ℤ) = (k:ℤ) * (k+1) := by exact_mod_cast eq
  nlinarith

theorem tri_index_bound (k : ℕ) : k ≤ tri k := by
  cases k with
  | zero => decide
  | succ k =>
    unfold tri
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    nlinarith

theorem tri_norm_residue (x y d : ℤ) :
    (x^2+y^2)%d = (((x%d)*(x%d))%d + ((y%d)*(y%d))%d)%d := by
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod x x, Int.mul_emod y y]

theorem tri_sector_parity {x y N : ℤ} (hn : x^2+y^2=N) (hN : N%8=5) :
    (x+y)%2=1 := by
  have h : Odd (x^2+y^2) := Int.odd_iff.mpr (by omega)
  rw [← Int.odd_iff]
  simpa only [Int.odd_add, ← Int.not_odd_iff_even,
    Int.odd_pow' (by decide : (2:ℕ) ≠ 0)] using h

theorem tri_norm_three {x y N : ℤ} (hn : x^2+y^2=18*N) :
    x%3=0 ∧ y%3=0 := by
  have he := tri_norm_residue x y 3
  rw [hn] at he
  have hm : (18*N)%3=0 := by omega
  rw [hm] at he
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    norm_num [hx,hy] at he
  all_goals norm_num [hx,hy]

def triIndex (x : ℤ) : ℕ := ((3*x-1)/2).toNat

theorem triIndex_eq {x : ℤ} (hx : 0 < x) (ho : x%2=1) :
    2*(triIndex x:ℤ)+1 = 3*x := by
  unfold triIndex
  omega

def triPair (p : ℤ × ℤ) : ℕ × ℕ :=
  (triIndex (p.2-p.1), triIndex (p.2+p.1))

theorem triPair_spec {p : ℤ × ℤ} {N : ℤ} (hn : p.1^2+p.2^2=N)
    (hN : N%8=5) (hp : 0<p.1 ∧ p.1<p.2) :
    2*((triPair p).1:ℤ)+1 = 3*(p.2-p.1) ∧
      2*((triPair p).2:ℤ)+1 = 3*(p.2+p.1) := by
  have hpar := tri_sector_parity hn hN
  exact ⟨triIndex_eq (by omega) (by omega), triIndex_eq (by omega) (by omega)⟩

theorem sector_reps (N : ℤ) (m : ℕ) (hN : N % 8 = 5) (hm : 4 * (m : ℤ) + 1 = 9*N) :
    ((pts N).filter (fun p => 0 < p.1 ∧ p.1 < p.2)).card = reps m := by
  unfold reps
  apply Finset.card_bij (fun p _ => triPair p)
  · intro p hp
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hp
    have hn := mem_pts.mp hs
    obtain ⟨h₁,h₂⟩ := triPair_spec hn hN hp
    let i := (triPair p).1
    let j := (triPair p).2
    change 2*(i:ℤ)+1 = 3*(p.2-p.1) at h₁
    change 2*(j:ℤ)+1 = 3*(p.2+p.1) at h₂
    have he : (2*(i:ℤ)+1)^2+(2*(j:ℤ)+1)^2=18*N := by
      rw [h₁,h₂]
      nlinarith [hn]
    have hu : (tri i:ℤ)+(tri j:ℤ)=(m:ℤ) := by
      nlinarith only [he, hm, tri_square_identity i, tri_square_identity j]
    have ht : tri i + tri j = m := by exact_mod_cast hu
    have hi := tri_index_bound i
    have hj := tri_index_bound j
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    change ((1 ≤ i ∧ i ≤ m) ∧ 1 ≤ j ∧ j ≤ m) ∧ i<j ∧ tri i+tri j=m
    omega
  · intro p hp q hq he
    obtain ⟨hps,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqs,hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp₁,hp₂⟩ := triPair_spec (mem_pts.mp hps) hN hp
    obtain ⟨hq₁,hq₂⟩ := triPair_spec (mem_pts.mp hqs) hN hq
    rw [he] at hp₁ hp₂
    apply Prod.ext <;> omega
  · rintro ⟨i,j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hi,_⟩,_⟩,hij,ht⟩ := hq
    have hu : (tri i:ℤ)+(tri j:ℤ)=(m:ℤ) := by exact_mod_cast ht
    have he : (2*(i:ℤ)+1)^2+(2*(j:ℤ)+1)^2=18*N := by
      nlinarith only [hu, hm, tri_square_identity i, tri_square_identity j]
    obtain ⟨hi₃,hj₃⟩ := tri_norm_three he
    let u : ℤ := ((j:ℤ)-i)/3
    let v : ℤ := ((i:ℤ)+j+1)/3
    have ha : 2*(i:ℤ)+1 = 3*(v-u) := by dsimp [v,u]; omega
    have hb : 2*(j:ℤ)+1 = 3*(v+u) := by dsimp [v,u]; omega
    have hpos : 0<u ∧ u<v := by omega
    have hn : u^2+v^2=N := by rw [ha,hb] at he; nlinarith only [he]
    have hs : (u,v) ∈ pts N := mem_pts.mpr hn
    refine ⟨(u,v), Finset.mem_filter.mpr ⟨hs,hpos⟩, ?_⟩
    obtain ⟨hc,hd⟩ := triPair_spec (p := (u,v)) hn hN hpos
    change 2*((triPair (u,v)).1:ℤ)+1 = 3*(v-u) at hc
    change 2*((triPair (u,v)).2:ℤ)+1 = 3*(v+u) at hd
    apply Prod.ext <;> dsimp only <;> omega

end A342326

theorem OMA.solution : type_of% @OMA.S_oeis_a342326.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    let N : ℤ := 5^(2*k+1)
    let m : ℕ := ((9*N)/4).toNat
    have hN : N % 8 = 5 := A342326.orbit_mod_eight k
    have hpos : 0 ≤ N := by dsimp [N]; positivity
    have hm : 4*(m:ℤ)+1 = 9*N := by dsimp [m]; omega
    have ho := A342326.orbit_card N hN
    have hr := A342326.sector_reps N m hN hm
    rw [hr] at ho
    have hc : (A342326.pts N).card = 4*(2*k+1+1) := A342326.card_five _
    exact ⟨m, by omega⟩
