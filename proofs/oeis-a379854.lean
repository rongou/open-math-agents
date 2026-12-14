import OMAStatements.S_oeis_a379854

/-
Credit: @namgnal
AI assistance: ChatGPT Dot.

The least-eligible integer walk with positive cube-size steps visits every integer.
-/

/- local dependency: CubeWalkBudget -/
section CubeFlatUnit0

namespace CubeWalkBudget
open OMA.S_oeis_a379854

def encode (z : ℤ) : ℕ := if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs

theorem decode_encode (z : ℤ) : decode (encode z) = z := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => decide
    | succ k =>
      change decode (encode ((k + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ)
      have hk : 0 < ((k + 1 : ℕ) : ℤ) := by omega
      simp only [encode, if_pos hk, Int.natAbs_natCast, decode]
      split <;> omega
  | negSucc k =>
    have hk : ¬ 0 < Int.negSucc k := by omega
    simp only [encode, if_neg hk, Int.natAbs_negSucc, decode]
    split <;> omega

theorem decode_bound {i X : ℕ} (h : i ≤ 2 * X) : (decode i).natAbs ≤ X := by
  unfold decode
  split <;> simp only [Int.natAbs_natCast, Int.natAbs_neg] <;> omega

theorem encode_bound {z : ℤ} {X : ℕ} (h : z.natAbs ≤ X) : encode z ≤ 2 * X := by
  unfold encode
  split <;> omega

noncomputable def prev (n : ℕ) : ℤ := (terms n).getLast?.getD 0

def valid (L : List ℤ) (p : ℤ) : Set ℕ :=
  {k | decode k ∉ L ∧ ∃ c : ℕ, 0 < c ∧ |p - decode k| = (c : ℤ)^3}

theorem valid_nonempty (L : List ℤ) (p : ℤ) : (valid L p).Nonempty := by
  let M : ℕ := (L.map Int.natAbs).sum
  let c : ℕ := M + p.natAbs + 1
  let z : ℤ := p + (c : ℤ)^3
  have hc : 0 < c := by dsimp [c]; omega
  have hp : (c : ℤ) ≤ (c : ℤ)^3 := by
    have hc' : 1 ≤ (c : ℤ) := by omega
    calc
      (c : ℤ) = 1^2 * (c : ℤ) := by ring
      _ ≤ (c : ℤ)^2 * (c : ℤ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc' 2) (by positivity)
      _ = (c : ℤ)^3 := by ring
  refine ⟨encode z, ?_⟩
  rw [show (encode z ∈ valid L p) ↔
    (decode (encode z) ∉ L ∧ ∃ k : ℕ, 0 < k ∧ |p - decode (encode z)| = (k : ℤ)^3) from Iff.rfl,
    decode_encode]
  constructor
  · intro hz
    have hs : z.natAbs ≤ M := by
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := Int.natAbs) hz)
    have hlarge : (M : ℤ) < z := by dsimp [z, c] at *; omega
    omega
  · refine ⟨c, hc, ?_⟩
    simp only [z]
    rw [show p - (p + (c : ℤ)^3) = -((c : ℤ)^3) by ring, abs_neg, abs_of_nonneg (by positivity)]

noncomputable def chosen (n : ℕ) : ℤ := decode (sInf (valid (terms n) (prev n)))

theorem terms_succ (n : ℕ) : terms (n+1) = terms n ++ [chosen n] := rfl

theorem prev_succ (n : ℕ) : prev (n+1) = chosen n := by
  simp [prev, terms_succ, List.getLast?_append]

theorem chosen_min_mem (n : ℕ) :
    sInf (valid (terms n) (prev n)) ∈ valid (terms n) (prev n) :=
  Nat.sInf_mem (valid_nonempty _ _)

theorem chosen_unused (n : ℕ) : chosen n ∉ terms n := (chosen_min_mem n).1

theorem prev_mem (n : ℕ) : prev n ∈ terms n := by
  cases n with
  | zero => simp [prev, terms]
  | succ n => simp [prev_succ, terms_succ]

theorem mem_mono {i j : ℕ} (h : i ≤ j) {z : ℤ} (hz : z ∈ terms i) : z ∈ terms j := by
  induction h with
  | refl => exact hz
  | step hj ih => exact List.mem_append_left _ ih

theorem prev_injective : Function.Injective prev := by
  have H : ∀ i j : ℕ, i < j → prev i ≠ prev j := by
    intro i j h he
    cases j with
    | zero => omega
    | succ j =>
      have hi : i ≤ j := by omega
      have hh : prev i ∈ terms j := mem_mono hi (prev_mem i)
      rw [he, prev_succ] at hh
      exact chosen_unused j hh
  intro i j h
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (H _ _ hi h).elim
  · exact hi
  · exact (H _ _ hi h.symm).elim

theorem successor_small (n X : ℕ) (z : ℤ) (hz : z.natAbs ≤ X) (hole : z ∉ terms n)
    (edge : ∃ c : ℕ, 0 < c ∧ |prev n - z| = (c : ℤ)^3) :
    (prev (n+1)).natAbs ≤ X := by
  have hadm : encode z ∈ valid (terms n) (prev n) := by
    change decode (encode z) ∉ terms n ∧ _
    rw [decode_encode]
    exact ⟨hole, edge⟩
  rw [prev_succ]
  exact decode_bound ((Nat.sInf_le hadm).trans (encode_bound hz))

theorem global_budget (X : ℕ) (A : Finset ℕ)
    (h : ∀ n ∈ A, ∃ z : ℤ, z.natAbs ≤ X ∧ (∀ k, z ∉ terms k) ∧
      ∃ c : ℕ, 0 < c ∧ |prev n - z| = (c : ℤ)^3) : A.card ≤ 2*X+1 := by
  let B : Finset ℤ := Finset.Icc (-(X : ℤ)) (X : ℤ)
  have hc : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (f := fun n => prev (n+1))
    · intro n hn
      obtain ⟨z, hz, hole, edge⟩ := h n hn
      have hs := successor_small n X z hz (hole n) edge
      change prev (n+1) ∈ Finset.Icc (-(X : ℤ)) (X : ℤ)
      rw [Finset.mem_Icc]
      omega
    · intro i hi j hj he
      have e := prev_injective he
      omega
  exact hc.trans_eq (by simp [B, Int.card_Icc] <;> omega)

end CubeWalkBudget

end CubeFlatUnit0

/- local dependency: CubeWalkCoverage -/
section CubeFlatUnit1

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

/-- Mathematical omitted set, with the exact registered terms. -/
def omitted (z : ℤ) : Prop := ∀ k, z ∉ terms k

/-- Every member of this finite set is an actual visited value. -/
noncomputable def visitSet (n : ℕ) : Finset ℤ := (Finset.range (n+1)).image prev

/-- The portion in any finite target that can be reached by one nonzero cube from
  a bounded omitted value. We allow a larger finite set than a strict cube band. -/
noncomputable def neighborCover (M : ℕ) (J : Finset ℤ) : Finset ℤ := by
  classical
  exact J.filter fun y =>
    ∃ z : ℤ, z.natAbs ≤ M ∧ omitted z ∧ ∃ c : ℕ, 0 < c ∧ |y-z| = (c : ℤ)^3

theorem visit_cover_budget (M n : ℕ) (J : Finset ℤ) :
    ((visitSet n) ∩ (neighborCover M J)).card ≤ 2*M+1 := by
  classical
  let A := (Finset.range (n+1)).filter fun t => prev t ∈ neighborCover M J
  have himage : A.image prev = visitSet n ∩ neighborCover M J := by
    ext y
    simp only [A, visitSet, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨t, ⟨ht, hy⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hy⟩
    · rintro ⟨⟨t, ht, rfl⟩, hy⟩
      exact ⟨t, ⟨ht, hy⟩, rfl⟩
  rw [← himage, Finset.card_image_of_injective _ prev_injective]
  apply global_budget M A
  intro t ht
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2

/-- Abstract finite endgame: large visited sets and dense coverage by bounded omitted
  cube neighbors together contradict the injective successor budget. -/
theorem finite_contradiction (M n k : ℕ) (J : Finset ℤ)
    (hJ : (J \ neighborCover M J).card ≤ k)
    (hV : 2*M+1+k < (visitSet n ∩ J).card) : False := by
  classical
  let V := visitSet n ∩ J
  let C := neighborCover M J
  have hsub : V \ C ⊆ J \ C := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩
  have hk : (V \ C).card ≤ k := (Finset.card_le_card hsub).trans hJ
  have hcap : (V ∩ C).card ≤ 2*M+1 := by
    apply (Finset.card_le_card ?_).trans (visit_cover_budget M n J)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hv, hc⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hc⟩
  have htotal : (V \ C).card + (V ∩ C).card = V.card :=
    Finset.card_sdiff_add_card_inter V C
  change 2*M+1+k < V.card at hV
  omega

end CubeWalkCoverage

end CubeFlatUnit1

/- local dependency: CubeDigits -/
section CubeFlatUnit2

namespace CubeWalkCoverage

/-- Three base-B digits, with no choice; useful in the purely finite-difference
cube sumset lower bound. -/
theorem three_digits (B k : ℕ) (hB : 0 < B) (hk : k < B^3) :
    ∃ a b c : ℕ, a < B ∧ b < B ∧ c < B ∧ k = a + B*b + B^2*c := by
  let a := k % B
  let b := (k / B) % B
  let c := (k / B) / B
  have ha : a + B*(k/B) = k := Nat.mod_add_div k B
  have hb : b + B*c = k/B := Nat.mod_add_div (k/B) B
  have hc : c < B := by
    apply (Nat.div_lt_iff_lt_mul hB).2
    apply (Nat.div_lt_iff_lt_mul hB).2
    calc
      k < B^3 := hk
      _ = B * B * B := by ring
  refine ⟨a, b, c, Nat.mod_lt _ hB, Nat.mod_lt _ hB, hc, ?_⟩
  calc
    k = a + B*(k/B) := ha.symm
    _ = a + B*(b + B*c) := by rw [hb]
    _ = a + B*b + B^2*c := by ring

theorem cube_digit_steps_fit (B a b c L : ℕ)
    (hB : 2 ≤ B) (ha : a < B) (hb : b < B) (hc : c < B) (hL : 4*B ≤ L) :
    1+1+a ≤ L ∧ 1+B+b ≤ L ∧ B+B+c ≤ L := by omega

end CubeWalkCoverage

end CubeFlatUnit2

/- local dependency: CubeSumset -/
section CubeFlatUnit3

open scoped Pointwise

namespace CubeWalkCoverage

noncomputable def cubeInterval (m : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.Icc m (m + (L : ℤ))).image (fun t => t^3)

private theorem cube_mem (m : ℤ) (L d : ℕ) (h : d ≤ L) :
    (m + (d : ℤ))^3 ∈ cubeInterval m L := by
  apply Finset.mem_image_of_mem
  rw [Finset.mem_Icc]
  exact ⟨by omega, by omega⟩

private theorem four_mem (S : Finset ℤ) {a b c d : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    a+b+c+d ∈ (4 : ℕ) • S := by
  rw [show 4 = 2+2 by decide, add_nsmul, two_nsmul]
  rw [add_assoc (a+b)]
  exact Finset.add_mem_add (Finset.add_mem_add ha hb) (Finset.add_mem_add hc hd)

private def lowCubes (m : ℤ) (a b c : ℕ) : ℤ :=
    (m + ((a+b+c : ℕ) : ℤ))^3 + (m + (a : ℤ))^3 +
      (m + (b : ℤ))^3 + (m + (c : ℤ))^3

private def highCubes (m : ℤ) (a b c : ℕ) : ℤ :=
    (m + ((a+b : ℕ) : ℤ))^3 + (m + ((a+c : ℕ) : ℤ))^3 +
      (m + ((b+c : ℕ) : ℤ))^3 + m^3

private theorem low_mem (m : ℤ) (L a b c : ℕ) (h : a+b+c ≤ L) :
    lowCubes m a b c ∈ (4 : ℕ) • cubeInterval m L := by
  apply four_mem _ (cube_mem m L _ h)
    (cube_mem m L _ (by omega)) (cube_mem m L _ (by omega)) (cube_mem m L _ (by omega))

private theorem high_mem (m : ℤ) (L a b c : ℕ) (h : a+b+c ≤ L) :
    highCubes m a b c ∈ (4 : ℕ) • cubeInterval m L := by
  unfold highCubes
  rw [show m^3 = (m + (0 : ℕ))^3 by simp]
  exact four_mem _ (cube_mem m L _ (by omega))
    (cube_mem m L _ (by omega)) (cube_mem m L _ (by omega)) (cube_mem m L _ (by omega))

private theorem twelve_mem (S : Finset ℤ) {a b c : ℤ}
    (ha : a ∈ (4 : ℕ) • S) (hb : b ∈ (4 : ℕ) • S) (hc : c ∈ (4 : ℕ) • S) :
    a+b+c ∈ (12 : ℕ) • S := by
  rw [show 12 = 4+4+4 by decide, add_nsmul, add_nsmul]
  exact Finset.add_mem_add (Finset.add_mem_add ha hb) hc

/-- A cube interval of radius L has at least B³ elements in its 12−12 sumset.
No counting or analysis axioms beyond ordinary mathlib are used. -/
theorem card_cube_difference_ge (m : ℤ) (L B : ℕ) (hB : 2 ≤ B) (hL : 4*B ≤ L) :
    B^3 ≤ (((12 : ℕ) • cubeInterval m L) - ((12 : ℕ) • cubeInterval m L)).card := by
  let S := cubeInterval m L
  let f : ℕ → ℤ := fun k => 6 * (k : ℤ)
  rw [← Finset.card_range (B^3)]
  apply Finset.card_le_card_of_injOn (f := f)
  · intro k hk
    obtain ⟨a,b,c,ha,hb,hc,heq⟩ := three_digits B k (by omega) (Finset.mem_range.mp hk)
    obtain ⟨la, lb, lc⟩ := cube_digit_steps_fit B a b c L hB ha hb hc hL
    have hh := Finset.sub_mem_sub
      (twelve_mem S (low_mem m L _ _ _ la) (low_mem m L _ _ _ lb) (low_mem m L _ _ _ lc))
      (twelve_mem S (high_mem m L _ _ _ la) (high_mem m L _ _ _ lb) (high_mem m L _ _ _ lc))
    have he :
      lowCubes m 1 1 a + lowCubes m 1 B b + lowCubes m B B c -
      (highCubes m 1 1 a + highCubes m 1 B b + highCubes m B B c) = f k := by
      unfold lowCubes highCubes f
      rw [heq]
      push_cast
      ring
    rwa [he] at hh
  · intro a ha b hb heq
    dsimp [f] at heq
    omega

end CubeWalkCoverage

end CubeFlatUnit3

/- local dependency: CubePreload -/
section CubeFlatUnit4

open scoped Pointwise
namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

/-- Greedy priority makes a cube neighbour strictly below the chosen successor
already present in the history. -/
theorem preload_cube_neighbour (n : ℕ) (z : ℤ)
    (hsmall : z.natAbs < (prev (n+1)).natAbs)
    (hedge : ∃ c : ℕ, 0 < c ∧ |prev n-z| = (c:ℤ)^3) :
    z ∈ terms n := by
  by_contra hn
  have h := successor_small n z.natAbs z le_rfl hn hedge
  exact (not_lt_of_ge h) hsmall

theorem mem_visitSet_of_mem_terms {n : ℕ} {z : ℤ} (hz : z ∈ terms n) :
    z ∈ visitSet n := by
  classical
  induction n with
  | zero =>
    have h : z = 0 := by simpa [terms] using hz
    subst z
    exact Finset.mem_image.mpr ⟨0, by simp, by simp [prev,terms]⟩
  | succ n ih =>
    rw [terms_succ] at hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨j,hj,hjz⟩ := Finset.mem_image.mp (ih h)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)), hjz⟩
    · have h' : z = chosen n := by simpa using h
      exact Finset.mem_image.mpr ⟨n+1, by simp, (prev_succ n).trans h'.symm⟩

/-- The actual values strictly preceding sufficiently remote successors preload
every smaller value in their additive sumset with a window of integer cubes. -/
theorem cube_add_subset_visited_before (N M L : ℕ) (m : ℤ) (X : Finset ℤ)
    (hX : ∀ x ∈ X, ∃ j ≤ N, prev j=x ∧ M < (prev (j+1)).natAbs)
    (hsmall : ∀ z ∈ X+cubeInterval m L, z.natAbs ≤ M) :
    X+cubeInterval m L ⊆ visitSet N := by
  intro z hz
  have hzM := hsmall z hz
  obtain ⟨x,hx,w,hw,heq⟩ := Finset.mem_add.mp hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨j,hj,hjx,hsucc⟩ := hX x hx
  have hy : z ∈ terms j := by
    by_cases h0 : u = 0
    · have h : z = prev j := by simpa [h0, hjx] using heq.symm
      exact h ▸ prev_mem j
    · apply preload_cube_neighbour j z (hzM.trans_lt hsucc)
      refine ⟨u.natAbs, Int.natAbs_pos.mpr h0, ?_⟩
      rw [← heq, hjx, show x-(x+u^3) = -(u^3) by ring, abs_neg, abs_pow,
        Int.natCast_natAbs]
  exact mem_visitSet_of_mem_terms (mem_mono hj hy)

end CubeWalkCoverage

end CubeFlatUnit4

/- local dependency: CubeOmissionBudget -/
section CubeFlatUnit5

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

noncomputable def omittedWithin (J : Finset ℤ) : Finset ℤ := by
  classical
  exact J.filter omitted

theorem exists_visit_prefix_for_finite (V : Finset ℤ)
    (hV : ∀ x ∈ V, ¬omitted x) :
    ∃ n, V ⊆ visitSet n := by
  classical
  have he (x : ℤ) (hx : x ∈ V) : ∃ n : ℕ, x ∈ terms n := by
    obtain ⟨n,hn⟩ := not_forall.mp (hV x hx)
    exact ⟨n,not_not.mp hn⟩
  let f : ℤ → ℕ := fun x => if hx : x ∈ V then Classical.choose (he x hx) else 0
  refine ⟨V.sup f, ?_⟩
  intro x hx
  have hF : x∈terms (f x) := by
    unfold f
    rw [dif_pos hx]
    exact Classical.choose_spec (he x hx)
  exact mem_visitSet_of_mem_terms (mem_mono (Finset.le_sup (f := f) hx) hF)

/-- The joint budget for reached integers that are ever visited is a finite
consequence of the same injective successor budget, with no asymptotics. -/
theorem ever_visited_neighbor_budget (M : ℕ) (J : Finset ℤ) :
    ((neighborCover M J) \ omittedWithin (neighborCover M J)).card ≤ 2*M+1 := by
  classical
  let V := (neighborCover M J) \ omittedWithin (neighborCover M J)
  have hV : ∀ x ∈ V, ¬ omitted x := by
    intro x hx hxom
    obtain ⟨hc,hno⟩ := Finset.mem_sdiff.mp hx
    exact hno (Finset.mem_filter.mpr ⟨hc,hxom⟩)
  obtain ⟨n,hs⟩ := exists_visit_prefix_for_finite V hV
  exact (Finset.card_le_card (show V ⊆ visitSet n ∩ neighborCover M J from
    fun x hx => Finset.mem_inter.mpr ⟨hs hx,(Finset.mem_sdiff.mp hx).1⟩)).trans
    (visit_cover_budget M n J)

end CubeWalkCoverage

end CubeFlatUnit5

/- local dependency: CubeOmissionBase -/
section CubeFlatUnit6

namespace CubeWalkCoverage

noncomputable def omissionBand (R : ℕ) : Finset ℤ :=
  omittedWithin (Finset.Icc (-(R:ℤ)) (R:ℤ))

theorem omission_count_base (x : ℤ) (hx : omitted x) (R N : ℕ) (hR : x.natAbs ≤ R) :
    N ≤ (omissionBand (R+N^3)).card+2*R+1 := by
  classical
  let J := Finset.Icc (-(↑(R+N^3):ℤ)) (↑(R+N^3):ℤ)
  let C := neighborCover R J
  have hy (i : ℕ) (hi : i ∈ Finset.range N) : x+((i+1:ℕ):ℤ)^3∈C := by
    have hid : i+1 ≤ N := Finset.mem_range.mp hi
    have hc : ((i+1:ℕ):ℤ)^3 ≤ (N:ℤ)^3 :=
      pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast hid) _
    have hc0 : 0 ≤ ((i+1:ℕ):ℤ)^3 := pow_nonneg (Int.natCast_nonneg _) _
    have hx0 : |x| ≤ (R:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hR
    obtain ⟨hl,hu⟩ := abs_le.mp hx0
    have hJ : x+((i+1:ℕ):ℤ)^3∈J := by
      dsimp [J]
      rw [Finset.mem_Icc]
      push_cast at hc hc0 ⊢
      constructor <;> omega
    apply Finset.mem_filter.mpr
    refine ⟨hJ,x,hR,hx,i+1,by omega,?_⟩
    rw [show x+((i+1:ℕ):ℤ)^3-x=((i+1:ℕ):ℤ)^3 by ring, abs_of_nonneg hc0]
  have hC : N ≤ C.card := by
    rw [← Finset.card_range N]
    apply Finset.card_le_card_of_injOn (f:=fun i : ℕ => x+((i+1:ℕ):ℤ)^3) hy
    intro a _ b _ h
    have hEq : ((a+1:ℕ):ℤ)^3 = ((b+1:ℕ):ℤ)^3 := add_left_cancel h
    have h' : (a+1)^3 = (b+1)^3 := by exact_mod_cast hEq
    have ha : a+1=b+1 := (Nat.pow_left_injective (by decide : 3≠0)) h'
    omega
  have hO : (omittedWithin C).card ≤ (omissionBand (R+N^3)).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzc,hzom⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzc).1,hzom⟩
  have hV := ever_visited_neighbor_budget R J
  have hsum := Finset.card_sdiff_add_card_eq_card
    (show omittedWithin C ⊆ C from Finset.filter_subset _ _)
  change (C \ omittedWithin C).card ≤ 2*R+1 at hV
  omega

end CubeWalkCoverage

end CubeFlatUnit6

/- local dependency: CubeOmissionBandOrder -/
section CubeFlatUnit7

namespace CubeWalkCoverage

theorem mem_omissionBand {x : ℤ} {R : ℕ} :
    x ∈ omissionBand R ↔ x.natAbs ≤ R ∧ omitted x := by
  classical
  unfold omissionBand omittedWithin
  rw [Finset.mem_filter,Finset.mem_Icc]
  rw [← abs_le,← Int.natCast_natAbs]
  norm_cast

theorem omissionBand_mono {R T : ℕ} (h : R ≤ T) : omissionBand R⊆omissionBand T := by
  intro x hx
  obtain ⟨hr,hx'⟩ := mem_omissionBand.mp hx
  exact mem_omissionBand.mpr ⟨hr.trans h,hx'⟩

theorem omitted_source_diff_bound {a b : ℤ} {R : ℕ}
    (ha : a∈omissionBand R) (hb : b∈omissionBand R) : (b-a).natAbs ≤ 2*R := by
  obtain ⟨ha',_⟩ := mem_omissionBand.mp ha
  obtain ⟨hb',_⟩ := mem_omissionBand.mp hb
  have hamm : (a.natAbs:ℤ) ≤ R := by exact_mod_cast ha'
  have hbmm : (b.natAbs:ℤ) ≤ R := by exact_mod_cast hb'
  have hd : ((b-a).natAbs:ℤ) ≤ 2*(R:ℤ) := calc
    ((b-a).natAbs:ℤ)=|b-a| := Int.natCast_natAbs _
    _ ≤ |b|+|a| := by simpa [sub_eq_add_neg] using abs_add_le b (-a)
    _ ≤ 2*(R:ℤ) := by rw [← Int.natCast_natAbs,← Int.natCast_natAbs]; omega
  exact_mod_cast hd

end CubeWalkCoverage

end CubeFlatUnit7

/- local dependency: CubeOmissionGeometry -/
section CubeFlatUnit8

namespace CubeWalkCoverage

/-- Doubled endpoints avoid an unnecessary division in the separation estimate
for greedily translated omission packets. -/
def cubeLower₂ (t : ℤ) : ℤ := 2*t^3-3*t*(t-1)
def cubeUpper₂ (t : ℤ) : ℤ := 2*t^3+3*t*(t-1)

theorem cubeLower₂_mono {t s : ℤ} (ht : 1 ≤ t) (hs : t ≤ s) :
    cubeLower₂ t ≤ cubeLower₂ s := by
  have ht0 : 0 ≤ t := by omega
  have h1 : t-1 ≤ s-1 := by omega
  have h2 : 2*t-1 ≤ 2*s-1 := by omega
  have h₁ : 0 ≤ t-1 := by omega
  have h₂ : 0 ≤ 2*t-1 := by omega
  have hp : t*(t-1) ≤ s*(s-1) := mul_le_mul hs h1 h₁ (ht0.trans hs)
  have hp0 : 0 ≤ t*(t-1) := mul_nonneg ht0 h₁
  have hp' : t*(t-1)*(2*t-1) ≤ s*(s-1)*(2*s-1) :=
    mul_le_mul hp h2 h₂ (mul_nonneg (ht0.trans hs) (h₁.trans h1))
  calc
    cubeLower₂ t = t*(t-1)*(2*t-1)+2*t := by unfold cubeLower₂; ring
    _ ≤ s*(s-1)*(2*s-1)+2*s := add_le_add hp' (by omega)
    _ = cubeLower₂ s := by unfold cubeLower₂; ring

theorem cube_interval_gap {t s : ℤ} (ht : 1 ≤ t) (hs : t<s) :
    cubeUpper₂ t < cubeLower₂ s := by
  have hnext : cubeLower₂ (t+1) - cubeUpper₂ t = 6*t+2 := by
    unfold cubeUpper₂ cubeLower₂
    ring
  have h0 : cubeUpper₂ t < cubeLower₂ (t+1) := by omega
  exact h0.trans_le (cubeLower₂_mono (by omega) (by omega))

theorem translated_cube_packets_disjoint {t s x y : ℤ}
    (ht : 1 ≤ t) (hs : t<s)
    (hx : |2*x| ≤ 3*t*(t-1)) (hy : |2*y| ≤ 3*s*(s-1)) :
    x+t^3 ≠ y+s^3 := by
  obtain ⟨_, hx⟩ := abs_le.mp hx
  obtain ⟨hy,_⟩ := abs_le.mp hy
  have hupper : 2*(x+t^3) ≤ cubeUpper₂ t := by unfold cubeUpper₂; linarith only [hx]
  have hlower : cubeLower₂ s ≤ 2*(y+s^3) := by unfold cubeLower₂; linarith only [hy]
  have hh := hupper.trans_lt ((cube_interval_gap ht hs).trans_le hlower)
  intro he
  rw [he] at hh
  exact (lt_irrefl _) hh

end CubeWalkCoverage

end CubeFlatUnit8

/- local dependency: CubeOmissionRadius -/
section CubeFlatUnit9

namespace CubeWalkCoverage

def omissionRadius (t : ℤ) : ℤ := (3*t*(t-1))/2

theorem omission_radius_double (t : ℤ) : 2*omissionRadius t=3*t*(t-1) := by
  unfold omissionRadius
  have hr : (3*t*(t-1)) % 2 = 0 := by
    have hcases : t%2=0 ∨ t%2=1 := by omega
    rcases hcases with h|h
    · rw [Int.mul_emod (3*t), Int.mul_emod 3, h]
      norm_num
    · have h' : (t-1)%2=0 := by omega
      rw [Int.mul_emod (3*t),h',mul_zero,Int.zero_emod]
  simpa [hr] using Int.mul_ediv_add_emod (3*t*(t-1)) 2

theorem omission_radius_nonneg {t : ℤ} (ht : 1 ≤ t) : 0 ≤ omissionRadius t := by
  unfold omissionRadius
  exact Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by decide)

theorem exact_cube_gaps (t : ℤ) :
    ((t+1)^3-omissionRadius (t+1))-(t^3+omissionRadius t)-1=3*t := by
  have hr := omission_radius_double t
  have hs := omission_radius_double (t+1)
  nlinarith only [hr,hs]

theorem exact_cube_interval_len {t : ℤ} (ht : 1 ≤ t) :
    (Finset.Icc (t^3-omissionRadius t) (t^3+omissionRadius t)).card =
      (3*t*(t-1)+1).toNat := by
  rw [Int.card_Icc]
  have hr := omission_radius_double t
  congr 1
  omega

theorem omission_radius_le {t s : ℤ} (ht : 1 ≤ t) (h : t ≤ s) :
    omissionRadius t ≤ omissionRadius s := by
  have h0 : 0 ≤ s := by omega
  have h1 : 0 ≤ t-1 := by omega
  have h' : t-1 ≤ s-1 := by omega
  have hm := mul_le_mul h h' h1 h0
  have hx := omission_radius_double t
  have hy := omission_radius_double s
  have he : (3*t*(t-1):ℤ)=3*(t*(t-1)) := by ring
  have hf : (3*s*(s-1):ℤ)=3*(s*(s-1)) := by ring
  omega

end CubeWalkCoverage

end CubeFlatUnit9

/- local dependency: CubeOmissionPackets -/
section CubeFlatUnit10

namespace CubeWalkCoverage

def radiusNat (t : ℤ) : ℕ := (omissionRadius t).toNat

noncomputable def packet (t : ℤ) (sign : Bool) : Finset ℤ :=
  (omissionBand (radiusNat t)).image
    (fun x => if sign then x+t^3 else x-t^3)

theorem packet_card (t : ℤ) (s : Bool) :
    (packet t s).card=(omissionBand (radiusNat t)).card := by
  unfold packet
  apply Finset.card_image_of_injective
  intro a b h
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> omega

theorem ordered_delta_in_packet (t : ℤ) (ht : 1 ≤ t) {x : ℤ}
    (hx:x∈omissionBand (radiusNat t)) :
    |2*x| ≤ 3*t*(t-1) := by
  obtain ⟨hxa,_⟩ := mem_omissionBand.mp hx
  have h : (x.natAbs:ℤ) ≤ (radiusNat t:ℤ) := by exact_mod_cast hxa
  rw [Int.natCast_natAbs, show (radiusNat t:ℤ)=omissionRadius t
    from Int.toNat_of_nonneg (omission_radius_nonneg ht)] at h
  rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2),←omission_radius_double]
  exact mul_le_mul_of_nonneg_left h (by decide)

theorem packet_positive {t : ℤ} (ht : 1 ≤ t) {a : ℤ} (ha : a∈packet t true) :
    0<a := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  change 0<x+t^3
  have hbound := (abs_le.mp (ordered_delta_in_packet t ht hx)).1
  have hpos : 0 < (2*t-3)*(t-1)*t+2*t^2 := by
    by_cases h : t=1
    · simp [h]
    · have h2 : 0 ≤ 2*t-3 := by omega
      have h30 : 0≤ (2*t-3)*(t-1)*t :=
        mul_nonneg (mul_nonneg h2 (by omega)) (by omega)
      have ht0 : 0<t := by omega
      have hpp : 0<2*t^2 := mul_pos (by decide) (pow_pos ht0 2)
      exact add_pos_of_nonneg_of_pos h30 hpp
  have hiden : (2*t-3)*(t-1)*t+2*t^2 = 2*t^3-3*t*(t-1) := by ring
  rw [hiden] at hpos
  nlinarith only [hpos,hbound]

theorem packet_negative {t : ℤ} (ht : 1 ≤ t) {a : ℤ} (ha : a∈packet t false) :
    a<0 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  change x-t^3<0
  -- use the geometric part of positivity applied to the opposite offset, not omission symmetry
  have hbound := (abs_le.mp (ordered_delta_in_packet t ht hx)).2
  have hpos : 0 < (2*t-3)*(t-1)*t+2*t^2 := by
    by_cases h : t=1
    · simp [h]
    · have h2 : 0 ≤ 2*t-3 := by omega
      have h30 : 0≤ (2*t-3)*(t-1)*t :=
        mul_nonneg (mul_nonneg h2 (by omega)) (by omega)
      have hpp : 0<2*t^2 := mul_pos (by decide) (pow_pos (by omega) 2)
      exact add_pos_of_nonneg_of_pos h30 hpp
  have hiden : (2*t-3)*(t-1)*t+2*t^2 = 2*t^3-3*t*(t-1) := by ring
  rw [hiden] at hpos
  nlinarith only [hpos,hbound]

theorem ordered_packet_disjoint {t u : ℤ} (ht : 1 ≤ t) (htu : t<u) (s : Bool) :
    Disjoint (packet t s) (packet u s) := by
  classical
  rw [Finset.disjoint_left]
  intro z hzt hzu
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hzt
  obtain ⟨y,hy,hf⟩ := Finset.mem_image.mp hzu
  have hu : 1 ≤ u := by omega
  have hbx := ordered_delta_in_packet t ht hx
  have hby := ordered_delta_in_packet u hu hy
  cases s
  · have hEq : -x+t^3= -y+u^3 := by
      change x-t^3=z at he
      change y-u^3=z at hf
      omega
    apply translated_cube_packets_disjoint ht htu
      (x := -x) (y := -y) ?_ ?_ hEq
    · rw [show 2*(-x)=-(2*x) by ring,abs_neg]; exact hbx
    · rw [show 2*(-y)=-(2*y) by ring,abs_neg]; exact hby
  · exact translated_cube_packets_disjoint ht htu hbx hby (he.trans hf.symm)

theorem opposite_packet_disjoint {t u : ℤ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    Disjoint (packet t true) (packet u false) := by
  rw [Finset.disjoint_left]
  intro z hb hc
  exact (not_lt_of_ge (packet_positive ht hb).le) (packet_negative hu hc)

end CubeWalkCoverage

end CubeFlatUnit10

/- local dependency: CubeOmissionPacketBudget -/
section CubeFlatUnit11

namespace CubeWalkCoverage

theorem packet_within_cube_step {t : ℤ} (ht : 1 ≤ t) (s : Bool)
    {y : ℤ} (hy : y∈packet t s) :
    |y| ≤ (t+1)^3 := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hy
  obtain ⟨hl,hu⟩ := abs_le.mp (ordered_delta_in_packet t ht hx)
  have hdelta : 0 ≤ (t+1)^3-t^3 := by
    have h0 : 0 ≤ t := by omega
    exact sub_nonneg.mpr (pow_le_pow_left₀ h0 (by omega) _)
  cases s
  · change x-t^3=y at he
    have hn : y<0 := packet_negative ht hy
    rw [abs_of_neg hn,←he]
    have hp : 0 ≤ t^2 := sq_nonneg _
    nlinarith only [hl,ht,hp]
  · change x+t^3=y at he
    have hn : 0 ≤ y := (packet_positive ht hy).le
    rw [abs_of_nonneg hn,←he]
    have hp : 0 ≤ t^2 := sq_nonneg _
    nlinarith only [hu,ht,hp]

theorem packet_subset_bounded_neighbors (M R : ℕ) (t : ℤ) (s : Bool)
    (ht : 1 ≤ t) (hM : radiusNat t ≤ M) (hR : (t+1)^3 ≤ (R:ℤ)) :
    packet t s⊆neighborCover M (Finset.Icc (-(R:ℤ)) (R:ℤ)) := by
  intro z hz
  have hzb := abs_le.mp ((packet_within_cube_step ht s hz).trans hR)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
  obtain ⟨hn,ho⟩ := mem_omissionBand.mp hy
  have ht0 : 0<t := by omega
  have hc : 0 ≤ t^3 := pow_nonneg ht0.le 3
  have htn : (t.natAbs:ℤ)=t := Int.natAbs_of_nonneg ht0.le
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr hzb,y,hn.trans hM,ho,t.natAbs,Int.natAbs_pos.mpr ht0.ne',?_⟩
  rw [htn]
  cases s
  · change y-t^3=z at he
    rw [←he,show y-t^3-y=-(t^3) by ring,abs_neg,abs_of_nonneg hc]
  · change y+t^3=z at he
    rw [←he,show y+t^3-y=t^3 by ring,abs_of_nonneg hc]

/-- Any finite disjoint family of genuine omission packets pays one
joint budget, not one cost per source, and loses no other mass. -/
theorem packet_union_omission_bound (M R : ℕ) (U : Finset ℤ)
    (hU : U ⊆ neighborCover M (Finset.Icc (-(R:ℤ)) (R:ℤ))) :
    U.card ≤ (omissionBand R).card+2*M+1 := by
  classical
  let C := neighborCover M (Finset.Icc (-(R:ℤ)) (R:ℤ))
  have hC : omittedWithin C⊆omissionBand R := by
    intro z hz
    obtain ⟨hz',hom⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,hom⟩
  have he := Finset.card_sdiff_add_card_eq_card
    (show omittedWithin C⊆C from Finset.filter_subset _ _)
  have hb := ever_visited_neighbor_budget M (Finset.Icc (-(R:ℤ)) (R:ℤ))
  change (C \ omittedWithin C).card ≤ 2*M+1 at hb
  have hs := Finset.card_le_card hU
  change U.card ≤ C.card at hs
  have hm := Finset.card_le_card hC
  omega

end CubeWalkCoverage

end CubeFlatUnit11

/- local dependency: CubeOmissionAggregate -/
section CubeFlatUnit12

namespace CubeWalkCoverage

/-- Exact summed mass over both signs; the one successor budget is paid once
for the full disjoint grid. -/
theorem omitted_grid_summed_mass (T : Finset ℤ) (M R : ℕ)
    (hT : ∀ t∈T, 1 ≤ t)
    (hM : ∀ t∈T, radiusNat t ≤ M)
    (hR : ∀ t∈T, (t+1)^3 ≤ (R:ℤ)) :
    2*(∑ t ∈ T, (omissionBand (radiusNat t)).card)
      ≤ (omissionBand R).card+2*M+1 := by
  classical
  let I : Finset (ℤ×Bool) := T ×ˢ Finset.univ
  let f := fun ts : ℤ×Bool => packet ts.1 ts.2
  have hDis : (I : Set (ℤ×Bool)).PairwiseDisjoint f := by
    intro a ha b hb hab
    obtain ⟨ta,sa⟩ := a
    obtain ⟨tb,sb⟩ := b
    have hta := hT ta (Finset.mem_product.mp ha).1
    have htb := hT tb (Finset.mem_product.mp hb).1
    change Disjoint (packet ta sa) (packet tb sb)
    cases sa <;> cases sb
    · have ht : ta≠tb := fun h => hab (Prod.ext h rfl)
      rcases lt_or_gt_of_ne ht with h|h
      · exact ordered_packet_disjoint hta h false
      · exact (ordered_packet_disjoint htb h false).symm
    · exact (opposite_packet_disjoint htb hta).symm
    · exact opposite_packet_disjoint hta htb
    · have ht : ta≠tb := fun h => hab (Prod.ext h rfl)
      rcases lt_or_gt_of_ne ht with h|h
      · exact ordered_packet_disjoint hta h true
      · exact (ordered_packet_disjoint htb h true).symm
  let U := I.disjiUnion f hDis
  have hSub : U ⊆ neighborCover M (Finset.Icc (-(R:ℤ)) (R:ℤ)) := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := Finset.mem_disjiUnion.mp hz
    have hat := (Finset.mem_product.mp ha).1
    exact packet_subset_bounded_neighbors M R a.1 a.2 (hT _ hat) (hM _ hat) (hR _ hat) hza
  have hc := packet_union_omission_bound M R U hSub
  have hs : U.card = 2*(∑ t ∈ T, (omissionBand (radiusNat t)).card) := by
    unfold U
    rw [Finset.card_disjiUnion,show I=T ×ˢ Finset.univ from rfl,Finset.sum_product]
    have hBool (t : ℤ) : (∑ s : Bool, (f (t,s)).card) =
        2*(omissionBand (radiusNat t)).card := by
      rw [Fintype.univ_bool, Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp [f]
      rw [packet_card,packet_card,two_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => hBool t)

  rwa [hs] at hc

end CubeWalkCoverage

end CubeFlatUnit12

/- local dependency: CubeOmissionCubeRoot -/
section CubeFlatUnit13

namespace CubeWalkCoverage

theorem exists_cube_scale (T : ℕ) :
    ∃ N : ℕ, N^3 ≤ T ∧ T<(N+1)^3 := by
  have he : ∃ n:ℕ, T<n^3 := by
    refine ⟨T+1,?_⟩
    have h : T+1 ≤ (T+1)^3 := by
      conv_lhs => rw [←pow_one (T+1)]
      exact Nat.pow_le_pow_right (Nat.zero_lt_succ T) (by decide)
    omega
  obtain hn := Nat.find_spec he
  have hnp : 0<Nat.find he := by
    by_contra! h
    have hz : Nat.find he=0 := by omega
    rw [hz] at hn
    omega
  refine ⟨Nat.find he-1,?_ , ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min he (by omega))
  · rw [show Nat.find he-1+1=Nat.find he by omega]
    exact hn

theorem upper_packet_radius {t : ℤ} (N : ℕ) (ht : 1 ≤ t) (hN : t ≤ (N:ℤ)) :
    radiusNat t ≤ 2*N^2 := by
  have h := omission_radius_double t
  have hpos := omission_radius_nonneg ht
  have hr : (radiusNat t:ℤ) = omissionRadius t := Int.toNat_of_nonneg hpos
  have ht2 : t^2 ≤ (N:ℤ)^2 := pow_le_pow_left₀ (by omega) hN 2
  have hRn : (radiusNat t:ℤ) ≤ 2*(N:ℤ)^2 := by rw [hr]; nlinarith only [h,ht2,ht]
  exact_mod_cast hRn

theorem floor_sqrt_radius_big (N : ℕ) (hN : 4 ≤ N) :
    N ≤ 8*(radiusNat (N.sqrt:ℤ)) := by
  have hs : 2 ≤ N.sqrt := by
    have hb := Nat.lt_succ_sqrt N
    by_contra! h
    have hh : N.sqrt+1 ≤ 2 := by omega
    have hl : (N.sqrt+1)*(N.sqrt+1) ≤ 4 :=
      Nat.mul_le_mul hh hh
    have hx := hb.trans_le hl
    omega
  have hs' : (2:ℤ) ≤ N.sqrt := by exact_mod_cast hs
  have hs0 : (0:ℤ) ≤ N.sqrt := by omega
  have h := omission_radius_double (N.sqrt:ℤ)
  have hr : (radiusNat (N.sqrt:ℤ):ℤ) = omissionRadius (N.sqrt:ℤ) :=
    Int.toNat_of_nonneg (omission_radius_nonneg (by omega))
  have hN2 : (N:ℤ)<((N.sqrt:ℤ)+1)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.lt_succ_sqrt N
  have hSq : ((N.sqrt:ℤ)-2)*(N.sqrt:ℤ) ≥ 0 := mul_nonneg (by omega) hs0
  have hR : (N:ℤ) ≤ 8*(radiusNat (N.sqrt:ℤ):ℤ) := by
    rw [hr]
    nlinarith only [h,hN2,hSq,hs']
  exact_mod_cast hR

end CubeWalkCoverage

end CubeFlatUnit13

/- local dependency: CubeOmissionTiling -/
section CubeFlatUnit14

namespace CubeWalkCoverage

/-- Sum of doubled-radius integer packet sizes. Only a linear gap per
cubic center is lost compared with the telescoping cubic intervals. -/
theorem cube_packet_lengths_exact (a : ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (2*omissionRadius (a+(j:ℤ))+1)) +
      ∑ j ∈ Finset.range k, 6*(a+(j:ℤ)) =
      (a+(k:ℤ))^3-a^3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ht := omission_radius_double (a+(k:ℤ))
    have hh :
      2*omissionRadius (a+(k:ℤ))+1+6*(a+(k:ℤ)) =
      (a+((k+1:ℕ):ℤ))^3-(a+(k:ℤ))^3 := by
      rw [ht]
      push_cast
      ring
    linarith only [ih,hh]

theorem cube_packet_missing_bound (a : ℤ) (k : ℕ) :
    (a+(k:ℤ))^3-a^3 - 6*(k:ℤ)*(a+(k:ℤ)) ≤
      ∑ j ∈ Finset.range k, (2*omissionRadius (a+(j:ℤ))+1) := by
  have hh := cube_packet_lengths_exact a k
  have h :
      (∑ j ∈ Finset.range k, 6*(a+(j:ℤ))) ≤ ∑ _j ∈ Finset.range k, 6*(a+(k:ℤ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    omega
  have h' : (∑ _j ∈ Finset.range k, 6*(a+(k:ℤ)))=6*(k:ℤ)*(a+(k:ℤ)) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [h'] at h
  linarith only [h,hh]

end CubeWalkCoverage

end CubeFlatUnit14

/- local dependency: CubeOmissionGridScale -/
section CubeFlatUnit15

namespace CubeWalkCoverage

theorem cube_grid_width_lower (N a : ℕ) (hN : 1 ≤ N)
    (h₀ : 1 ≤ a) (ha : a ≤ N) (hsmall : a^3 ≤ N^2)
    (T : ℕ) (hT : T<(N+1)^3) :
    (T:ℤ)-14*(N:ℤ)^2 ≤
      ∑ j ∈ Finset.range (N-a), (2*omissionRadius ((a:ℤ)+(j:ℤ))+1) := by
  have hdecomp : (a:ℤ)+((N-a:ℕ):ℤ)= (N:ℤ) := by omega
  have hshort := cube_packet_missing_bound (a:ℤ) (N-a)
  rw [hdecomp] at hshort
  have hm : (((N-a):ℕ):ℤ)*(N:ℤ) ≤ (N:ℤ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have hgap : (T:ℤ) ≤ (N:ℤ)^3+7*(N:ℤ)^2 := by
    have ht : (T:ℤ)<((N:ℤ)+1)^3 := by exact_mod_cast hT
    have hn : (1:ℤ) ≤ N := by exact_mod_cast hN
    have hn' : (N:ℤ) ≤ (N:ℤ)^2 := by
      have h := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg N)
      simpa [pow_two] using h
    nlinarith only [ht,hn,hn']
  have hsm : (a:ℤ)^3 ≤ (N:ℤ)^2 := by exact_mod_cast hsmall
  linarith only [hshort,hm,hgap,hsm]

/-- The convenient start parameter for the almost-tile is floor(sqrt N). -/
theorem sqrt_start_packet_ok (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ N.sqrt ∧ N.sqrt ≤ N ∧ N.sqrt^3 ≤ N^2 := by
  have hm := Nat.sqrt_le_self N
  have hs : N.sqrt^2 ≤ N := by rw [pow_two]; exact Nat.sqrt_le N
  refine ⟨?_,hm,?_⟩
  · have hh := Nat.lt_succ_sqrt N
    by_contra! h
    have h0 : N.sqrt=0 := by omega
    rw [h0] at hh
    omega
  · rw [pow_succ]
    exact (Nat.mul_le_mul hs hm).trans_eq (by ring)

end CubeWalkCoverage

end CubeFlatUnit15

/- local dependency: CubeOmissionGridArithmetic -/
section CubeFlatUnit16

namespace CubeWalkCoverage

/-- Normalize the exact cardinality budget and width defect
at a scale T with N³≤T. -/
theorem grid_density_arithmetic (T N M F : ℕ) (d : ℝ)
    (hN : 1 ≤ N) (hT : N^3 ≤ T) (hM : M ≤ 2*N^2) (hd : 0 ≤ d)
    (hSum : 2*((T:ℝ)-14*(N:ℝ)^2)*d ≤ (F:ℝ)+2*(M:ℝ)+1) :
    (1-20/(N:ℝ))*d-20/(N:ℝ) ≤ (F:ℝ)/(2*(T:ℝ)+1) := by
  let n : ℝ := N
  let t : ℝ := T
  change 2*(t-14*n^2)*d ≤ (F:ℝ)+2*(M:ℝ)+1 at hSum
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have ht : n^3 ≤ t := by dsimp [n,t]; exact_mod_cast hT
  have hm : (M:ℝ) ≤ 2*n^2 := by dsimp [n]; exact_mod_cast hM
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hmass : n*(28*n^2+1) ≤ 20*(2*t+1) := by
    have hp : 0 ≤ n*(n-1) := mul_nonneg hn0.le (by linarith only [hn])
    have hpp : 0 ≤ n^2*(n-1) := mul_nonneg (sq_nonneg _) (by linarith only [hn])
    nlinarith only [hn,ht,hp,hpp]
  have hcost : n*(2*(M:ℝ)+1) ≤ 20*(2*t+1) := by
    have hmul := mul_le_mul_of_nonneg_left hm hn0.le
    have hq := mul_le_mul_of_nonneg_left (show 2*(M:ℝ)+1 ≤ 28*n^2+1 by nlinarith only [hm,sq_nonneg n]) hn0.le
    exact hq.trans hmass
  let a : ℝ := 20/n
  have hden : 0<2*t+1 := by linarith only [ht0]
  have hf1 : 28*n^2+1 ≤ a*(2*t+1) := by
    unfold a
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn0).mpr
    simpa [mul_comm (28*n^2+1) n] using hmass
  have hf2 : 2*(M:ℝ)+1 ≤ a*(2*t+1) := by
    unfold a
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn0).mpr
    simpa [mul_comm (2*(M:ℝ)+1) n] using hcost
  have hwidth : (1-a)*(2*t+1) ≤ 2*(t-14*n^2) := by
    nlinarith only [hf1]
  change (1-a)*d-a ≤ (F:ℝ)/(2*t+1)
  apply (le_div_iff₀ hden).mpr
  calc
    ((1-a)*d-a)*(2*t+1) = (1-a)*(2*t+1)*d-a*(2*t+1) := by ring
    _ ≤ 2*(t-14*n^2)*d-(2*(M:ℝ)+1) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hwidth hd) hf2
    _ ≤ (F:ℝ) := by linarith only [hSum]
end CubeWalkCoverage

end CubeFlatUnit16

/- local dependency: CubeOmissionEnergy -/
section CubeFlatUnit17

open scoped Pointwise
namespace CubeWalkCoverage

private def collisionCount (B : Finset ℤ) (a b : ℤ) : ℕ :=
  ((B ×ˢ B).filter fun cd => a+cd.1=b+cd.2).card

theorem sumset_energy_from_collision_cap (A B : Finset ℤ) (K : ℕ)
    (hc : ∀ a∈A, ∀ b∈A, a≠b → collisionCount B a b ≤ K) :
    A.card^2*B.card^2 ≤ (A+B).card*(A.card*B.card + A.card^2*K) := by
  classical
  have hdiag (a : ℤ) : collisionCount B a a = B.card := by
    unfold collisionCount
    have he : (B ×ˢ B).filter (fun cd => a+cd.1=a+cd.2) =
        B.image (fun c => (c,c)) := by
      ext cd
      rcases cd with ⟨x,y⟩
      simp only [Finset.mem_filter,Finset.mem_product,add_left_cancel_iff,
        Finset.mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx,_⟩,rfl⟩
        exact ⟨x,hx,rfl,rfl⟩
      · rintro ⟨z,hz,rfl,rfl⟩
        exact ⟨⟨hz,hz⟩,rfl⟩
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have hE : Finset.addEnergy A B = ∑ ab ∈ A ×ˢ A, collisionCount B ab.1 ab.2 := by
    unfold Finset.addEnergy collisionCount
    let Q := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter
      (fun p : (ℤ×ℤ)×(ℤ×ℤ) => p.1.1+p.2.1=p.1.2+p.2.2)
    change Q.card = _
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=Prod.fst) (t:=A ×ˢ A)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    apply Finset.sum_congr rfl
    intro p hp
    have hEq : (Q.filter (fun x => x.1=p)) =
      ((B ×ˢ B).filter fun cd => p.1+cd.1=p.2+cd.2).image (fun cd => (p,cd)) := by
      ext item
      rcases item with ⟨ab,cd⟩
      simp only [Q, Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_,hcd⟩,hcoll⟩,rfl⟩
        exact ⟨cd,⟨hcd,hcoll⟩,rfl,rfl⟩
      · rintro ⟨z,⟨hcd,hcoll⟩,rfl,rfl⟩
        exact ⟨⟨⟨Finset.mem_product.mp hp,hcd⟩,hcoll⟩,rfl⟩
    rw [hEq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  let diagTerm := fun p : ℤ×ℤ => if p.1=p.2 then B.card else 0
  have htot : (∑ ab ∈ A ×ˢ A, diagTerm ab) = A.card*B.card := by
    rw [Finset.sum_product]
    apply Eq.trans (Finset.sum_congr rfl (g:=fun _ => B.card) ?_)
    · simp
    · intro a ha
      simp [diagTerm,ha]
  have hE' : Finset.addEnergy A B ≤ A.card*B.card + A.card^2*K := by
    rw [hE]
    calc
      _ ≤ ∑ ab ∈ A ×ˢ A, (diagTerm ab+K) := by
        apply Finset.sum_le_sum
        intro ab hab
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
        by_cases h : ab.1=ab.2
        · simp [diagTerm,h,hdiag]
        · simpa [diagTerm,h] using hc _ ha _ hb h
      _ = _ := by rw [Finset.sum_add_distrib,htot]; simp [pow_two]
  exact (Finset.le_card_add_mul_addEnergy A B).trans (Nat.mul_le_mul_left _ hE')

end CubeWalkCoverage

end CubeFlatUnit17

/- local dependency: CubeOmissionCollisions -/
section CubeFlatUnit18

namespace CubeWalkCoverage

/-- For positive cube inputs there is *at most one* representation of a
nonzero difference for each signed difference of the inputs. -/
theorem positive_cube_difference_unique (a b c d : ℤ)
    (ha : 0<a) (hd : 0<d) (hs : a-b=c-d) (hneq : a-b≠0)
    (hΔ : a^3-b^3=c^3-d^3) : a=c ∧ b=d := by
  let s := a-b
  have hab : a=b+s := by dsimp [s]; ring
  have hcd : c=d+s := by dsimp [s]; omega
  have hprod : (3*s)*(b-d)*(a+d)=0 := by
    calc
      _ = (b+s)^3-b^3-((d+s)^3-d^3) := by rw [hab]; ring
      _ = 0 := by rwa [← hab,← hcd,sub_eq_zero]
  have hs0 : s≠0 := hneq
  have had : a+d≠0 := ne_of_gt (add_pos ha hd)
  have h3s : 3*s≠0 := mul_ne_zero (by decide) hs0
  have hbd : b=d := sub_eq_zero.mp (by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right had)).resolve_left h3s)
  exact ⟨by omega,hbd⟩

/-- An input difference divides the difference of the corresponding cubes. -/
theorem input_difference_dvd_cube_difference (a b : ℤ) :
    a-b ∣ a^3-b^3 := by
  refine ⟨a^2+a*b+b^2,?_⟩
  ring

end CubeWalkCoverage

end CubeFlatUnit18

/- local dependency: CubeOmissionDivisors -/
section CubeFlatUnit19

namespace CubeWalkCoverage

/-- Collision count controlled by signed divisors of a nonzero translation,
for any finite set of positive cube roots. -/
theorem cube_difference_count (S : Finset ℤ) (δ : ℤ) (hδ : δ≠0)
    (hS : ∀ x∈S, 0<x) :
    ((S ×ˢ S).filter (fun pq => pq.1^3-pq.2^3=δ)).card ≤
      2*δ.natAbs.divisors.card := by
  classical
  let D := δ.natAbs.divisors
  let T := D.image (fun n : ℕ => (n:ℤ)) ∪ D.image (fun n : ℕ => -(n:ℤ))
  let V := (S ×ˢ S).filter (fun pq => pq.1^3-pq.2^3=δ)
  have hδn : δ.natAbs ≠ 0 := by
    intro hh
    exact hδ (Int.natAbs_eq_zero.mp hh)
  have hMap (x : ℤ×ℤ) (hx : x∈V) : x.1-x.2∈T := by
    obtain ⟨_,het⟩ := Finset.mem_filter.mp hx
    have hv : x.1-x.2 ∣ δ := het ▸ input_difference_dvd_cube_difference x.1 x.2
    obtain ⟨k,hk⟩ := hv
    have hn : (x.1-x.2).natAbs∈D := by
      apply Nat.mem_divisors.mpr
      refine ⟨⟨k.natAbs,?_⟩,hδn⟩
      rw [← Int.natAbs_mul,← hk]
    apply Finset.mem_union.mpr
    by_cases hsign : 0 ≤ x.1-x.2
    · exact Or.inl (Finset.mem_image.mpr ⟨_,hn,Int.natAbs_of_nonneg hsign⟩)
    · apply Or.inr
      apply Finset.mem_image.mpr
      refine ⟨_,hn,?_⟩
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign),neg_neg]
  have hi : V.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (f:=fun x : ℤ×ℤ => x.1-x.2) hMap
    intro x hx y hy he
    obtain ⟨hxm,hxe⟩ := Finset.mem_filter.mp hx
    obtain ⟨hym,hye⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx1,_⟩ := Finset.mem_product.mp hxm
    obtain ⟨_,hy2⟩ := Finset.mem_product.mp hym
    have hn : x.1-x.2 ≠ 0 := by
      intro h
      have q := sub_eq_zero.mp h
      rw [q,sub_self] at hxe
      exact hδ hxe.symm
    obtain ⟨ha,hb⟩ := positive_cube_difference_unique x.1 x.2 y.1 y.2
      (hS _ hx1) (hS _ hy2) he hn (hxe.trans hye.symm)
    exact Prod.ext ha hb
  refine hi.trans ?_
  calc
    T.card ≤ (D.image (fun n : ℕ => (n:ℤ))).card +
        (D.image (fun n : ℕ => -(n:ℤ))).card := Finset.card_union_le _ _
    _ ≤ D.card+D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by change D.card+D.card=2*D.card; omega

end CubeWalkCoverage

end CubeFlatUnit19

/- local dependency: CubeOmissionEnergyJoin -/
section CubeFlatUnit20

open scoped Pointwise
namespace CubeWalkCoverage

theorem cube_sumset_quadratic_energy_bound (A S : Finset ℤ) (K : ℕ)
    (hS : ∀ x∈S, 0<x)
    (hK : ∀ a∈A, ∀ b∈A, a≠b → 2*(b-a).natAbs.divisors.card ≤ K) :
    A.card^2*S.card^2 ≤
      (A+S.image (fun t => t^3)).card*(A.card*S.card+A.card^2*K) := by
  let B := S.image (fun t => t^3)
  have hIc : Set.InjOn (fun x : ℤ => x^3) S := by
    intro x hx y hy h
    have h1 : 0 ≤ x := (hS x hx).le
    have h2 : 0 ≤ y := (hS y hy).le
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 3≠0) h2 h.le)
      (le_of_pow_le_pow_left₀ (by decide : 3≠0) h1 h.ge)
  have hCB : B.card=S.card := Finset.card_image_of_injOn hIc
  have hBound (a : ℤ) (ha : a∈A) (b : ℤ) (hb : b∈A) (hab : a≠b) :
      ((B ×ˢ B).filter fun cd => a+cd.1=b+cd.2).card ≤ K := by
    let V := (S ×ˢ S).filter (fun pq => pq.1^3-pq.2^3=b-a)
    let f := fun pq : ℤ×ℤ => (pq.1^3,pq.2^3)
    have hs : (B ×ˢ B).filter (fun cd => a+cd.1=b+cd.2) ⊆ V.image f := by
      intro cd hcd
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hcd
      obtain ⟨hc,hd⟩ := Finset.mem_product.mp hh
      obtain ⟨p,hp,hpc⟩ := Finset.mem_image.mp hc
      obtain ⟨q,hq,hqd⟩ := Finset.mem_image.mp hd
      refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩,?_⟩
      · change p^3-q^3=b-a
        omega
      · exact Prod.ext hpc hqd
    apply ((Finset.card_le_card hs).trans Finset.card_image_le).trans
    apply (cube_difference_count S (b-a) (sub_ne_zero.mpr hab.symm) hS).trans
    exact hK a ha b hb hab
  have h := sumset_energy_from_collision_cap A B K hBound
  rwa [hCB] at h

end CubeWalkCoverage

end CubeFlatUnit20

/- local dependency: CubeOmissionScalar -/
section CubeFlatUnit21

namespace CubeWalkCoverage

/-- Integer bootstrap form of the energy estimate, avoiding real division
and two floor/min branch cases. -/
theorem energy_count_at_least (A B K U L : ℕ)
    (hA : 0<A) (hB : 0<B) (hE : A^2*B^2 ≤ U*(A*B+A^2*K))
    (h₁ : 2*L ≤ A*B) (h₂ : 2*L*K ≤ B^2) : L ≤ U := by
  let C := A*B+A^2*K
  have hpos : 0<C := by dsimp [C]; positivity
  have ha := Nat.mul_le_mul_right (A*B) h₁
  have hb := Nat.mul_le_mul_right (A^2) h₂
  have hsum := Nat.add_le_add ha hb
  have hleft : (2*L)*(A*B)+(2*L*K)*A^2 = 2*(L*C) := by dsimp [C]; ring
  have hright : (A*B)*(A*B)+B^2*A^2 = 2*(A^2*B^2) := by ring
  rw [hleft,hright] at hsum
  have hx : L*C ≤ A^2*B^2 := Nat.le_of_mul_le_mul_left hsum (by decide)
  exact Nat.le_of_mul_le_mul_right (hx.trans hE) hpos

end CubeWalkCoverage

end CubeFlatUnit21

/- local dependency: CubeOmissionSumset -/
section CubeFlatUnit22

open scoped Pointwise
namespace CubeWalkCoverage

noncomputable def posCubeRoots (N : ℕ) : Finset ℤ := Finset.Icc 1 (N:ℤ)

theorem posCubeRoots_card (N : ℕ) : (posCubeRoots N).card = N := by
  unfold posCubeRoots
  rw [Int.card_Icc]
  simp

/-- Combine the joint visited-neighbor budget with cube energy in exact
integer cardinalities. Analytic divisor power bounds are a separate input. -/
theorem omission_count_bootstrap (M N K L : ℕ)
    (hM : (omissionBand M).Nonempty) (hN : 0 < N)
    (hK : ∀ a∈omissionBand M, ∀ b∈omissionBand M, a≠b →
      2*(b-a).natAbs.divisors.card ≤ K)
    (h1 : 2*L ≤ (omissionBand M).card*N) (h2 : 2*L*K ≤ N^2) :
    L ≤ (omissionBand (M+N^3)).card+2*M+1 := by
  classical
  let A := omissionBand M
  let S := posCubeRoots N
  let B := S.image (fun t => t^3)
  let J := Finset.Icc (-(↑(M+N^3):ℤ)) (↑(M+N^3):ℤ)
  let C := neighborCover M J
  have hS : ∀ t∈S, 0<t := by
    intro t ht
    have hl := (Finset.mem_Icc.mp ht).1
    omega
  have hC : A+B ⊆ C := by
    intro z hz
    obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ham,hao⟩ := Finset.mem_filter.mp ha
    obtain ⟨hal,hau⟩ := Finset.mem_Icc.mp ham
    obtain ⟨htl,htu⟩ := Finset.mem_Icc.mp ht
    have ht0 : 0 ≤ t := (hS t ht).le
    have hcube : t^3 ≤ (N:ℤ)^3 := pow_le_pow_left₀ ht0 htu 3
    have hcube0 : 0 ≤ t^3 := pow_nonneg ht0 3
    have had : a.natAbs ≤ M := by
      have hh : (a.natAbs:ℤ) ≤ (M:ℤ) := by
        exact (Int.natCast_natAbs a).trans_le (abs_le.mpr ⟨hal,hau⟩)
      exact_mod_cast hh
    have htpos : 0<t.natAbs := Int.natAbs_pos.mpr (ne_of_gt (hS t ht))
    apply Finset.mem_filter.mpr
    refine ⟨?_,a,had,hao,t.natAbs,htpos,?_⟩
    · change a+t^3∈J
      rw [show J=Finset.Icc (-(↑(M+N^3):ℤ)) (↑(M+N^3):ℤ) from rfl,Finset.mem_Icc]
      push_cast
      constructor <;> omega
    · rw [show a+t^3-a=t^3 by ring,abs_of_nonneg hcube0,Int.natAbs_of_nonneg ht0]
  have hO : (omittedWithin C).card ≤ (omissionBand (M+N^3)).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzc,hzom⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzc).1,hzom⟩
  have hb := ever_visited_neighbor_budget M J
  have hsC := Finset.card_sdiff_add_card_eq_card
    (show omittedWithin C ⊆ C from Finset.filter_subset _ _)
  have hc : (A+B).card ≤ C.card := Finset.card_le_card hC
  have hE := cube_sumset_quadratic_energy_bound A S K hS hK
  rw [show S.card=N from posCubeRoots_card N] at hE
  have hg : L ≤ (A+B).card :=
    energy_count_at_least A.card N K _ L (Finset.card_pos.mpr hM) hN hE h1 h2
  change (C \ omittedWithin C).card ≤ 2*M+1 at hb
  omega

end CubeWalkCoverage

end CubeFlatUnit22

/- local dependency: CubeOmissionPowers -/
section CubeFlatUnit23

namespace CubeWalkCoverage

private theorem power_split (X a b : ℕ) (hX : 2 ≤ X) (hab : b<a) :
    2*(X^a-X^b) ≥ X^a ∧ X^(3*b)+(X^a-X^b)^3 ≤ X^(3*a) := by
  have hpow : 2*X^b ≤ X^a := by
    have h := Nat.pow_le_pow_right (by omega : 0<X) (show b+1 ≤ a by omega)
    rw [pow_succ] at h
    exact (by simpa [Nat.mul_comm 2] using Nat.mul_le_mul_left (X^b) hX :
      2*X^b ≤ X^b*X).trans h
  have hrec : X^a-X^b+X^b=X^a := Nat.sub_add_cancel (by omega)
  refine ⟨by omega,?_⟩
  rw [mul_comm 3 b,mul_comm 3 a,pow_mul,pow_mul]
  calc
    (X^b)^3+(X^a-X^b)^3 ≤ (X^a-X^b+X^b)^3 := by
      rw [show
        (X^a-X^b+X^b)^3=(X^b)^3+(X^a-X^b)^3+
          3*((X^a-X^b)^2*X^b)+3*((X^a-X^b)*(X^b)^2) by ring]
      omega
    _ = (X^a)^3 := congrArg (fun t : ℕ => t^3) hrec

theorem omission_first_split (X : ℕ) (hX : 2 ≤ X) :
    2*(X^15-X^7) ≥ X^15 ∧ X^21+(X^15-X^7)^3 ≤ X^45 := power_split X 15 7 hX (by decide)

theorem omission_second_split (X : ℕ) (hX : 2 ≤ X) :
    2*(X^25-X^15) ≥ X^25 ∧ X^45+(X^25-X^15)^3 ≤ X^75 := power_split X 25 15 hX (by decide)

theorem omission_divisor_cap (D M X : ℕ) (h : D^16 ≤ M*X^45) (hx : M ≤ X^3) :
    D ≤ X^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 16≠0)).mp
  calc
    D^16 ≤ M*X^45 := h
    _ ≤ X^3*X^45 := Nat.mul_le_mul_right _ hx
    _=(X^3)^16 := by rw [←pow_add,←pow_mul]

theorem add_small_before_cube (N R : ℕ) (h : R ≤ N) : R+(N-R)^3 ≤ N^3 := by
  have hb : R ≤ R^3 := by
    by_cases h0 : R=0
    · simp [h0]
    · conv_lhs => rw [← pow_one R]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide)
  have hn : N-R+R=N := Nat.sub_add_cancel h
  have h₁ : R+(N-R)^3 ≤ R^3+(N-R)^3 := Nat.add_le_add_right hb _
  have h₂ : R^3+(N-R)^3 ≤ (N-R+R)^3 := by
    rw [show (N-R+R)^3=R^3+(N-R)^3+3*(N-R)^2*R+3*(N-R)*R^2 by ring]
    omega
  exact h₁.trans (h₂.trans_eq (congrArg (fun t : ℕ => t^3) hn))

end CubeWalkCoverage

end CubeFlatUnit23

/- local dependency: CubeFourierDivisors -/
section CubeFlatUnit24

/-! Arithmetic half of cubic Weyl: grouping positive products by divisor
    multiplicities, and an explicit power-form elementary divisor bound. -/
namespace CubeFourierDivisors

open Finset
open scoped BigOperators

lemma card_product_fiber_le (A B : Finset ℕ) (m : ℕ) (hm : m ≠ 0) :
    ((A ×ˢ B).filter (fun x => x.1*x.2 = m)).card ≤ m.divisors.card := by
  have hs : ((A ×ˢ B).filter (fun x => x.1*x.2 = m)) ⊆ m.divisorsAntidiagonal := by
    intro x hx
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2,hm⟩
  calc
    _ ≤ m.divisorsAntidiagonal.card := card_le_card hs
    _ = _ := by
      rw [← Nat.map_div_right_divisors, card_map]

theorem sum_products_le_divisor_weight (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, f (h*k)) ≤
      ∑ m ∈ Icc 1 (N*N), (m.divisors.card : ℝ)*f m := by
  let A := Icc 1 N
  let B := A ×ˢ A
  let g : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have hmaps : (↑B : Set (ℕ × ℕ)).MapsTo g (Icc 1 (N*N)) := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hp₁₀,hp₁₁⟩ := mem_Icc.mp hp₁
    obtain ⟨hp₂₀,hp₂₁⟩ := mem_Icc.mp hp₂
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
     Nat.mul_le_mul hp₁₁ hp₂₁⟩
  calc
    _ = ∑ p ∈ B, f (g p) := by simp [A, B, g, sum_product]
    _ = ∑ m ∈ Icc 1 (N*N), ∑ p ∈ B with g p=m, f (g p) :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ _ := by
      refine sum_le_sum (fun m hm => ?_)
      have hm' : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
      calc
        _ = ∑ p ∈ B with g p=m, f m := by
          refine sum_congr rfl ?_
          intro p hp
          rw [(mem_filter.mp hp).2]
        _ = (((B.filter fun p => g p=m).card : ℕ) : ℝ)*f m := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hf m)
          exact_mod_cast card_product_fiber_le A A m hm'

lemma succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    omega

lemma small_prime_factor_bound (K p e : ℕ) (hK : 0 < K) (hp : 2 ≤ p) :
    (e+1)^K ≤ K^K * p^e := by
  have hdiv : e % K < K := Nat.mod_lt _ hK
  have hsplit : e % K + K*(e/K) = e := Nat.mod_add_div e K
  have hbound : e+1 ≤ K*(e/K+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsmall : e+1 ≤ K*2^(e/K) :=
    hbound.trans (Nat.mul_le_mul_left _ (succ_le_two_pow _))
  have hprod : (e/K)*K ≤ e := by
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ (K*2^(e/K))^K := Nat.pow_le_pow_left hsmall _
    _ = K^K * 2^((e/K)*K) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) hprod))

lemma large_prime_factor_bound (K p e : ℕ) (hp : 2^K ≤ p) :
    (e+1)^K ≤ p^e := by
  calc
    _ ≤ (2^e)^K := Nat.pow_le_pow_left (succ_le_two_pow e) _
    _ = (2^K)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hp _

/-- The usual elementary divisor bound, expressed without real roots.
    Taking K-th roots gives τ(n) ≪_K n^(1/K). -/
theorem divisors_pow_le_explicit_mul (K : ℕ) (hK : 0 < K) {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card^K ≤ (K^K)^(2^K) * n := by
  let C : ℕ → ℕ := fun p => if p < 2^K then K^K else 1
  have hsmall : (n.primeFactors.filter fun p => p < 2^K).card ≤ 2^K := by
    calc
      _ ≤ (range (2^K)).card := card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = _ := card_range _
  have hC : (∏ p ∈ n.primeFactors, C p) ≤ (K^K)^(2^K) := by
    change (∏ p ∈ n.primeFactors, if p < 2^K then K^K else 1) ≤ _
    rw [← prod_filter, prod_const]
    exact Nat.pow_le_pow_right (by positivity) hsmall
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^K := by
      rw [Nat.card_divisors hn, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, C p * p^(n.factorization p) := by
      refine prod_le_prod' (fun p hp => ?_)
      by_cases hp' : p < 2^K
      · simpa [C, hp'] using small_prime_factor_bound K p (n.factorization p)
            hK (Nat.prime_of_mem_primeFactors hp).two_le
      · simpa [C, hp'] using large_prime_factor_bound K p (n.factorization p) (by omega)
    _ = (∏ p ∈ n.primeFactors, C p) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ hC

end CubeFourierDivisors

end CubeFlatUnit24

/- local dependency: CubeOmissionCap -/
section CubeFlatUnit25

namespace CubeWalkCoverage

theorem large_scale_divisor_cap :
    ∃ C : ℕ, ∀ X ≥ C, ∀ n : ℕ, n≠0 → n ≤ 2*X^45 →
      2*n.divisors.card ≤ X^3 := by
  let C₀ : ℕ := ((16:ℕ)^16)^(2^16)
  let C : ℕ := 2^17*C₀
  refine ⟨C+1,?_⟩
  intro X hX n hn hN
  have hx0 : 0<X := by omega
  have hc : C ≤ X^3 := calc
    C ≤ X := by omega
    _ = X^1 := (pow_one _).symm
    _ ≤ X^3 := Nat.pow_le_pow_right hx0 (by decide)
  have ht : n.divisors.card^16 ≤ C₀*n :=
    CubeFourierDivisors.divisors_pow_le_explicit_mul 16 (by decide) hn
  apply omission_divisor_cap (2*n.divisors.card) C X _ hc
  calc
    (2*n.divisors.card)^16 = 2^16*n.divisors.card^16 := by rw [mul_pow]
    _ ≤ 2^16*(C₀*n) := Nat.mul_le_mul_left _ ht
    _ ≤ 2^16*(C₀*(2*X^45)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)
    _ = C*X^45 := by dsimp [C]; ring

end CubeWalkCoverage

end CubeFlatUnit25

/- local dependency: CubeOmissionStageArith -/
section CubeFlatUnit26

namespace CubeWalkCoverage

theorem combine_base_normalized (X R F : ℕ) (hX : 6*R+2 ≤ X)
    (hF : X^7-R ≤ F+2*R+1) :
    X^7 ≤ 2*F := by
  have h1 : X ≤ X^7 := by
    conv_lhs => rw [←pow_one X]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem first_stage_inputs (X F N : ℕ) (hX : 0<X)
    (hF : X^7 ≤ 2*F) (hN : X^15 ≤ 2*N) :
    2*(X^22/8) ≤ F*N ∧ 2*(X^22/8)*X^3 ≤ N^2 := by
  let L := X^22/8
  have hL : 8*L ≤ X^22 := Nat.mul_div_le _ _
  have hprod := Nat.mul_le_mul hF hN
  have hz : X^22 ≤ 4*(F*N) := calc
    _=X^7*X^15 := by rw [←pow_add]
    _ ≤ (2*F)*(2*N) := hprod
    _=_ := by ring
  refine ⟨by omega,?_⟩
  have hsq := Nat.pow_le_pow_left hN 2
  have hx30 : X^30 ≤ 4*N^2 := by
    convert hsq using 1 <;> ring
  have hm := Nat.mul_le_mul_right (X^3) hL
  have hx25 : X^22*X^3 ≤ X^30 := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right hX (by decide)
  have hh : (8*L)*X^3 ≤ 4*N^2 := hm.trans (hx25.trans hx30)
  change 2*L*X^3 ≤ N^2
  have he : 8*L*X^3=4*(2*L*X^3) := by ring
  omega

theorem first_stage_conclude (X F : ℕ) (hX : 64 ≤ X)
    (hF : X^22/8 ≤ F+2*X^21+1) :
    X^22 ≤ 16*F := by
  have hpow : X^22=X*X^21 := by rw [pow_succ,mul_comm]
  have h1 : 1 ≤ X^21 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hlarge : 64*X^21 ≤ X^22 := hpow ▸ Nat.mul_le_mul_right _ hX
  omega

theorem second_stage_inputs (X F N : ℕ) (hF : X^22 ≤ 16*F) (hN : X^25 ≤ 2*N) :
    2*(X^47/64) ≤ F*N ∧ 2*(X^47/64)*X^3 ≤ N^2 := by
  let L := X^47/64
  have hL : 64*L ≤ X^47 := Nat.mul_div_le _ _
  have hz : X^47 ≤ 32*(F*N) := calc
    _=X^22*X^25 := by rw [←pow_add]
    _ ≤ (16*F)*(2*N) := Nat.mul_le_mul hF hN
    _=_ := by ring
  refine ⟨by omega,?_⟩
  have hx50 : X^50 ≤ 4*N^2 := by
    convert Nat.pow_le_pow_left hN 2 using 1 <;> ring
  have hL' : 8*L ≤ X^47 := by omega
  have hm := Nat.mul_le_mul_right (X^3) hL'
  rw [←pow_add] at hm
  have hh : (8*L)*X^3 ≤ 4*N^2 := hm.trans hx50
  change 2*L*X^3 ≤ N^2
  have he : 8*L*X^3=4*(2*L*X^3) := by ring
  omega

theorem second_stage_conclude (X F : ℕ) (hX : 64 ≤ X)
    (hF : X^47/64 ≤ F+2*X^45+1) :
    X^47 ≤ 128*F := by
  have hpow : X^47=X^2*X^45 := by rw [←pow_add]
  have h1 : 1 ≤ X^45 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hx2 : 1024 ≤ X^2 := (by decide : 1024 ≤ 64^2).trans (Nat.pow_le_pow_left hX _)
  have hlarge : 1024*X^45 ≤ X^47 := hpow ▸ Nat.mul_le_mul_right _ hx2
  omega

end CubeWalkCoverage

end CubeFlatUnit26

/- local dependency: CubeOmissionPowerBootstrap -/
section CubeFlatUnit27

namespace CubeWalkCoverage

/-- The power-law base uses only one hypothetical omitted value, with
completely explicit fixed exponents and natural-number counts. -/
theorem omission_two_power_boosts {x : ℤ} (hx : omitted x) :
    ∃ C : ℕ, ∀ X ≥ C, X^47 ≤ 128*(omissionBand (X^75)).card := by
  obtain ⟨C,hC⟩ := large_scale_divisor_cap
  let R := x.natAbs
  refine ⟨max 64 (max C (6*R+2)),?_⟩
  intro X hX
  have h64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hC0 : C ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hR : 6*R+2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : 0<X := by omega
  have h2 : 2 ≤ X := by omega
  have hrpow : R ≤ X^7 := calc
    _ ≤ X := by omega
    _=X^1 := (pow_one _).symm
    _ ≤ X^7 := Nat.pow_le_pow_right hX0 (by decide)
  have hA21 : (omissionBand (X^21)).Nonempty :=
    ⟨x,mem_omissionBand.mpr ⟨hrpow.trans (Nat.pow_le_pow_right hX0 (by decide)),hx⟩⟩
  have hA45 : (omissionBand (X^45)).Nonempty := hA21.mono
    (omissionBand_mono (Nat.pow_le_pow_right hX0 (by decide)))
  have hMbase : R+(X^7-R)^3 ≤ X^21 := by
    simpa only [←pow_mul] using add_small_before_cube (X^7) R hrpow
  have hb := omission_count_base x hx R (X^7-R) le_rfl
  have hb' : X^7-R ≤ (omissionBand (X^21)).card+2*R+1 :=
    hb.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Finset.card_le_card (omissionBand_mono hMbase)) _) _)
  have hF21 := combine_base_normalized X R _ hR hb'
  have hLocal (M : ℕ) (hM : M ≤ X^45) :
      ∀ a∈omissionBand M, ∀ b∈omissionBand M, a≠b →
        2*(b-a).natAbs.divisors.card ≤ X^3 := by
    intro a ha b hb hab
    have hn : (b-a).natAbs≠0 :=
      fun h0 => hab.symm (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
    have hN : (b-a).natAbs ≤ 2*X^45 :=
      (omitted_source_diff_bound ha hb).trans (Nat.mul_le_mul_left _ hM)
    exact hC X hC0 _ hn hN
  let n₁ := X^15-X^7
  have ⟨hni₁,hgeom₁⟩ := omission_first_split X h2
  have hn₁ : 0<n₁ := by
    have hp : 0<X^15 := pow_pos hX0 _
    change X^15 ≤ 2*n₁ at hni₁
    omega
  have ⟨hex₁,hex₂⟩ := first_stage_inputs X _ n₁ hX0 hF21 hni₁
  have ht₁ := omission_count_bootstrap (X^21) n₁ (X^3) (X^22/8) hA21 hn₁
    (hLocal _ (Nat.pow_le_pow_right hX0 (by decide))) hex₁ hex₂
  have ht₁' : X^22/8 ≤ (omissionBand (X^45)).card+2*X^21+1 :=
    ht₁.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Finset.card_le_card (omissionBand_mono hgeom₁)) _) _)
  have hF45 := first_stage_conclude X _ h64 ht₁'
  let n₂ := X^25-X^15
  have ⟨hni₂,hgeom₂⟩ := omission_second_split X h2
  have hn₂ : 0<n₂ := by
    have hp : 0<X^25 := pow_pos hX0 _
    change X^25 ≤ 2*n₂ at hni₂
    omega
  have ⟨hey₁,hey₂⟩ := second_stage_inputs X _ n₂ hF45 hni₂
  have ht₂ := omission_count_bootstrap (X^45) n₂ (X^3) (X^47/64) hA45 hn₂
    (hLocal _ le_rfl) hey₁ hey₂
  have ht₂' : X^47/64 ≤ (omissionBand (X^75)).card+2*X^45+1 :=
    ht₂.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Finset.card_le_card (omissionBand_mono hgeom₂)) _) _)
  exact second_stage_conclude X _ h64 ht₂'

end CubeWalkCoverage

end CubeFlatUnit27

/- local dependency: CubeOmissionInterpolation -/
section CubeFlatUnit28

namespace CubeWalkCoverage

/-- Integer interpolation between consecutive 75th powers. The conclusion is
weaker than the actual 47/75 exponent, simplified to the exact 3/5 inequality. -/
theorem omission_power_uniform {x : ℤ} (hx : omitted x) :
    ∃ C T₀ : ℕ, 0<C ∧ ∀ T ≥ T₀,
      T^3 ≤ C*(omissionBand T).card^5 := by
  obtain ⟨W,hW⟩ := omission_two_power_boosts hx
  let C : ℕ := (2:ℕ)^225*128^5
  refine ⟨C,(W+1)^75,by unfold C; positivity,?_⟩
  intro T ht
  have hex : ∃ n:ℕ, T<n^75 := by
    refine ⟨T+1,?_⟩
    have h : T+1 ≤ (T+1)^75 :=
      calc
        _ = (T+1)^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (Nat.zero_lt_succ T) (by decide)
    omega
  let n := Nat.find hex
  have hU : T<n^75 := Nat.find_spec hex
  have hMin : W+1<n := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 75).trans ht)) hU
  let X := n-1
  have hx1 : 1 ≤ X := by omega
  have hxW : W ≤ X := by omega
  have hXn : X+1=n := by omega
  have hxT : X^75 ≤ T := by
    have hxsmall : X<n := by omega
    exact Nat.le_of_not_gt (Nat.find_min hex hxsmall)
  have htwo : n ≤ 2*X := by omega
  have hUp : T ≤ (2*X)^75 := hU.le.trans (Nat.pow_le_pow_left htwo _)
  have hFp : X^47 ≤ 128*(omissionBand T).card :=
    (hW X hxW).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (omissionBand_mono hxT)))
  calc
    T^3 ≤ ((2*X)^75)^3 := Nat.pow_le_pow_left hUp _
    _ = 2^225*X^225 := by rw [←pow_mul,mul_pow]
    _ ≤ 2^225*X^235 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ = 2^225*(X^47)^5 := by rw [←pow_mul]
    _ ≤ 2^225*(128*(omissionBand T).card)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFp _)
    _ = C*(omissionBand T).card^5 := by rw [mul_pow]; unfold C; rw [mul_assoc]

end CubeWalkCoverage

end CubeFlatUnit28

/- local dependency: CubeOmissionRatio -/
section CubeFlatUnit29

namespace CubeWalkCoverage

noncomputable def normalizedOmission (R : ℕ) : ℝ :=
  ((omissionBand R).card:ℝ)/(2*(R:ℝ)+1)

/-- Integer power-law omission estimate in the more useful relative form
at packet radii bounded by a quadratic scale. -/
theorem omission_relative_fifth (N R C : ℕ) (hR : 1 ≤ R) (hC : 0<C)
    (hRN : R ≤ 2*N^2) (hF : R^3 ≤ C*(omissionBand R).card^5) :
    (972:ℝ)*(C:ℝ)*(N:ℝ)^4 * (normalizedOmission R)^5 ≥ 1 := by
  let r : ℝ := R
  let a : ℝ := (omissionBand R).card
  let n : ℝ := N
  let c : ℝ := C
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast hR
  have hrp : 0<r := zero_lt_one.trans_le hr
  have hap : 0 ≤ a := Nat.cast_nonneg _
  have hcp : 0<c := by dsimp [c]; exact_mod_cast hC
  have hRn : r ≤ 2*n^2 := by dsimp [r,n]; exact_mod_cast hRN
  have hFa : r^3 ≤ c*a^5 := by dsimp [r,c,a]; exact_mod_cast hF
  have hp : 0<2*r+1 := by linarith only [hr]
  have hb : (2*r+1)^5 ≤ (3*r)^5 := pow_le_pow_left₀ hp.le (by linarith only [hr]) 5
  have hh : (2*r+1)^5 ≤ 972*c*n^4*a^5 := calc
    _ ≤ (3*r)^5 := hb
    _=243*r^2*r^3 := by ring
    _ ≤ 243*r^2*(c*a^5) := mul_le_mul_of_nonneg_left hFa (by positivity)
    _=243*(c*a^5)*r^2 := by ring
    _ ≤ 243*(c*a^5)*(2*n^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hRn 2) (by positivity)
    _=_ := by ring
  change 1 ≤ 972*c*n^4*(a/(2*r+1))^5
  rw [div_pow,←mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hp 5)).mpr (by simpa using hh)

end CubeWalkCoverage

end CubeFlatUnit29

/- local dependency: CubeOmissionGridRecurrence -/
section CubeFlatUnit30

namespace CubeWalkCoverage

/-- A scale T has a smaller representative omission density from
some packet radius, with one relative grid loss of order 1/N. -/
theorem grid_density_step (T N : ℕ) (hN : 4 ≤ N)
    (hT : N^3 ≤ T) (hT' : T<(N+1)^3) :
    ∃ r : ℕ, N ≤ 8*r ∧ r ≤ 2*N^2 ∧
      (1-20/(N:ℝ))*normalizedOmission r-20/(N:ℝ) ≤ normalizedOmission T := by
  classical
  let a := N.sqrt
  obtain ⟨ha,haN,hsmall⟩ := sqrt_start_packet_ok N (by omega)
  change 1 ≤ a at ha
  change a ≤ N at haN
  change a^3 ≤ N^2 at hsmall
  have haLt : a<N := by
    have haSq : a^2 ≤ N := by
      change N.sqrt^2 ≤ N
      rw [pow_two]
      exact Nat.sqrt_le N
    by_contra! h
    have he : a=N := by omega
    rw [he] at haSq
    have hp : 4*N ≤ N^2 := by simpa [pow_two,Nat.mul_comm] using Nat.mul_le_mul_right N hN
    omega
  let I : Finset ℕ := Finset.range (N-a)
  let g : ℕ → ℤ := fun j => (a:ℤ)+(j:ℤ)
  let P := I.image g
  have hP : P.Nonempty := by
    exact ⟨g 0,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (show 0<N-a by omega))⟩
  have hGinj : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have ht (t : ℤ) (ht : t∈P) : (a:ℤ) ≤ t ∧ t<(N:ℤ) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have hji := Finset.mem_range.mp hj
    dsimp [g,I] at *
    constructor <;> omega
  have hPos (t:ℤ) (ht':t∈P) : 1 ≤ t := by
    have hh := (ht t ht').1
    omega
  obtain ⟨t,htp,hmin⟩ := Finset.exists_min_image P (fun t => normalizedOmission (radiusNat t)) hP
  let r := radiusNat t
  have hRlo : N ≤ 8*r := by
    have hh := floor_sqrt_radius_big N hN
    have hm : radiusNat (a:ℤ) ≤ r := by
      have h := omission_radius_le (show (1:ℤ) ≤ a by omega) (ht t htp).1
      exact Int.toNat_le_toNat h
    exact hh.trans (Nat.mul_le_mul_left _ hm)
  have hRhi : r ≤ 2*N^2 := upper_packet_radius N (hPos t htp) (ht t htp).2.le
  refine ⟨r,hRlo,hRhi,?_⟩
  have hb := omitted_grid_summed_mass P (2*N^2) T hPos
    (fun y hy => upper_packet_radius N (hPos y hy) (ht y hy).2.le)
    (fun y hy => by
      have h1 : 0 ≤ y+1 := by have hh := hPos y hy; omega
      have h2 : y+1 ≤ (N:ℤ) := by have hh := (ht y hy).2; omega
      exact (pow_le_pow_left₀ h1 h2 3).trans (by exact_mod_cast hT))
  have hw := cube_grid_width_lower N a (by omega) ha haN hsmall T hT'
  have hw' : (T:ℤ)-14*(N:ℤ)^2 ≤ ∑ x ∈ P, (2*omissionRadius x+1) := by
    unfold P
    rwa [Finset.sum_image (fun i _ j _ hh => hGinj hh)]
  have hwReal : (T:ℝ)-14*(N:ℝ)^2 ≤
      ∑ v ∈ P, (2*(radiusNat v:ℝ)+1) := by
    have hr (x : ℤ) (hx:x∈P) : (radiusNat x:ℤ)=omissionRadius x :=
      Int.toNat_of_nonneg (omission_radius_nonneg (hPos x hx))
    have hwReal' : (T:ℝ)-14*(N:ℝ)^2 ≤
      ∑ v ∈ P, (2*(omissionRadius v:ℝ)+1) := by exact_mod_cast hw'
    apply hwReal'.trans
    apply Finset.sum_le_sum
    intro v hv
    have hR : (radiusNat v:ℝ)=(omissionRadius v:ℝ) := by exact_mod_cast hr v hv
    rw [hR]
  have hd : 0 ≤ normalizedOmission r := by unfold normalizedOmission; positivity
  have hden (v : ℤ) : 0 < 2*(radiusNat v:ℝ)+1 := by positivity
  have hMass : (∑ v ∈ P, (2*(radiusNat v:ℝ)+1))*normalizedOmission r ≤
       ∑ v ∈ P, ((omissionBand (radiusNat v)).card:ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v hv
    have h := hmin _ hv
    change normalizedOmission r ≤ _ at h
    change normalizedOmission r ≤ ((omissionBand (radiusNat v)).card:ℝ)/(2*(radiusNat v:ℝ)+1) at h
    exact (by simpa only [mul_comm] using (le_div_iff₀ (hden v)).mp h)
  have hmul : ((T:ℝ)-14*(N:ℝ)^2)*normalizedOmission r ≤
       ∑ v ∈ P, ((omissionBand (radiusNat v)).card:ℝ) :=
    (mul_le_mul_of_nonneg_right hwReal hd).trans hMass
  have hb' : (2:ℝ)*(∑ v ∈ P, ((omissionBand (radiusNat v)).card:ℝ))≤
      ((omissionBand T).card:ℝ)+2*((2*N^2:ℕ):ℝ)+1 := by exact_mod_cast hb
  have hscaled := mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc] at hscaled
  exact grid_density_arithmetic T N (2*N^2) _ _ (by omega) hT le_rfl hd (hscaled.trans hb')

end CubeWalkCoverage

end CubeFlatUnit30

/- local dependency: CubeOmissionScaleConversion -/
section CubeFlatUnit31

namespace CubeWalkCoverage

theorem scale_loss_conversion (N T : ℕ) (hN : 1 ≤ N)
    (hT : N^3 ≤ T) (hT' : T<(N+1)^3) :
    (N:ℝ)^(-(1/5:ℝ)) ≤ 2*(T:ℝ)^(-(1/15:ℝ)) := by
  have ht0 : 0<T := (pow_pos (show 0<N by omega) 3).trans_le hT
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ht0' : (0:ℝ)<T := by exact_mod_cast ht0
  have h2 : T ≤ (2*N)^3 := hT'.le.trans (Nat.pow_le_pow_left (by omega) 3)
  have h2' : (T:ℝ) ≤ (2*(N:ℝ))^3 := by exact_mod_cast h2
  have h := Real.rpow_le_rpow_of_nonpos ht0' h2' (by norm_num : -(1/15:ℝ) ≤ 0)
  have hfactor : (((2:ℝ)*(N:ℝ))^3)^(-(1/15:ℝ)) =
      (2:ℝ)^(-(1/5:ℝ))*(N:ℝ)^(-(1/5:ℝ)) := by
    rw [←Real.rpow_natCast_mul (show 0 ≤ 2*(N:ℝ) by positivity) 3]
    have he : (3:ℝ)*(-(1/15:ℝ))=-(1/5:ℝ) := by norm_num
    change (2*(N:ℝ))^((3:ℝ)*(-(1/15:ℝ)))=_
    rw [he,Real.mul_rpow (by norm_num) hn0.le]
  have hTwo : 1 ≤ 2*(2:ℝ)^(-(1/5:ℝ)) := by
    have hh : (2:ℝ)^(-1:ℝ) ≤ (2:ℝ)^(-(1/5:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at hh
    have hm := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
    norm_num at hm ⊢
    exact hm
  rw [hfactor] at h
  calc
    (N:ℝ)^(-(1/5:ℝ)) = 1*(N:ℝ)^(-(1/5:ℝ)) := by ring
    _ ≤ (2*(2:ℝ)^(-(1/5:ℝ)))*(N:ℝ)^(-(1/5:ℝ)) :=
      mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hn0.le _)
    _=2*((2:ℝ)^(-(1/5:ℝ))*(N:ℝ)^(-(1/5:ℝ))) := by ring
    _≤_ := mul_le_mul_of_nonneg_left h (by norm_num)

end CubeWalkCoverage

end CubeFlatUnit31

/- local dependency: CubeOmissionRatioRoot -/
section CubeFlatUnit32

namespace CubeWalkCoverage

/-- Numerical extraction of a conditional fifth-power lower density bound. -/
theorem fifth_root_relative_bound (C N d : ℝ) (hC : 0<C) (hN : 0<N) (hd : 0 ≤ d)
    (h : 1 ≤ C*N^4*d^5) :
    1/(C^(1/5:ℝ)*N^(4/5:ℝ)) ≤ d := by
  have hB : 0<C^(1/5:ℝ)*N^(4/5:ℝ) := mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hN _)
  have hpow := Real.rpow_le_rpow (show 0 ≤ (1:ℝ) from zero_le_one) h
    (by norm_num : 0 ≤ (1/5:ℝ))
  rw [Real.one_rpow,Real.mul_rpow (by positivity : 0 ≤ C*N^4) (pow_nonneg hd 5),
    Real.mul_rpow hC.le (pow_nonneg hN.le 4),
    ←Real.rpow_natCast_mul hN.le 4,←Real.rpow_natCast_mul hd 5] at hpow
  have hp : (5:ℝ)*(1/5)=1 := by norm_num
  have hq : (4:ℝ)*(1/5)=4/5 := by ring
  simp only [Nat.cast_ofNat,hp,hq,Real.rpow_one] at hpow
  exact (div_le_iff₀ hB).mpr (by simpa [mul_comm d] using hpow)

theorem relative_loss_from_fifth (C N d : ℝ) (hC : 0<C) (hN : 1 ≤ N) (hd : 0<d)
    (h : 1 ≤ C*N^4*d^5) :
    (20/N + (20/N)/d) ≤ (20+20*C^(1/5:ℝ))*N^(-(1/5:ℝ)) := by
  have hn : 0<N := zero_lt_one.trans_le hN
  have hrel := fifth_root_relative_bound C N d hC hn hd.le h
  have hfac : 0<C^(1/5:ℝ)*N^(4/5:ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hn _)
  have hx : (1:ℝ) ≤ d*(C^(1/5:ℝ)*N^(4/5:ℝ)) :=
    (div_le_iff₀ hfac).mp hrel
  have hdi : 1/d ≤ C^(1/5:ℝ)*N^(4/5:ℝ) :=
    (div_le_iff₀ hd).mpr (by rwa [mul_comm])
  have hmul := mul_le_mul_of_nonneg_left hdi (by positivity : 0 ≤ 20/N)
  have he : (20/N)*(C^(1/5:ℝ)*N^(4/5:ℝ)) =
      20*C^(1/5:ℝ)*N^(-(1/5:ℝ)) := by
    rw [show -(1/5:ℝ)=4/5-1 by ring,Real.rpow_sub hn,Real.rpow_one]
    ring
  have hFirst : 20/N ≤ 20*N^(-(1/5:ℝ)) := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by norm_num)
  calc
    20/N+(20/N)/d = 20/N+(20/N)*(1/d) := by ring
    _ ≤ 20*N^(-(1/5:ℝ))+(20/N)*(C^(1/5:ℝ)*N^(4/5:ℝ)) := add_le_add hFirst hmul
    _ = _ := by rw [he]; ring

end CubeWalkCoverage

end CubeFlatUnit32

/- local dependency: CubeOmissionReverse -/
section CubeFlatUnit33

namespace CubeWalkCoverage

/-- Halving along an active finite path is exponential doubling when the
path is read backwards; this is just integer arithmetic. -/
theorem reverse_halving_scale (s : ℕ → ℕ) (k U : ℕ) (hk:0<k)
    (hmin : ∀ j<k, U ≤ s j) (hhalf : ∀ j<k, 2*s (j+1) ≤ s j) :
    ∀ j<k, 2^j*U ≤ s (k-1-j) := by
  have hh (j l : ℕ) (hj : j+l<k) : 2^l*s (j+l) ≤ s j := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hm := hhalf (j+l) (by omega)
      have hi := ih (by omega)
      calc
        2^(l+1)*s (j+(l+1)) = 2^l*(2*s ((j+l)+1)) := by rw [pow_succ, Nat.mul_assoc, Nat.add_assoc]
        _ ≤ 2^l*s (j+l) := Nat.mul_le_mul_left _ hm
        _ ≤ s j := hi
  intro j hj
  have h0 : k-1-j+j=k-1 := by omega
  have hm := hh (k-1-j) j (by omega)
  rw [h0] at hm
  exact (Nat.mul_le_mul_left _ (hmin (k-1) (by omega))).trans hm

end CubeWalkCoverage

end CubeFlatUnit33

/- local dependency: CubeOmissionChain -/
section CubeFlatUnit34

namespace CubeWalkCoverage

/-- Explicit positive lower bound after a finite bounded total
multiplicative loss. The residual geometric estimate is isolated. -/
theorem omission_density_chain (c : ℝ) (f e : ℕ → ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hbase : c ≤ f k)
    (he : ∀ j < k, 0 ≤ e j ∧ e j ≤ 1)
    (hstep : ∀ j < k, (1-e j)*f (j+1) ≤ f j) :
    c*(1-∑ j ∈ Finset.range k, e j) ≤ f 0 := by
  induction k generalizing f e with
  | zero => simpa using hbase
  | succ k ih =>
    let f' : ℕ → ℝ := fun j => f (j+1)
    let e' : ℕ → ℝ := fun j => e (j+1)
    have hj : ∀ j < k, j+1 < k+1 := by omega
    have htail : c*(1-∑ j ∈ Finset.range k, e (j+1)) ≤ f 1 :=
      ih f' e' hbase (fun j h => he (j+1) (hj j h)) (fun j h => hstep (j+1) (hj j h))
    have h0 := he 0 (Nat.zero_lt_succ k)
    have hmul := mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr h0.2)
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, e (j+1) :=
      Finset.sum_nonneg (fun j h => (he (j+1) (hj j (Finset.mem_range.mp h))).1)
    have he0sum : 0 ≤ c*(e 0*(∑ j ∈ Finset.range k, e (j+1))) :=
      mul_nonneg hc (mul_nonneg h0.1 hsum)
    calc
      c*(1-∑ j ∈ Finset.range (k+1), e j) =
          c*(1-(e 0+(∑ j ∈ Finset.range k, e (j+1)))) := by
            rw [Finset.sum_range_succ']; ring
      _ ≤ (1-e 0)*(c*(1-∑ j ∈ Finset.range k, e (j+1))) := by
        linarith only [show
          (1-e 0)*(c*(1-∑ j ∈ Finset.range k, e (j+1))) -
            c*(1-(e 0+∑ j ∈ Finset.range k, e (j+1))) =
          c*(e 0*(∑ j ∈ Finset.range k, e (j+1))) by ring, he0sum]
      _ ≤ (1-e 0)*f 1 := hmul
      _ ≤ f 0 := hstep 0 (Nat.zero_lt_succ k)

end CubeWalkCoverage

end CubeFlatUnit34

/- local dependency: CubeOmissionGeometric -/
section CubeFlatUnit35

namespace CubeWalkCoverage

/-- For the finite descending-scale path, reverse it and majorize its
errors by one ordinary geometric series. -/
theorem finite_error_of_geometric (e : ℕ → ℝ) (k : ℕ) (c q : ℝ)
    (hq : 0 ≤ q) (hqlt : q<1) (hc : 0 ≤ c)
    (he : ∀ j < k, e j ≤ c*q^j) :
    (∑ j ∈ Finset.range k, e j) ≤ c/(1-q) := by
  have hsum : (∑ j ∈ Finset.range k, e j)≤∑ j ∈ Finset.range k, c*q^j :=
    Finset.sum_le_sum (fun j h => he j (Finset.mem_range.mp h))
  refine hsum.trans ?_
  rw [←Finset.mul_sum]
  have hg : (∑ j ∈ Finset.range k, q^j) ≤ 1/(1-q) := by
    have hs := geom_sum_mul_neg q k
    apply (le_div_iff₀ (sub_pos.mpr hqlt)).2
    rw [hs]
    linarith only [pow_nonneg hq k]
  have h := mul_le_mul_of_nonneg_left hg hc
  simpa [div_eq_mul_inv] using h

end CubeWalkCoverage

end CubeFlatUnit35

/- local dependency: CubeOmissionLoss -/
section CubeFlatUnit36

namespace CubeWalkCoverage

/-- Turn a small additive deficit into a summable multiplicative one once
a quantitative lower bound is already available at the chosen predecessor. -/
theorem omission_absorb_additive (a b g h : ℝ) (hg : 0 ≤ g) (hh : 0<h)
    (hb : h ≤ b) (hab : (1-g)*b-g ≤ a) : (1-(g+g/h))*b ≤ a := by
  have hgh : 0 ≤ g/h := div_nonneg hg hh.le
  have hd : g ≤ (g/h)*b := calc
    g = (g/h)*h := (div_mul_cancel₀ g hh.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hgh
  calc
    (1-(g+g/h))*b = (1-g)*b-(g/h)*b := by ring
    _ ≤ (1-g)*b-g := sub_le_sub_left hd _
    _ ≤ a := hab

/-- For all large scales the minimizing chain terminates while still
retaining the fixed bottom threshold. -/
theorem descend_until_threshold (f : ℕ → ℕ) (U b T : ℕ)
    (hU : 0<U) (hb : b ≤ U) (hT : U ≤ T)
    (hf : ∀ n ≥ U, b ≤ f n ∧ f n<n) :
    ∃ k : ℕ, 0<k ∧ b ≤ (f^[k]) T ∧ (f^[k]) T<U ∧
      ∀ j<k, U ≤ (f^[j]) T := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    obtain ⟨hbT,hd⟩ := hf T hT
    by_cases ht : f T<U
    · refine ⟨1,by decide,?_,?_,?_⟩
      · simpa using hbT
      · simpa using ht
      · intro j hj
        have h0 : j=0 := by omega
        simpa [h0] using hT
    · obtain ⟨k,hk,hbk,hUk,hall⟩ := ih (f T) hd (Nat.le_of_not_lt ht)
      refine ⟨k+1,by omega,?_,?_,?_⟩
      · simpa only [Function.iterate_succ_apply] using hbk
      · simpa only [Function.iterate_succ_apply] using hUk
      · intro j hj
        cases j with
        | zero => simpa using hT
        | succ j =>
          simpa only [Function.iterate_succ_apply] using hall j (by omega)

end CubeWalkCoverage

end CubeFlatUnit36

/- local dependency: CubeOmissionPositiveFramework -/
section CubeFlatUnit37

open Filter Topology
namespace CubeWalkCoverage

/-- A bounded scalar density with a starting positive lower bound attains a
uniform positive lower bound if a halving chain preserves it up to an
eventually summable loss. All constants may depend on the initial witness. -/
theorem positive_density_from_halving
    (D : ℕ → ℝ) (A ε : ℝ) (b U₀ : ℕ)
    (hA : 0 ≤ A) (hε : 0<ε) (hb : 0<b)
    (hboot : ∀ T ≥ b, 1/(2*(T:ℝ)+1) ≤ D T)
    (hstep : ∀ T ≥ U₀, ∃ r : ℕ, b ≤ r ∧ 2*r ≤ T ∧
      (1-A*(T:ℝ)^(-ε))*D r ≤ D T) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℕ in atTop, δ ≤ D T := by
  classical
  let q : ℝ := (2:ℝ)^(-ε)
  have hqp : 0 ≤ q := by unfold q; positivity
  have hql : q<1 := by
    unfold q
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hε])
  have ht : Tendsto (fun T : ℕ => A*(T:ℝ)^(-ε)/(1-q)) atTop (𝓝 0) := by
    have he := (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    simpa using (he.const_mul A).div_const (1-q)
  have hev := (tendsto_order.1 ht).2 (1/2:ℝ) (by norm_num)
  obtain ⟨U₁,hU₁⟩ := eventually_atTop.1 hev
  let U := max U₁ (max U₀ b)
  have hU0 : U₀ ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hbU : b ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hUp : 0<U := hb.trans_le hbU
  have hU1 : U₁ ≤ U := le_max_left _ _
  have hLoss : A*(U:ℝ)^(-ε)/(1-q) ≤ 1/2 := (hU₁ _ hU1).le
  let c : ℝ := 1/(2*(U:ℝ)+1)
  have hcp : 0<c := by unfold c; positivity
  refine ⟨c/2,by positivity,eventually_atTop.2 ⟨U,?_⟩⟩
  intro T hT
  have hex (n:ℕ) (hn:U ≤ n) := hstep n (hU0.trans hn)
  let f : ℕ→ℕ := fun n => if hn : U ≤ n then Classical.choose (hex n hn) else n
  have hf (n:ℕ) (hn:U ≤ n) :
      b ≤ f n ∧ 2*f n ≤ n ∧ (1-A*(n:ℝ)^(-ε))*D (f n) ≤ D n := by
    unfold f; rw [dif_pos hn]; exact Classical.choose_spec (hex n hn)
  obtain ⟨k,hkp,hbk,hkU,ha⟩ := descend_until_threshold f U b T hUp hbU hT
    (fun n hn => ⟨(hf n hn).1,by have hh := (hf n hn).2.1; omega⟩)
  let s := fun j : ℕ => (f^[j]) T
  let e := fun j : ℕ => A*(s j:ℝ)^(-ε)
  have hh (j:ℕ) (hj:j<k) : 2*s (j+1) ≤ s j := by
    simpa only [s,Function.iterate_succ_apply'] using (hf (s j) (ha j hj)).2.1
  have hsum_reverse : (∑ j ∈ Finset.range k, e (k-1-j)) ≤ 1/2 := by
    refine (finite_error_of_geometric (fun j => e (k-1-j)) k
      (A*(U:ℝ)^(-ε)) q hqp hql (by positivity) ?_).trans hLoss
    intro j hj
    have hu : (0:ℝ)<U := by exact_mod_cast hUp
    have hprod : (2:ℝ)^j*(U:ℝ) ≤ (s (k-1-j):ℝ) := by
      exact_mod_cast reverse_halving_scale s k U hkp ha hh j hj
    have h0 : 0<(2:ℝ)^j*(U:ℝ) := by positivity
    have hp := Real.rpow_le_rpow_of_nonpos h0 hprod (show -ε ≤ 0 by linarith only [hε])
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hu.le,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hp
    rw [mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hp
    change (s (k-1-j):ℝ)^(-ε) ≤ q^j*(U:ℝ)^(-ε) at hp
    change A*(s (k-1-j):ℝ)^(-ε) ≤ A*(U:ℝ)^(-ε)*q^j
    calc
      A*(s (k-1-j):ℝ)^(-ε) ≤ A*(q^j*(U:ℝ)^(-ε)) := mul_le_mul_of_nonneg_left hp hA
      _ = _ := by ring
  rw [Finset.sum_range_reflect] at hsum_reverse
  have hep : ∀ j, 0 ≤ e j := fun j => mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have he1 (j:ℕ) (hj:j<k) : e j ≤ 1 := by
    have ht : e j≤∑ l ∈ Finset.range k, e l :=
      Finset.single_le_sum (fun l _ => hep l) (Finset.mem_range.mpr hj)
    exact ht.trans (hsum_reverse.trans (by norm_num))
  have hbase : c ≤ D (s k) := by
    have hle : 2*(s k:ℝ)+1 ≤ 2*(U:ℝ)+1 := by
      have h : (s k:ℝ) ≤ U := by exact_mod_cast hkU.le
      linarith only [h]
    exact (one_div_le_one_div_of_le (by positivity) hle).trans (hboot _ hbk)
  have hrec (j:ℕ) (hj:j<k) : (1-e j)*D (s (j+1)) ≤ D (s j) := by
    simpa only [s,e,Function.iterate_succ_apply'] using (hf (s j) (ha j hj)).2.2
  have hL := omission_density_chain c (fun j => D (s j)) e k hcp.le hbase
    (fun j hj => ⟨hep j,he1 j hj⟩) hrec
  have hsmall : c/2 ≤ c*(1-∑ j ∈ Finset.range k,e j) := by
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1-∑ j ∈ Finset.range k,e j
      by linarith only [hsum_reverse]) hcp.le
    linarith only [h]
  simpa [s] using hsmall.trans hL

end CubeWalkCoverage

end CubeFlatUnit37

/- local dependency: CubeOmissionTotal -/
section CubeFlatUnit38

open Filter
namespace CubeWalkCoverage

/-- Conditional positive lower density of omissions for the actual registered
greedy walk. This statement does not yet assert uniformity within residues. -/
theorem omissions_total_density_positive {x : ℤ} (hx : omitted x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℕ in atTop,
      δ * (2*(T:ℝ)+1) ≤ (omissionBand T).card := by
  obtain ⟨C,W,hC,hpower⟩ := omission_power_uniform hx
  let b := max 1 x.natAbs
  let L := max 4 (8*max W b)
  let U₀ := L^3
  let K : ℝ := 972*(C:ℝ)
  let A : ℝ := 2*(20+20*K^(1/5:ℝ))
  have hA : 0 ≤ A := by unfold A K; positivity
  have hK : 0<K := by
    unfold K
    exact mul_pos (by norm_num) (by exact_mod_cast hC)
  have hb : 0<b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hboot : ∀ T ≥ b, 1/(2*(T:ℝ)+1) ≤ normalizedOmission T := by
    intro T hT
    have hxa : x.natAbs ≤ T := (le_max_right _ _).trans hT
    have hpos : 1 ≤ (omissionBand T).card :=
      Finset.card_pos.mpr ⟨x,mem_omissionBand.mpr ⟨hxa,hx⟩⟩
    unfold normalizedOmission
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hpos
  have hstep : ∀ T ≥ U₀, ∃ r : ℕ, b ≤ r ∧ 2*r ≤ T ∧
      (1-A*(T:ℝ)^(-(1/15:ℝ)))*normalizedOmission r ≤ normalizedOmission T := by
    intro T hT0
    obtain ⟨N,hNT,hNT'⟩ := exists_cube_scale T
    have hLN : L ≤ N := by
      by_contra! h
      have hh : (N+1)^3 ≤ L^3 := Nat.pow_le_pow_left (by omega) _
      exact (not_lt_of_ge (hh.trans hT0)) hNT'
    have hN4 : 4 ≤ N := (le_max_left _ _).trans hLN
    have hN8 : 8*max W b ≤ N := (le_max_right _ _).trans hLN
    obtain ⟨r,hrN,hrhi,hgrid⟩ := grid_density_step T N hN4 hNT hNT'
    have hrW : W ≤ r := by omega
    have hrb : b ≤ r := by omega
    have hr1 : 1 ≤ r := hb.trans_le hrb
    have hposN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hhalf : 2*r ≤ T := by
      have hh : 4*N^2 ≤ N^3 := by
        calc
          4*N^2 ≤ N*(N^2) := Nat.mul_le_mul_right _ hN4
          _=N^3 := by ring
      omega
    refine ⟨r,hrb,hhalf,?_⟩
    have hl := omission_relative_fifth N r C hr1 hC hrhi (hpower r hrW)
    have hl' : 1 ≤ K*(N:ℝ)^4*(normalizedOmission r)^5 := hl
    have hd : 0<normalizedOmission r :=
      (one_div_pos.mpr (by positivity)).trans_le (hboot r hrb)
    have hnpos : 0<(N:ℝ) := zero_lt_one.trans_le hposN
    have hZ := relative_loss_from_fifth K (N:ℝ) (normalizedOmission r) hK hposN hd hl'
    have hm := omission_absorb_additive (normalizedOmission T) (normalizedOmission r)
        (20/(N:ℝ)) (normalizedOmission r) (by positivity) hd le_rfl hgrid
    have hc := scale_loss_conversion N T (by omega) hNT hNT'
    have hrel' : (20/(N:ℝ)+(20/(N:ℝ))/normalizedOmission r) ≤
        A*(T:ℝ)^(-(1/15:ℝ)) := by
      calc
        _ ≤ (20+20*K^(1/5:ℝ))*(N:ℝ)^(-(1/5:ℝ)) := hZ
        _ ≤ (20+20*K^(1/5:ℝ))*(2*(T:ℝ)^(-(1/15:ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by unfold A; ring
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hrel' _) hd.le).trans hm
  obtain ⟨δ,hδ,he⟩ := positive_density_from_halving normalizedOmission A (1/15)
    b U₀ hA (by norm_num) hb hboot hstep
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with T h
  unfold normalizedOmission at h
  exact (le_div_iff₀ (by positivity : 0<2*(T:ℝ)+1)).mp h

end CubeWalkCoverage

end CubeFlatUnit38

/- local dependency: CubeResidueGeometry -/
section CubeFlatUnit39

namespace CubeResidueGeometry
open CubeWalkCoverage Finset

def head (a q j : ℕ) : ℕ := a+j*q
def r (a q j : ℕ) : ℕ := radiusNat (head a q j)
def len (a q j : ℕ) : ℕ := 2*r a q j+1
def width (a q k : ℕ) : ℕ := 2*q*∑ j ∈ range k, len a q j

theorem cast_r {a q j : ℕ} (ha : 1 ≤ a) :
    (r a q j:ℤ)=omissionRadius (head a q j) := by
  unfold r radiusNat
  exact Int.toNat_of_nonneg (omission_radius_nonneg (by unfold head; omega))

theorem exact_block (b q : ℤ) :
    q*(2*omissionRadius b+1)+(3*q*b*(q+1)+q*(q^2-1))=(b+q)^3-b^3 := by
  rw [omission_radius_double];ring

theorem telescope (a q k : ℕ) (ha : 1 ≤ a) :
    ((q:ℤ)*∑ j ∈ range k,(len a q j:ℤ)) +
      ∑ j ∈ range k,(3*(q:ℤ)*(head a q j:ℤ)*((q:ℤ)+1)+(q:ℤ)*((q:ℤ)^2-1)) =
    (head a q k:ℤ)^3-(a:ℤ)^3 := by
  induction k with
  | zero => simp [head]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    let b : ℤ := head a q k
    have hnext : (head a q (k+1):ℤ)=b+(q:ℤ) := by simp [head,b,Nat.add_mul]
      <;> ring
    have hl : (len a q k:ℤ)=2*omissionRadius b+1 := by simp [len,cast_r ha,b]
    rw [hnext,hl]
    have E := exact_block b (q:ℤ)
    linarith only [E,ih]

theorem head_succ (a q j : ℕ) : head a q (j+1) = head a q j+q := by unfold head; ring
theorem head_le {a q i k : ℕ} (hi:i ≤ k) : head a q i ≤ head a q k := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right q hi) a

theorem sum_defect_upper {a q k N : ℕ} (hq : 1 ≤ q) (qN : q ≤ N) (he : head a q k ≤ N) :
      (∑ j ∈ range k,(3*(q:ℤ)*(head a q j:ℤ)*((q:ℤ)+1)+(q:ℤ)*((q:ℤ)^2-1)))
        ≤ 7*(q:ℤ)*(N:ℤ)^2 := by
  have hb (j : ℕ) (hj : j ∈ range k) : (head a q j:ℤ) ≤ (N:ℤ) :=
    by exact_mod_cast (head_le ((mem_range.mp hj).le)).trans he
  have hq' : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hN' : (q:ℤ) ≤ N := by exact_mod_cast qN
  have hK : (k:ℤ)*q ≤ N := by exact_mod_cast (show k*q ≤ N from by unfold head at he; omega)
  have hp : 0 ≤ (7*(q:ℤ)*(N:ℤ)) := by positivity
  calc
    _ ≤ ∑ j ∈ range k, 7*(q:ℤ)^2*(N:ℤ) := by
      apply sum_le_sum
      intro j hj
      have hh := hb j hj
      have hb0 : (0:ℤ) ≤ head a q j := by positivity
      have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (3*(q:ℤ)*((q:ℤ)+1)) by positivity)
      have h2 := mul_le_mul_of_nonneg_left (show (q:ℤ)+1 ≤ 2*q by omega)
        (show 0 ≤ 3*(q:ℤ)*N by positivity)
      have h3 := mul_le_mul_of_nonneg_left hN' (show 0 ≤ (q:ℤ)^2 by positivity)
      nlinarith only [h1,h2,h3,show (0:ℤ) ≤ q by positivity]
    _ = (k:ℤ)*(7*(q:ℤ)^2*(N:ℤ)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have H:=mul_le_mul_of_nonneg_left hK hp
      nlinarith only [H]

theorem block_cover_lower {a q k N T : ℕ}
    (ha:1 ≤ a) (hq:1 ≤ q) (qN:q ≤ N)
    (he:head a q k ≤ N) (hend:N<head a q k+q)
    (hT:T<(N+1)^3) (haN:a^3 ≤ N^2) :
    (2*(T:ℤ)+1) - (width a q k:ℤ) ≤  32*(q:ℤ)*((N:ℤ)+1)^2 := by
  have Def := sum_defect_upper hq qN he
  have Tel := telescope a q k ha
  have hwidth : (width a q k:ℤ)=2*((q:ℤ)*∑ j ∈ range k,(len a q j:ℤ)) := by
    unfold width
    push_cast
    ring
  have e0 : (0:ℤ) ≤ head a q k := by positivity
  have eN : (head a q k:ℤ) ≤ (N:ℤ)+1 := by exact_mod_cast (show head a q k ≤ N+1 by omega)
  have eU : (N:ℤ)+1 ≤ (head a q k:ℤ)+q := by exact_mod_cast (show N+1 ≤ head a q k+q by omega)
  have eGap : (N:ℤ)+1-(head a q k:ℤ) ≤ q := by omega
  have hsq : (head a q k:ℤ)^2 ≤ ((N:ℤ)+1)^2 := pow_le_pow_left₀ e0 eN 2
  have hm : (head a q k:ℤ)*((N:ℤ)+1) ≤ ((N:ℤ)+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right eN (show (0:ℤ) ≤ (N:ℤ)+1 by positivity)]
  have heFact :
      ((N:ℤ)+1)^3-(head a q k:ℤ)^3 =
      ((N:ℤ)+1-(head a q k:ℤ))*(((N:ℤ)+1)^2+((N:ℤ)+1)*(head a q k:ℤ)+(head a q k:ℤ)^2) := by ring
  have hL : 0 ≤ (N:ℤ)+1-(head a q k:ℤ) := by omega
  have hS : 0 ≤ ((N:ℤ)+1)^2+((N:ℤ)+1)*(head a q k:ℤ)+(head a q k:ℤ)^2 := by positivity
  have hSmall :
      ((N:ℤ)+1)^3-(head a q k:ℤ)^3 ≤ 3*(q:ℤ)*((N:ℤ)+1)^2 := by
    rw [heFact]
    have := mul_le_mul eGap (show ((N:ℤ)+1)^2+((N:ℤ)+1)*(head a q k:ℤ)+(head a q k:ℤ)^2
        ≤ 3*((N:ℤ)+1)^2 by nlinarith only [hsq,hm]) hS (by positivity : (0:ℤ) ≤ q)
    nlinarith only [this]
  have aZ : (a:ℤ)^3 ≤ (N:ℤ)^2 := by exact_mod_cast haN
  have tZ : (T:ℤ)<((N:ℤ)+1)^3 := by exact_mod_cast hT
  have Q : (1:ℤ) ≤ q := by exact_mod_cast hq
  have b1 : (N:ℤ)^2 ≤ ((N:ℤ)+1)^2 := by nlinarith only [show (0:ℤ) ≤ N by positivity]
  have b2 := mul_le_mul_of_nonneg_left b1 (show (0:ℤ) ≤ (q:ℤ) by positivity)
  have b3 := mul_le_mul_of_nonneg_right Q (show (0:ℤ) ≤ ((N:ℤ)+1)^2 by positivity)
  have b4 : (1:ℤ) ≤ (q:ℤ)*((N:ℤ)+1)^2 := by
    nlinarith only [b3,show (0:ℤ) ≤ N by positivity,sq_nonneg (N:ℤ)]
  linarith only [Tel,Def,hwidth,aZ,tZ,hSmall,b1,b2,b3,b4]

end CubeResidueGeometry

end CubeFlatUnit39

/- local dependency: CubeResiduePackets -/
section CubeFlatUnit40

namespace CubeResidueGeometry
open CubeWalkCoverage Finset

abbrev Slot := ℕ × (ℕ × Bool)
def slots (q k : ℕ) : Finset Slot := (range k) ×ˢ ((range q) ×ˢ univ)
def pos (a q : ℕ) (v : Slot) : ℕ := head a q v.1+v.2.1
def cube (a q : ℕ) (v : Slot) : ℤ :=
  if v.2.2 then (pos a q v:ℤ)^3 else -((pos a q v:ℤ)^3)

noncomputable def thin (a q : ℕ) (v : Slot) : Finset ℤ :=
  (omissionBand (r a q v.1)).image (fun x=>x+cube a q v)

noncomputable def bandColor (q R : ℕ) [NeZero q] (z : ZMod q) : Finset ℤ :=
  (omissionBand R).filter (fun x : ℤ => (x:ZMod q)=z)

noncomputable def thinColor (a q : ℕ) [NeZero q] (z : ZMod q) (v : Slot) : Finset ℤ :=
  (thin a q v).filter (fun x : ℤ => (x:ZMod q)=z)

theorem mem_slots {q k : ℕ} {v : Slot} : v∈slots q k ↔ v.1<k ∧ v.2.1<q := by
  simp [slots]

theorem r_mono {a q i j : ℕ} (ha : 1 ≤ a) (h : i ≤ j) : r a q i ≤ r a q j := by
  unfold r radiusNat
  apply Int.toNat_le_toNat
  apply omission_radius_le
  · change (1:ℤ) ≤ (head a q i:ℤ)
    exact_mod_cast (show 1 ≤ head a q i by unfold head;omega)
  · exact_mod_cast head_le h

theorem pos_succ {a q k : ℕ} {v : Slot} (h : v∈slots q k) :
    pos a q v+1 ≤ head a q k := by
  obtain ⟨j,i⟩ := mem_slots.mp h
  have hi:=head_le (a:=a) (q:=q) (show v.1+1 ≤ k by omega)
  rw [head_succ] at hi
  unfold pos
  omega

theorem pos_one {a q : ℕ} {v : Slot} (ha : 1 ≤ a) : 1 ≤ pos a q v := by
  unfold pos head;omega

theorem thin_subset_packet {a q : ℕ} {v : Slot} (ha : 1 ≤ a) :
    thin a q v ⊆ packet (pos a q v) v.2.2 := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  have hr : r a q v.1 ≤ radiusNat (pos a q v) := by
    unfold r radiusNat
    apply Int.toNat_le_toNat
    apply omission_radius_le
    · exact_mod_cast (show 1 ≤ head a q v.1 by unfold head;omega)
    · exact_mod_cast (show head a q v.1 ≤ pos a q v by unfold pos;omega)
  apply mem_image.mpr
  refine ⟨y,omissionBand_mono hr hy,?_⟩
  cases h : v.2.2 <;> simp [cube,h,sub_eq_add_neg] at he ⊢ <;> exact he

theorem slot_unique {a q k : ℕ} {u v : Slot} (hu : u∈slots q k) (hv : v∈slots q k)
    (h : pos a q u=pos a q v) (sgn : u.2.2=v.2.2) : u=v := by
  have eqj : u.1=v.1 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with H|H
    · have g := head_le (a:=a) (q:=q) (show u.1+1 ≤ v.1 by omega)
      rw [head_succ] at g
      have hi := (mem_slots.mp hu).2
      unfold pos at h; omega
    · have g := head_le (a:=a) (q:=q) (show v.1+1 ≤ u.1 by omega)
      rw [head_succ] at g
      have hi := (mem_slots.mp hv).2
      unfold pos at h; omega
  have eqi : u.2.1=v.2.1 := by unfold pos at h; rw [eqj] at h; omega
  exact Prod.ext eqj (Prod.ext eqi sgn)

theorem thin_disjoint {a q k : ℕ} (ha : 1 ≤ a) :
    (slots q k : Set Slot).PairwiseDisjoint (thin a q) := by
  intro u hu v hv hne
  apply Disjoint.mono (thin_subset_packet ha) (thin_subset_packet ha)
  have hu0 : (1:ℤ) ≤ (pos a q u:ℤ) := by exact_mod_cast (pos_one (v:=u) ha)
  have hv0 : (1:ℤ) ≤ (pos a q v:ℤ) := by exact_mod_cast (pos_one (v:=v) ha)
  by_cases hsgn : u.2.2=v.2.2
  · have ne : pos a q u ≠ pos a q v := fun he => hne (slot_unique (a:=a) hu hv he hsgn)
    rcases lt_or_gt_of_ne ne with h|h
    · rw [←hsgn];exact ordered_packet_disjoint hu0 (by exact_mod_cast h) _
    · rw [hsgn];exact (ordered_packet_disjoint hv0 (by exact_mod_cast h) _).symm
  · cases xu : u.2.2 <;> cases xv : v.2.2 <;> simp_all only [not_true_eq_false,ne_eq]
    · exact (opposite_packet_disjoint hv0 hu0).symm
    · exact opposite_packet_disjoint hu0 hv0

theorem thin_inside {a q k N T : ℕ} (ha : 1 ≤ a) (he : head a q k ≤ N) (hT : N^3 ≤ T)
    {v : Slot} (hv : v∈slots q k) :
    thin a q v ⊆ neighborCover (radiusNat (N:ℤ))
       (Icc (-(T:ℤ)) (T:ℤ)) := by
  intro x hx
  have p1 : (1:ℤ) ≤ (pos a q v:ℤ) := by exact_mod_cast (pos_one (v:=v) ha)
  have pN : pos a q v+1 ≤ N := (pos_succ hv).trans he
  have hPN : (pos a q v:ℤ) ≤ (N:ℤ) := by exact_mod_cast (show pos a q v ≤ N by omega)
  have hM : radiusNat (pos a q v) ≤ radiusNat (N:ℤ) :=
    Int.toNat_le_toNat (omission_radius_le p1 hPN)
  have hR : ((pos a q v:ℤ)+1)^3 ≤ (T:ℤ) := by
    exact_mod_cast (show (pos a q v+1)^3 ≤ T from (Nat.pow_le_pow_left pN 3).trans hT)
  exact packet_subset_bounded_neighbors _ _ _ _ p1 hM hR (thin_subset_packet ha hx)

theorem color_card (a q : ℕ) [NeZero q] (z : ZMod q) (v : Slot) :
    (thinColor a q z v).card =
      (bandColor q (r a q v.1) (z-(cube a q v:ZMod q))).card := by
  classical
  have s : thinColor a q z v =
      (bandColor q (r a q v.1) (z-(cube a q v:ZMod q))).image
         (fun x=>x+cube a q v) := by
    ext x
    unfold thinColor bandColor thin
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      rw [Int.cast_add] at hz
      exact eq_sub_of_add_eq hz
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rw [Int.cast_add,hz,sub_add_cancel]
  rw [s]
  exact card_image_of_injective _ (fun x y h=>by omega)

theorem color_limited_mass (a q k N T : ℕ) [NeZero q] (z : ZMod q)
    (ha : 1 ≤ a) (he : head a q k ≤ N) (hT : N^3 ≤ T) :
    (∑ v ∈ slots q k, (thinColor a q z v).card)
      ≤ (bandColor q T z).card + 2*radiusNat (N:ℤ)+1 := by
  classical
  let C := neighborCover (radiusNat (N:ℤ)) (Icc (-(T:ℤ)) (T:ℤ))
  let U := (slots q k).biUnion (thinColor a q z)
  have hsub : U ⊆ C := by
    intro x hx
    obtain ⟨v,hv,hvx⟩ := mem_biUnion.mp hx
    exact thin_inside ha he hT hv (mem_filter.mp hvx).1
  have zU : ∀ x∈U, (x:ZMod q)=z := by
    intro x hx
    obtain ⟨v,hv,hvx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hvx).2
  have Osub : (omittedWithin U) ⊆ bandColor q T z := by
    intro x hx
    obtain ⟨xu,xom⟩ := mem_filter.mp hx
    have Hx := (mem_filter.mp (hsub xu)).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Hx,xom⟩,zU x xu⟩
  have Lsub : U \ omittedWithin U ⊆ C \ omittedWithin C := by
    intro x hx
    obtain ⟨hu,hno⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hsub hu,?_⟩
    intro hC
    exact hno (mem_filter.mpr ⟨hu,(mem_filter.mp hC).2⟩)
  have H := ever_visited_neighbor_budget (radiusNat (N:ℤ)) (Icc (-(T:ℤ)) (T:ℤ))
  change (C \ omittedWithin C).card ≤ _ at H
  have hlo := (card_le_card Lsub).trans H
  have ho := card_le_card Osub
  have HU := card_sdiff_add_card_eq_card (show omittedWithin U ⊆ U from filter_subset _ _)
  have Hp : (slots q k : Set Slot).PairwiseDisjoint (thinColor a q z) := by
    intro u hu v hv hn
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (thin_disjoint ha hu hv hn)
  have hs : U.card = ∑ v ∈ slots q k, (thinColor a q z v).card := card_biUnion Hp
  omega

end CubeResidueGeometry

end CubeFlatUnit40

/- local dependency: CubeResiduePermute -/
section CubeFlatUnit41

namespace CubeResidueGeometry
open Finset

def finResidue (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i := (i.val:ZMod q)
  invFun x := ⟨x.val,ZMod.val_lt x⟩
  left_inv i := by
    ext
    exact (ZMod.val_natCast q i.val).trans (Nat.mod_eq_of_lt i.isLt)
  right_inv := ZMod.natCast_zmod_val

def signedShift (q b : ℕ) (s : Bool) : ZMod q ≃ ZMod q where
  toFun x := if s then (b:ZMod q)+x else -((b:ZMod q)+x)
  invFun x := (if s then x else -x)-(b:ZMod q)
  left_inv := by intro x; cases s <;> simp
  right_inv := by intro x; cases s <;> simp

/-- The signed arguments of one complete q-block cover ZMod q exactly once;
no assumption about surjectivity of the cube map appears. -/
theorem complete_signed_block {A : Type*} [AddCommMonoid A]
    (q : ℕ) [NeZero q] (b : ℕ) (s : Bool) (f : ZMod q → A) :
    (∑ i ∈ range q, f (if s then ((b+i:ℕ):ZMod q) else -((b+i:ℕ):ZMod q))) =
    ∑ x : ZMod q, f x := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv ((finResidue q).trans (signedShift q b s)) _ _
    (fun i => by cases s <;> simp [finResidue,signedShift])

end CubeResidueGeometry

end CubeFlatUnit41

/- local dependency: CubeResidueAverage -/
section CubeFlatUnit42

namespace CubeResidueGeometry
open CubeWalkCoverage Finset

theorem block_color_calc (a q j : ℕ) [NeZero q] (z : ZMod q) (s : Bool) :
    (∑ i ∈ range q,(thinColor a q z (j,(i,s))).card) =
     ∑ t : ZMod q, (bandColor q (r a q j) (z-t^3)).card := by
  rw [← complete_signed_block q (head a q j) s]
  apply sum_congr rfl
  intro i hi
  rw [color_card]
  have eq :
      (cube a q (j,(i,s)):ZMod q)=
        (if s then ((head a q j+i:ℕ):ZMod q) else -((head a q j+i:ℕ):ZMod q))^3 := by
    cases s <;> simp [cube,pos] <;> ring
  rw [eq]

theorem exact_color_mass (a q k N T : ℕ) [NeZero q] (z : ZMod q)
    (ha : 1 ≤ a) (he : head a q k ≤ N) (hT : N^3 ≤ T) :
    2*(∑ j ∈ range k, ∑ t : ZMod q, (bandColor q (r a q j) (z-t^3)).card)
      ≤ (bandColor q T z).card+2*radiusNat (N:ℤ)+1 := by
  have H := color_limited_mass a q k N T z ha he hT
  unfold slots at H
  rw [sum_product] at H
  have E (j : ℕ) :
      (∑ v ∈ (range q) ×ˢ (univ:Finset Bool), (thinColor a q z (j,v)).card) =
      2*(∑ t : ZMod q, (bandColor q (r a q j) (z-t^3)).card) := by
    rw [sum_product]
    simp only [Fintype.sum_bool]
    rw [sum_add_distrib,block_color_calc,block_color_calc]
    omega
  simp_rw [E, ← mul_sum] at H
  exact H

end CubeResidueGeometry

end CubeFlatUnit42

/- local dependency: CubeResidueScales -/
section CubeFlatUnit43

namespace CubeResidueGeometry
open CubeWalkCoverage Finset

theorem width_at_most {a q k N R : ℕ} (ha:1 ≤ a) (hq:1 ≤ q)
    (he:head a q k ≤ N) (hRN:N^3 ≤ R) :
    (width a q k:ℝ) ≤ 2*(R:ℝ)+1 := by
  have H := telescope a q k ha
  have ww : (width a q k:ℤ)=2*((q:ℤ)*∑ j ∈ range k, (len a q j:ℤ)) := by
    simp [width]; ring
  have hqz : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hs : 0 ≤ (∑ j ∈ range k,
        (3*(q:ℤ)*(head a q j:ℤ)*((q:ℤ)+1)+(q:ℤ)*((q:ℤ)^2-1))) := by
    apply sum_nonneg
    intro j hj
    have k2 : (1:ℤ) ≤ (q:ℤ)^2 := by nlinarith only [hqz,sq_nonneg ((q:ℤ)-1)]
    apply add_nonneg (by positivity)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr k2)
  have hw : (head a q k:ℤ)^3 ≤ (R:ℤ) :=
    by exact_mod_cast ((Nat.pow_le_pow_left he 3).trans hRN)
  have u : (width a q k:ℤ) ≤ 2*(R:ℤ)+1 := by
    linarith only [H,ww,hs,hw,show (0:ℤ) ≤ (a:ℤ)^3 by positivity]
  exact_mod_cast u

theorem complete_index (a q N : ℕ) (haN : a ≤ N) (hq : 0<q) :
    head a q ((N-a)/q) ≤ N ∧ N<head a q ((N-a)/q)+q := by
  have F := Nat.mod_add_div (N-a) q
  have B := Nat.mod_lt (N-a) hq
  unfold head
  rw [Nat.mul_comm ((N-a)/q) q]
  omega

theorem child_floor {a q j S : ℕ} (ha : S+2 ≤ a) : S ≤ r a q j := by
  have hz : (S:ℤ)+2 ≤ (head a q j:ℤ) := by
    exact_mod_cast (show S+2 ≤ head a q j by unfold head;omega)
  have h0 : (1:ℤ) ≤ (head a q j:ℤ) := by omega
  have h := omission_radius_double (head a q j:ℤ)
  have rZ : (r a q j:ℤ)=omissionRadius (head a q j) := cast_r (by omega)
  have h2 : 0 ≤ (head a q j:ℤ)-2 := by omega
  have hh0 := mul_nonneg (show 0 ≤ (head a q j:ℤ) by positivity) h2
  have d : (head a q j:ℤ)*((head a q j:ℤ)-1) ≥ (head a q j:ℤ) :=
    by nlinarith only [hh0]
  have hh : (S:ℤ) ≤ (r a q j:ℤ) := by nlinarith only [rZ,h,d,hz]
  exact_mod_cast hh

theorem budget_bound {N : ℕ} (hN:1 ≤ N) :
    (2*radiusNat (N:ℤ):ℝ)+1 ≤ 3*((N:ℝ)+1)^2 := by
  have hz : (1:ℤ) ≤ N := by exact_mod_cast hN
  have rZ : (radiusNat (N:ℤ):ℤ)=omissionRadius (N:ℤ) :=
    Int.toNat_of_nonneg (omission_radius_nonneg hz)
  have H := omission_radius_double (N:ℤ)
  have H' : (2*(radiusNat (N:ℤ):ℤ)+1) ≤ 3*((N:ℤ)+1)^2 := by
    nlinarith only [rZ,H,hz]
  exact_mod_cast H'

end CubeResidueGeometry

end CubeFlatUnit43

/- local dependency: CubeResidueNormalize -/
section CubeFlatUnit44

namespace CubeResidueGeometry
open CubeWalkCoverage Finset

noncomputable def D (q R : ℕ) [NeZero q] (z : ZMod q) : ℝ :=
  (q:ℝ)*(bandColor q R z).card/(2*(R:ℝ)+1)
noncomputable def Mix (q : ℕ) [NeZero q] (v : ZMod q → ℝ) (z : ZMod q) : ℝ :=
  (q:ℝ)⁻¹*∑ t : ZMod q,v (z-t^3)
noncomputable def weight (a q k j : ℕ) : ℝ :=
  2*(q:ℝ)*len a q j / width a q k

theorem real_width (a q k : ℕ) :
    (width a q k:ℝ) = 2*(q:ℝ)*∑ j ∈ range k,(len a q j:ℝ) := by
  simp [width]

theorem sum_weights {a q k : ℕ} (h : (0:ℝ)<width a q k) :
    ∑ j ∈ range k, weight a q k j = 1 := by
  simp_rw [weight,←sum_div,←mul_sum,←real_width]
  exact div_self h.ne'

theorem density_upper (q R : ℕ) [NeZero q] (z : ZMod q) : D q R z ≤ q := by
  classical
  have hb : (bandColor q R z).card ≤ (Icc (-(R:ℤ)) (R:ℤ)).card := by
    unfold bandColor omissionBand omittedWithin
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  rw [Int.card_Icc] at hb
  have H : (R:ℤ)+1-(-(R:ℤ)) = ((2*R+1:ℕ):ℤ) := by push_cast;ring
  rw [H,Int.toNat_natCast] at hb
  have hb' : (bandColor q R z).card ≤ 2*R+1 := hb
  have hz : ((bandColor q R z).card:ℝ) ≤ 2*(R:ℝ)+1 := by exact_mod_cast hb'
  unfold D
  apply (div_le_iff₀ (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem mixed_blocks (a q k N R : ℕ) [NeZero q] (z : ZMod q)
    (ha : 1 ≤ a) (he : head a q k ≤ N) (hRN : N^3 ≤ R)
    (q1 : 1 ≤ q) (wpos : 0<(width a q k:ℝ)) :
    (∑ j ∈ range k, weight a q k j * Mix q (D q (r a q j)) z) ≤
      D q R z+(q:ℝ)*((2*(R:ℝ)+1-width a q k)+(2*(radiusNat (N:ℤ):ℝ)+1))/width a q k := by
  have qpos : 0<(q:ℝ) := by exact_mod_cast q1
  have ws : (width a q k:ℝ) ≤ 2*(R:ℝ)+1 := width_at_most ha q1 he hRN
  let G (j:ℕ) : ℝ := ∑ t : ZMod q, ((bandColor q (r a q j) (z-t^3)).card:ℝ)
  have hmass : 2*(∑ j ∈ range k,G j) ≤
        ((bandColor q R z).card:ℝ)+2*(radiusNat (N:ℤ):ℝ)+1 := by
    unfold G
    exact_mod_cast exact_color_mass a q k N R z ha he hRN
  have eq (j : ℕ) : weight a q k j * Mix q (D q (r a q j)) z =
      (2*(q:ℝ)/width a q k)*G j := by
    have hmix : Mix q (D q (r a q j)) z = G j / (len a q j:ℝ) := by
      unfold Mix D G
      simp_rw [← sum_div, ← mul_sum]
      unfold len
      push_cast
      field_simp [qpos.ne'] <;> ring
    rw [hmix]
    unfold weight
    have L : (len a q j:ℝ) ≠ 0 := by unfold len; positivity
    field_simp [wpos.ne',L] <;> ring
  simp_rw [eq]
  rw [← mul_sum]
  have ub := density_upper q R z
  have p : 0 ≤ 2*(R:ℝ)+1-width a q k := sub_nonneg.mpr ws
  have extra := mul_le_mul_of_nonneg_right ub p
  have er : (D q R z)*(2*(R:ℝ)+1)=(q:ℝ)*(bandColor q R z).card := by
    unfold D
    exact div_mul_cancel₀ _ (by positivity)
  have hbound := mul_le_mul_of_nonneg_left hmass qpos.le
  refine le_of_mul_le_mul_right ?_ wpos
  have heq : (2*(q:ℝ)/width a q k)* (∑ j ∈ range k, G j)*width a q k =
       (q:ℝ)*(2*∑ j ∈ range k,G j) := by field_simp [wpos.ne'] <;> ring
  have hE :
      (D q R z+(q:ℝ)*((2*(R:ℝ)+1-width a q k)+(2*(radiusNat (N:ℤ):ℝ)+1))/width a q k)
       *width a q k =
      (D q R z)*(width a q k:ℝ)+(q:ℝ)*((2*(R:ℝ)+1-width a q k)+(2*(radiusNat (N:ℤ):ℝ)+1)) :=
        by field_simp [wpos.ne'] <;> ring
  rw [heq,hE]
  linarith only [extra,er,hbound]

end CubeResidueGeometry

end CubeFlatUnit44

/- local dependency: CubeResidueRecurrence -/
section CubeFlatUnit45

namespace CubeResidueGeometry
open Finset CubeWalkCoverage

theorem quantitative_residue_error {q N R W : ℕ}
    (hQ : 1 ≤ q) (hBig:128*q ≤ N) (hR : N^3 ≤ R)
    (hD : (2*(R:ℝ)+1) -(W:ℝ) ≤ 32*(q:ℝ)*((N:ℝ)+1)^2)
    (hV : 2*(radiusNat (N:ℤ):ℝ)+1 ≤ 3*((N:ℝ)+1)^2) :
    (0:ℝ)<W ∧
    (q:ℝ)*((2*(R:ℝ)+1-W)+(2*(radiusNat (N:ℤ):ℝ)+1))/W ≤
       140*(q:ℝ)^2/N := by
  have nq : (128:ℝ)*q ≤ N := by exact_mod_cast hBig
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hQ
  have npos : (0:ℝ)<N := by linarith
  have npow : (N:ℝ)^3 ≤ R := by exact_mod_cast hR
  have n2 : ((N:ℝ)+1)^2 ≤ 4*(N:ℝ)^2 := by
    have H := pow_le_pow_left₀ (show 0 ≤ (N:ℝ)+1 by positivity) (show (N:ℝ)+1 ≤ 2*N by linarith) 2
    nlinarith only [H]
  have cubic : 32*(q:ℝ)*((N:ℝ)+1)^2 ≤ (N:ℝ)^3 := by
    have A := mul_le_mul_of_nonneg_left n2 (show 0 ≤ (32:ℝ)*q by positivity)
    have B := mul_le_mul_of_nonneg_right nq (show 0 ≤ (N:ℝ)^2 by positivity)
    nlinarith only [A,B]
  have wmin : (N:ℝ)^3 ≤ W := by linarith only [hD,cubic,npow]
  have wpos : (0:ℝ)<W := (pow_pos npos 3).trans_le wmin
  refine ⟨wpos,?_⟩
  have htotal : (2*(R:ℝ)+1-W)+(2*(radiusNat (N:ℤ):ℝ)+1) ≤
      35*(q:ℝ)*((N:ℝ)+1)^2 := by
    have H := mul_le_mul_of_nonneg_right q1 (show 0 ≤ 3*((N:ℝ)+1)^2 by positivity)
    nlinarith only [hD,hV,H]
  apply (div_le_div_iff₀ wpos npos).mpr
  have h1 := mul_le_mul_of_nonneg_left htotal (show 0 ≤ (q:ℝ)*N by positivity)
  have h2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 35*(q:ℝ)^2*N by positivity)
  have h3 := mul_le_mul_of_nonneg_left wmin (show 0 ≤ 140*(q:ℝ)^2 by positivity)
  nlinarith only [h1,h2,h3]

theorem omitted_residue_recurrence (q : ℕ) [NeZero q] :
    ∀ S : ℕ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀,
      ∃ I : Finset ℕ, ∃ radius : ℕ → ℕ, ∃ w : ℕ → ℝ,
        (∀ j∈I,S ≤ radius j) ∧ (∀ j∈I,0 ≤ w j) ∧
        (∑ j∈I,w j)=1 ∧
        ∀ z : ZMod q, (∑ j∈I,w j*Mix q (D q (radius j)) z) ≤ D q R z+ε := by
  intro S ε hε
  let a : ℕ := S+2
  obtain ⟨P,hP⟩ := exists_nat_gt (140*(q:ℝ)^2/ε)
  let B : ℕ := (a^2+128*q+P)
  refine ⟨B^3,?_⟩
  intro R r0
  obtain ⟨N,hbelow,habove⟩ := exists_cube_scale R
  have hn : B ≤ N := by
    by_contra! nh
    have t : (N+1)^3 ≤ B^3 :=
      Nat.pow_le_pow_left (by omega) 3
    omega
  have h1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqa : 128*q ≤ N := by unfold B at hn;omega
  have qN : q ≤ N := by omega
  have ha1 : 1 ≤ a := by unfold a;omega
  have haN : a ≤ N := by
    have hsq : a ≤ a^2 := by
      conv_lhs => rw [←pow_one a]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    unfold B at hn
    omega
  have hpow : a^3 ≤ N^2 := by
    calc
      a^3 ≤ (a^2)^2 := by
        rw [pow_two (a^2),←pow_add]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ N^2 := Nat.pow_le_pow_left (by unfold B at hn;omega) 2
  let k := (N-a)/q
  obtain ⟨he,hend⟩ := complete_index a q N haN h1
  have Hdef := block_cover_lower ha1 h1 qN (k:=k) he hend habove hpow
  have Hd : (2*(R:ℝ)+1)-(width a q k:ℝ) ≤32*(q:ℝ)*((N:ℝ)+1)^2 := by
    exact_mod_cast Hdef
  obtain ⟨wp,Bound⟩ := quantitative_residue_error h1 hqa hbelow Hd (budget_bound (by omega))
  have npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hpN : (P:ℝ) ≤ N := by exact_mod_cast (show P ≤ N by unfold B at hn;omega)
  have eBound : 140*(q:ℝ)^2/N ≤ ε := by
    apply (div_le_iff₀ npos).mpr
    have H := (div_lt_iff₀ hε).mp (hP.trans_le hpN)
    nlinarith only [H]
  refine ⟨range k,r a q,weight a q k,?_,?_,sum_weights wp,?_⟩
  · intro j hj
    exact child_floor (by change S+2 ≤ a;unfold a;omega)
  · intro j hj
    unfold weight; positivity
  · intro z
    have hzErr := Bound.trans eBound
    exact (mixed_blocks a q k N R z ha1 he hbelow h1 wp).trans
      (by linarith only [hzErr])

end CubeResidueGeometry

end CubeFlatUnit45

/- local dependency: CubeOmissionMarkovTransfer -/
section CubeFlatUnit46

/-! Pure finite-depth transfer for H2. The indexing finset of child
radii may vary with the parent scale. There is no radius geometry here. -/
namespace CubeOmissionMarkovTransfer

open Finset
open scoped BigOperators

variable {G : Type*}

abbrev Endo (G : Type*) := Module.End ℝ (G → ℝ)

def WeightedRecurrence (P : Endo G) (v : ℕ → G → ℝ) : Prop :=
  ∀ S : ℕ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀,
    ∃ I : Finset ℕ, ∃ radius : ℕ → ℕ, ∃ w : ℕ → ℝ,
      (∀ s ∈ I, S ≤ radius s) ∧ (∀ s ∈ I, 0 ≤ w s) ∧ (∑ s ∈ I,w s) = 1 ∧
      ∀ a : G, (∑ s ∈ I,w s * P (v (radius s)) a) ≤ v R a + ε

theorem monotone_power (P : Endo G) (hP : Monotone P) (n : ℕ) :
    Monotone (P^n : Endo G) := by
  induction n with
  | zero =>
    intro f g h
    simpa only [pow_zero, Module.End.one_apply] using h
  | succ n ih =>
    intro f g h
    rw [pow_succ']
    exact hP (ih h)

theorem power_const (P : Endo G) (hP : ∀ c : ℝ, P (fun _ : G => c) = (fun _ => c))
    (n : ℕ) (c : ℝ) :
    (P^n : Endo G) (fun _ : G => c) = (fun _ => c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change P ((P^n : Endo G) (fun _ : G => c)) = _
    rw [ih,hP]

theorem one_level_back (P : Endo G) (hP : Monotone P)
    (hconst : ∀ c : ℝ, P (fun _ : G => c) = (fun _ => c))
    (v : ℕ → G → ℝ) (hrec : WeightedRecurrence P v)
    (k : ℕ) (c ε : ℝ) (hε : 0 < ε)
    (htail : ∃ S : ℕ, ∀ s ≥ S, ∀ a : G, c ≤ (P^(k+1) : Endo G) (v s) a) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ a : G, c-ε ≤ (P^k : Endo G) (v R) a := by
  obtain ⟨S,hS⟩ := htail
  obtain ⟨R₀,hR₀⟩ := hrec S ε hε
  refine ⟨R₀,?_⟩
  intro R hR a
  obtain ⟨I,radius,w,hs,hw,hwt,hrecR⟩ := hR₀ R hR
  have hp : (∑ s ∈ I, w s • P (v (radius s))) ≤ v R + fun _ : G => ε := by
    intro i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply] using hrecR i
  have hh := (monotone_power P hP k) hp a
  have he (s : ℕ) : (P^k : Endo G) (P (v s)) = (P^(k+1) : Endo G) (v s) := by
    rw [pow_succ]
    rfl
  simp only [map_sum,map_add,map_smul,he,power_const P hconst,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hlower : c ≤ ∑ s ∈ I, w s * (P^(k+1) : Endo G) (v (radius s)) a := by
    calc
      c = ∑ s ∈ I, w s*c := by rw [← sum_mul,hwt,one_mul]
      _ ≤ _ := sum_le_sum fun s hi => mul_le_mul_of_nonneg_left (hS (radius s) (hs s hi) a) (hw s hi)
  linarith

theorem finite_depth_back (P : Endo G) (hP : Monotone P)
    (hconst : ∀ c : ℝ, P (fun _ : G => c) = (fun _ => c))
    (v : ℕ → G → ℝ) (hrec : WeightedRecurrence P v)
    (k : ℕ) (c ε : ℝ) (hε : 0 < ε)
    (htail : ∃ S : ℕ, ∀ s ≥ S, ∀ a : G, c ≤ (P^k : Endo G) (v s) a) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ a : G, c-(k : ℝ)*ε ≤ v R a := by
  induction k generalizing c with
  | zero => simpa only [pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul,sub_zero] using htail
  | succ n ih =>
    obtain ⟨R₀,hR₀⟩ := ih (c-ε) (one_level_back P hP hconst v hrec n c ε hε htail)
    refine ⟨R₀,?_⟩
    intro R hR a
    have h := hR₀ R hR a
    push_cast
    linarith

end CubeOmissionMarkovTransfer

end CubeFlatUnit46

/- local dependency: CubeResidueInterface -/
section CubeFlatUnit47

namespace CubeResidueGeometry
open Finset CubeOmissionMarkovTransfer

/-- Bridge exact normalized physical recurrence into the abstract finite-depth
transfer interface, without assuming that the omission set is nonempty. -/
theorem weightedRecurrence_interface (q : ℕ) [NeZero q]
    (P : Endo (ZMod q)) (v : ℕ → ZMod q → ℝ)
    (hP : ∀ f, P f = Mix q f) (hv : ∀ n, v n = D q n) :
    WeightedRecurrence P v := by
  intro S ε hε
  obtain ⟨R₀,hR₀⟩ := omitted_residue_recurrence q S ε hε
  refine ⟨R₀,?_⟩
  intro R hR
  obtain ⟨I,radius,w,hS,hw,hsum,hm⟩ := hR₀ R hR
  refine ⟨I,radius,w,hS,hw,hsum,?_⟩
  intro z
  simpa only [hP,hv] using hm z

end CubeResidueGeometry

end CubeFlatUnit47

/- local dependency: CubeOmissionMarkovKernel -/
section CubeFlatUnit48

/-! Exact cubic residue averaging and the finite primitive bound obtained
from the two allowed increments 0 and 1. -/
namespace CubeOmissionMarkovKernel

open Finset CubeOmissionMarkovTransfer
open scoped BigOperators

variable (Q : ℕ) [NeZero Q]

noncomputable def average : Endo (ZMod Q) where
  toFun f y := (Q : ℝ)⁻¹*∑ r : ZMod Q, f (y-r^3)
  map_add' f g := by ext y; simp only [Pi.add_apply,sum_add_distrib,mul_add]
  map_smul' c f := by
    ext y
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,←mul_sum]
    rw [mul_left_comm]

theorem average_apply (f : ZMod Q → ℝ) (a : ZMod Q) :
    average Q f a = (Q : ℝ)⁻¹*∑ r : ZMod Q, f (a-r^3) := rfl

theorem average_monotone : Monotone (average Q) := by
  intro f g h a
  change (Q : ℝ)⁻¹*(∑ r : ZMod Q,f (a-r^3)) ≤ (Q : ℝ)⁻¹*(∑ r : ZMod Q,g (a-r^3))
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => h (a-r^3))) (by positivity)

theorem average_constant (c : ℝ) : average Q (fun _ : ZMod Q => c) = (fun _ => c) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  funext a
  rw [average_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hQr,one_mul]

theorem average_sum (f : ZMod Q → ℝ) :
    (∑ a : ZMod Q, average Q f a) = ∑ a : ZMod Q,f a := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simp only [average_apply,←mul_sum]
  rw [sum_comm]
  have hseq (r : ZMod Q) : (∑ a : ZMod Q,f (a-r^3)) = ∑ a : ZMod Q,f a :=
    Fintype.sum_equiv (Equiv.subRight (r^3)) _ _ (fun _ => rfl)
  simp only [hseq,sum_const,card_univ,ZMod.card,nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hQr,one_mul]

theorem average_power_nonneg (n : ℕ) (f : ZMod Q → ℝ) (hf : ∀ a, 0 ≤ f a)
    (a : ZMod Q) : 0 ≤ (average Q ^ n : Endo (ZMod Q)) f a := by
  have h := monotone_power (average Q) (average_monotone Q) n
    (show (0 : ZMod Q → ℝ) ≤ f from hf) a
  simpa only [map_zero,Pi.zero_apply] using h

theorem average_power_sum (n : ℕ) (f : ZMod Q → ℝ) :
    (∑ a : ZMod Q, (average Q ^ n : Endo (ZMod Q)) f a) = ∑ a : ZMod Q, f a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply,average_sum Q,ih]

theorem one_index_lower (f : ZMod Q → ℝ) (hf : ∀ a, 0 ≤ f a) (a r : ZMod Q) :
    (Q : ℝ)⁻¹*f (a-r^3) ≤ average Q f a := by
  rw [average_apply]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun i (_ : i ∈ univ) => hf (a-i^3)) (mem_univ r)) (by positivity)

/-- A prescribed path of length n, with t unit increments and n−t zero
increments, contributes its full weight. -/
theorem path_lower (f : ZMod Q → ℝ) (hf : ∀ a, 0 ≤ f a) (x : ZMod Q) :
    ∀ n t : ℕ, t ≤ n →
      ((Q : ℝ)⁻¹)^n*f x ≤ (average Q ^ n : Endo (ZMod Q)) f (x+(t : ZMod Q)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have he : t=0 := by omega
    subst t
    simp only [pow_zero,one_mul,Nat.cast_zero,add_zero,Module.End.one_apply,le_refl]
  | succ n ih =>
    intro t ht
    let g := (average Q ^ n : Endo (ZMod Q)) f
    have hg : ∀ a : ZMod Q, 0 ≤ g a := average_power_nonneg Q n f hf
    have hQ : 0 ≤ (Q : ℝ)⁻¹ := by positivity
    rw [pow_succ',pow_succ',mul_assoc]
    change (Q : ℝ)⁻¹ * (((Q : ℝ)⁻¹)^n*f x) ≤ average Q g (x+(t : ZMod Q))
    cases t with
    | zero =>
      have h := one_index_lower Q g hg x 0
      simp only [zero_pow (by decide : (3:ℕ) ≠ 0), sub_zero] at h
      simpa only [Nat.cast_zero, add_zero] using
        (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_zero,add_zero] using ih 0 (Nat.zero_le n)) hQ).trans h
    | succ t =>
      have h := one_index_lower Q g hg (x+((t+1 : ℕ) : ZMod Q)) 1
      rw [one_pow,Nat.cast_add,Nat.cast_one,← add_assoc,add_sub_cancel_right] at h
      simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_assoc] using
        (mul_le_mul_of_nonneg_left (ih t (by omega)) hQ).trans h

theorem primitive_block_lower (f : ZMod Q → ℝ) (hf : ∀ a, 0 ≤ f a) (y : ZMod Q) :
    ((Q : ℝ)⁻¹)^Q*(∑ x : ZMod Q,f x) ≤ (average Q ^ Q : Endo (ZMod Q)) f y := by
  classical
  let u (x a : ZMod Q) : ℝ := if x=a then f x else 0
  have hsum : (∑ x : ZMod Q,u x) = f := by
    funext a
    simp only [Finset.sum_apply,u,sum_ite_eq',mem_univ,ite_true]
  have hu (x a : ZMod Q) : 0 ≤ u x a := by
    dsimp [u]
    split
    · exact hf x
    · exact le_rfl
  have h (x : ZMod Q) : ((Q : ℝ)⁻¹)^Q*f x ≤ (average Q ^ Q : Endo (ZMod Q)) (u x) y := by
    let t := (y-x).val
    have ht : t ≤ Q := (ZMod.val_lt (y-x)).le
    have he : x+(t : ZMod Q) = y := by
      dsimp only [t]
      rw [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
    have hh := path_lower Q (u x) (hu x) x Q t ht
    rw [he] at hh
    simpa only [u,if_pos rfl] using hh
  calc
    _ = ∑ x : ZMod Q, ((Q : ℝ)⁻¹)^Q*f x := by rw [mul_sum]
    _ ≤ ∑ x : ZMod Q, (average Q ^ Q : Endo (ZMod Q)) (u x) y :=
      sum_le_sum (fun x _ => h x)
    _ = (average Q ^ Q : Endo (ZMod Q)) (∑ x : ZMod Q,u x) y := by rw [map_sum,Finset.sum_apply]
    _ = _ := by rw [hsum]

end CubeOmissionMarkovKernel

end CubeFlatUnit48

/- local dependency: CubeOmissionMarkovMixing -/
section CubeFlatUnit49

/-! Uniform eventual density after finite Markov mixing; the number of
steps may depend on Q, but the final lower fraction does not. -/
namespace CubeOmissionMarkovMixing

open Finset CubeOmissionMarkovTransfer CubeOmissionMarkovKernel
open scoped BigOperators

variable (Q : ℕ) [NeZero Q]

noncomputable def mixingWeight : ℝ := ((Q : ℝ)⁻¹)^Q

theorem mixingWeight_pos : 0 < mixingWeight Q := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  exact pow_pos (inv_pos.mpr hQ) _

theorem mixingWeight_le_one : mixingWeight Q ≤ 1 := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : (0:ℝ)<Q := lt_of_lt_of_le zero_lt_one hQ
  exact pow_le_one₀ (inv_nonneg.mpr hQ'.le) (by simpa only [one_div,inv_one] using
    (one_div_le_one_div_of_le zero_lt_one hQ))

theorem improve_floor (f : ZMod Q → ℝ) (c δ : ℝ)
    (hc : c ≤ δ) (hf : ∀ a : ZMod Q, c ≤ f a)
    (hmass : δ*(Q : ℝ) ≤ ∑ a : ZMod Q, f a) (y : ZMod Q) :
    c+mixingWeight Q*(δ-c) ≤ (average Q ^ Q : Endo (ZMod Q)) f y := by
  let g : ZMod Q → ℝ := f - fun _ => c
  have hg : ∀ a, 0 ≤ g a := fun a => sub_nonneg.mpr (hf a)
  have h := primitive_block_lower Q g hg y
  have hs : (∑ a : ZMod Q, g a) = (∑ a : ZMod Q, f a)-(Q : ℝ)*c := by
    simp only [g,Pi.sub_apply,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hp : (average Q ^ Q : Endo (ZMod Q)) g y =
      (average Q ^ Q : Endo (ZMod Q)) f y - c := by
    simp only [g,map_sub,power_const (average Q) (average_constant Q),Pi.sub_apply]
  rw [hs,hp] at h
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hm : δ-c ≤ (∑ a : ZMod Q,f a)-(Q : ℝ)*c := by
    have hh := mul_le_mul_of_nonneg_right hQ (sub_nonneg.mpr hc)
    nlinarith
  have ht := mul_le_mul_of_nonneg_left hm (mixingWeight_pos Q).le
  change mixingWeight Q*((∑ a : ZMod Q,f a)-(Q : ℝ)*c) ≤ _ at h
  linarith

theorem lift_floor_iterate (n : ℕ) (f : ZMod Q → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hf : ∀ a, 0 ≤ f a)
    (hmass : δ*(Q : ℝ) ≤ ∑ a : ZMod Q,f a) (y : ZMod Q) :
    δ*(1-(1-mixingWeight Q)^n) ≤ (average Q ^ (Q*n) : Endo (ZMod Q)) f y := by
  induction n generalizing y with
  | zero => simpa only [pow_zero,sub_self,mul_zero,Nat.mul_zero,Module.End.one_apply] using hf y
  | succ n ih =>
    let g := (average Q ^ (Q*n) : Endo (ZMod Q)) f
    let c := δ*(1-(1-mixingWeight Q)^n)
    have hα₁ : mixingWeight Q ≤ 1 := mixingWeight_le_one Q
    have hα₂ : 0 < mixingWeight Q := mixingWeight_pos Q
    have hγ : 0 ≤ 1-mixingWeight Q := sub_nonneg.mpr hα₁
    have hc : c ≤ δ := by
      dsimp [c]
      have h := mul_nonneg hδ (pow_nonneg hγ n)
      nlinarith
    have hmg : δ*(Q : ℝ) ≤ ∑ a : ZMod Q, g a := by
      dsimp [g]
      rw [average_power_sum Q]
      exact hmass
    have h := improve_floor Q g c δ hc ih hmg y
    have hEq : δ*(1-(1-mixingWeight Q)^(n+1)) = c+mixingWeight Q*(δ-c) := by
      dsimp [c]
      rw [pow_succ]
      ring
    rw [hEq,Nat.mul_succ,add_comm (Q*n) Q,pow_add]
    exact h

theorem finite_half_decay (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ n : ℕ, (1-a)^n ≤ 1/2 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/a)
  have hn' : 1 ≤ (n : ℝ)*a := (div_le_iff₀ ha).mp hn
  have hbernoulli (j : ℕ) : 1+(j : ℝ)*a ≤ (1+a)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hh := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 1+a by linarith)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg a)]
  have hbase : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hsq := mul_le_mul_of_nonneg_right ha' ha.le
  have hle : (1-a^2)^n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg a])
  have ht : (1-a)^n*(1+a)^n ≤ 1 := by
    rw [←mul_pow,show (1-a)*(1+a)=1-a^2 by ring]
    exact hle
  have hh := mul_le_mul_of_nonneg_left ((show (2:ℝ) ≤ 1+(n:ℝ)*a by linarith).trans (hbernoulli n))
    (pow_nonneg hbase n)
  exact ⟨n,by nlinarith [hh.trans ht]⟩

theorem finite_mix (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ k : ℕ, ∀ f : ZMod Q → ℝ, (∀ a, 0 ≤ f a) →
      δ*(Q : ℝ) ≤ (∑ a : ZMod Q,f a) →
      ∀ y : ZMod Q, δ/2 ≤ (average Q ^ k : Endo (ZMod Q)) f y := by
  obtain ⟨n,hn⟩ := finite_half_decay (mixingWeight Q) (mixingWeight_pos Q) (mixingWeight_le_one Q)
  refine ⟨Q*n,?_⟩
  intro f hf hm y
  refine le_trans ?_ (lift_floor_iterate Q n f δ hδ hf hm y)
  have h := mul_le_mul_of_nonneg_left hn hδ
  nlinarith

theorem eventual_uniform_residue_floor (v : ℕ → ZMod Q → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ R a, 0 ≤ v R a)
    (ht : ∃ R₀ : ℕ, ∀ R ≥ R₀, δ*(Q : ℝ) ≤ ∑ a : ZMod Q,v R a)
    (hrec : WeightedRecurrence (average Q) v) :
    ∃ R₁ : ℕ, ∀ R ≥ R₁, ∀ a : ZMod Q, δ/4 ≤ v R a := by
  obtain ⟨k,hk⟩ := finite_mix Q δ hδ.le
  obtain ⟨R₀,hR₀⟩ := ht
  let ε : ℝ := δ/(4*((k : ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R₁,hR₁⟩ := finite_depth_back (average Q) (average_monotone Q) (average_constant Q)
    v hrec k (δ/2) ε hε ⟨R₀,fun R hR a => hk (v R) (hn R) (hR₀ R hR) a⟩
  refine ⟨R₁,?_⟩
  intro R hR a
  have hb : (k : ℝ)*ε ≤ δ/4 := by
    dsimp [ε]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*((k:ℝ)+1))).mpr
    nlinarith
  linarith [hR₁ R hR a]

end CubeOmissionMarkovMixing

end CubeFlatUnit49

/- local dependency: CubeFourierRootMultiplicity -/
section CubeFlatUnit50

/-! The exact periodic cube-root multiplicity Fourier expansion used
    in the positive lattice model. -/
namespace CubeFourierRootMultiplicity

open Finset AddChar
open scoped BigOperators

variable (Q : ℕ) [NeZero Q]

def rootCount (x : ZMod Q) : ℕ :=
  ((univ : Finset (ZMod Q)).filter (fun r => r^3=x)).card

def rootComplex (x : ZMod Q) : ℂ := (rootCount Q x : ℂ)

noncomputable def completeFactor (k : ZMod Q) : ℂ :=
  (Q : ℂ)⁻¹ * ∑ r : ZMod Q, ZMod.stdAddChar (-((r^3)*k))

theorem dft_rootComplex (k : ZMod Q) :
    ZMod.dft (rootComplex Q) k = ∑ r : ZMod Q, ZMod.stdAddChar (-((r^3)*k)) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  calc
    _ = ∑ x : ZMod Q, ∑ r ∈ (univ : Finset (ZMod Q)) with r^3=x,
      ZMod.stdAddChar (-(x*k)) := by
      apply sum_congr rfl
      intro x hx
      simp [rootComplex,rootCount,sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ x : ZMod Q, ∑ r ∈ (univ : Finset (ZMod Q)) with r^3=x,
      ZMod.stdAddChar (-((r^3)*k)) := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun r hr => ?_
      rw [(mem_filter.mp hr).2]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem rootComplex_fourier_expansion (x : ZMod Q) :
    rootComplex Q x = ∑ k : ZMod Q, ZMod.stdAddChar (k*x) * completeFactor Q k := by
  have h := (ZMod.dft (N := Q) (E := ℂ)).symm_apply_apply (rootComplex Q)
  have hx := congrFun h x
  rw [ZMod.invDFT_apply] at hx
  rw [← hx]
  simp only [smul_eq_mul, completeFactor, dft_rootComplex, mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

theorem sum_rootCount (Q : ℕ) [NeZero Q] :
    (∑ x : ZMod Q, rootCount Q x) = Q := by
  unfold rootCount
  rw [← card_eq_sum_card_fiberwise (fun (_ : ZMod Q) _ => mem_univ _), card_univ, ZMod.card]

end CubeFourierRootMultiplicity

end CubeFlatUnit50

/- local dependency: CubeFourierFiniteTransfer -/
section CubeFlatUnit51

/-! Counting-measure DFT Parseval and Fourier multiplier transfer.
    Theorems are generic in the finite cyclic modulus. -/
namespace CubeFourierFiniteTransfer

open Finset AddChar
open scoped BigOperators ComplexConjugate

variable (L : ℕ) [NeZero L]

theorem conj_stdAddChar (x : ZMod L) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [map_neg_eq_inv]
  have hn : Complex.normSq (ZMod.stdAddChar x)=1 := by
    simp [Complex.normSq_eq_norm_sq,AddChar.norm_apply]
  have h := Complex.mul_conj (ZMod.stdAddChar x)
  rw [hn,Complex.ofReal_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem conj_dft (f : ZMod L → ℂ) (k : ZMod L) :
    conj (ZMod.dft f k) = ∑ j : ZMod L, ZMod.stdAddChar (j*k) * conj (f j) := by
  simp only [ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,conj_stdAddChar,neg_neg]

theorem dft_positive_invert (f : ZMod L → ℂ) (j : ZMod L) :
    (∑ k : ZMod L, ZMod.stdAddChar (j*k)*ZMod.dft f k) = (L : ℂ)*f j := by
  have h := congrFun (ZMod.dft_dft f) (-j)
  simpa only [ZMod.dft_apply (ZMod.dft f), mul_neg, neg_neg, mul_comm _ j, smul_eq_mul] using h

theorem finite_parseval (f : ZMod L → ℂ) :
    (∑ k : ZMod L, ‖ZMod.dft f k‖^2) = (L : ℝ)*(∑ j : ZMod L, ‖f j‖^2) := by
  have h : (∑ k : ZMod L, ((‖ZMod.dft f k‖^2 : ℝ) : ℂ)) =
      (L : ℂ)*(∑ j : ZMod L, ((‖f j‖^2 : ℝ) : ℂ)) := calc
    _ = ∑ k : ZMod L, ZMod.dft f k*conj (ZMod.dft f k) := by
      exact sum_congr rfl (fun k _ => by rw [Complex.ofReal_pow,Complex.mul_conj'])
    _ = ∑ k : ZMod L, ∑ j : ZMod L,
        (ZMod.stdAddChar (j*k)*ZMod.dft f k)*conj (f j) := by
      simp only [conj_dft,mul_sum]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => by ring))
    _ = ∑ j : ZMod L, ((L : ℂ)*f j)*conj (f j) := by
      rw [sum_comm]
      simp only [← sum_mul, dft_positive_invert]
    _ = _ := by
      simp only [mul_assoc,Complex.mul_conj',mul_sum,Complex.ofReal_pow]
  have h' := congrArg Complex.re h
  push_cast at h'
  exact_mod_cast h

noncomputable def convolution (f g : ZMod L → ℂ) (x : ZMod L) : ℂ :=
  ∑ y : ZMod L, f y*g (x-y)

theorem dft_convolution (f g : ZMod L → ℂ) (k : ZMod L) :
    ZMod.dft (convolution L f g) k = ZMod.dft f k * ZMod.dft g k := by
  classical
  have hs (x y : ZMod L) : -(x*k) = -(y*k)-((x-y)*k) := by ring
  rw [ZMod.dft_apply]
  simp only [convolution,smul_eq_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y : ZMod L, ∑ x : ZMod L,
      (ZMod.stdAddChar (-(y*k))*f y) *
        (ZMod.stdAddChar (-((x-y)*k))*g (x-y)) := by
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [hs x y,sub_eq_add_neg,map_add_eq_mul]
      ring
    _ = ∑ y : ZMod L, (ZMod.stdAddChar (-(y*k))*f y) * ZMod.dft g k := by
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum,ZMod.dft_apply]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = _ := by rw [← sum_mul,ZMod.dft_apply]; rfl

theorem convolution_l2_bound (f g : ZMod L → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ∀ k : ZMod L, ‖ZMod.dft g k‖ ≤ ε) :
    (∑ x : ZMod L, ‖convolution L f g x‖^2) ≤ ε^2 * (∑ x : ZMod L, ‖f x‖^2) := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hsum : (∑ k : ZMod L, ‖ZMod.dft (convolution L f g) k‖^2) ≤
      ε^2*(∑ k : ZMod L, ‖ZMod.dft f k‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [dft_convolution,norm_mul,mul_pow,mul_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hg k) 2) (by positivity)
  rw [finite_parseval,finite_parseval] at hsum
  by_contra! hn
  have ht := mul_lt_mul_of_pos_left hn hL
  rw [mul_left_comm (L : ℝ)] at ht
  exact (not_lt_of_ge hsum) ht

end CubeFourierFiniteTransfer

end CubeFlatUnit51

/- local dependency: CubeFourierLinear -/
section CubeFlatUnit52

/-! Linear exponential sums: reusable first building block for cubic Weyl. -/
namespace CubeFourierLinear

open scoped BigOperators
open Finset

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_int_cast (j : ℤ) : e (j : ℝ) = 1 := by
  unfold e
  rw [show Complex.I * ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) =
    (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ)*x) = (e x)^n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def circleDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma chord_lower (x : ℝ) : 4 * circleDist x ≤ ‖e x - 1‖ := by
  let r := x - (round x : ℝ)
  have hxr : x = r + (round x : ℝ) := by simp [r]
  have he : e x = e r := by
    calc
      e x = e (r + (round x : ℝ)) := congrArg e hxr
      _ = e r := by rw [e_add, e_int_cast, mul_one]
  have hr : |r| ≤ 1/2 := abs_sub_round x
  have hrπ : |Real.pi * r| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hrπ
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  have hsin' : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    convert hsin using 1
    field_simp [Real.pi_ne_zero]
  have harg : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  rw [he, e, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change 4 * |r| ≤ 2 * |Real.sin (Real.pi * r)|
  linarith

lemma norm_geom_le_length {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ j ∈ range n, z^j‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ j ∈ range n, ‖z^j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow, hz]

lemma norm_geom_mul_chord_le_two {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (‖∑ j ∈ range n, z^j‖) * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z^n - 1‖ ≤ ‖z^n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simpa [norm_pow, hz] using (by norm_num : (1 : ℝ) + 1 = 2)

/-- Triangle bound, valid for any starting phase, including integral frequency. -/
theorem affine_phase_le_length (α β : ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, e (β+(j : ℝ)*α)‖ ≤ n := by
  simp_rw [e_add, e_nat_mul, ← mul_sum, norm_mul, norm_e β, one_mul]
  exact norm_geom_le_length (norm_e α) n

/-- Oscillatory bound in a product form that remains meaningful at frequency 0. -/
theorem affine_phase_mul_dist_le_half (α β : ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, e (β + (j : ℝ)*α)‖ * circleDist α ≤ 1/2 := by
  simp_rw [e_add, e_nat_mul, ← mul_sum, norm_mul, norm_e β, one_mul]
  let S : ℝ := ‖∑ j ∈ range n, (e α)^j‖
  have hs : 0 ≤ S := norm_nonneg _
  have h1 : S * ‖e α - 1‖ ≤ 2 := norm_geom_mul_chord_le_two (norm_e α) n
  have h2 : S * (4 * circleDist α) ≤ S * ‖e α - 1‖ :=
    mul_le_mul_of_nonneg_left (chord_lower α) hs
  change S * circleDist α ≤ 1/2
  nlinarith [h2.trans h1]

theorem affine_phase_le_min (α β : ℝ) (n : ℕ) (hα : 0 < circleDist α) :
    ‖∑ j ∈ range n, e (β + (j : ℝ)*α)‖ ≤ min (n : ℝ) (1/(2*circleDist α)) := by
  refine le_min (affine_phase_le_length α β n) ?_
  apply (le_div_iff₀ (by positivity)).2
  have h := affine_phase_mul_dist_le_half α β n
  nlinarith

end CubeFourierLinear

end CubeFlatUnit52

/- local dependency: CubeFourierModelKernel -/
section CubeFlatUnit53

/-! Exact Fourier expansion of a finite lattice profile multiplied by
    periodic cube-root multiplicity. Arbitrary sample weights are allowed. -/
namespace CubeFourierModelKernel

open Finset CubeFourierRootMultiplicity CubeFourierLinear
open scoped BigOperators

variable (Q : ℕ) [NeZero Q]

theorem stdChar_int_eq_e (m : ℤ) :
    ZMod.stdAddChar (m : ZMod Q) = e ((m : ℝ)/(Q : ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

theorem rootComplex_negative_expansion (m : ℤ) :
    rootComplex Q (m : ZMod Q) =
      ∑ k : ZMod Q, completeFactor Q (-k)*e (-(k.val : ℝ)*(m : ℝ)/(Q : ℝ)) := by
  calc
    _ = ∑ k : ZMod Q, ZMod.stdAddChar (k*(m : ZMod Q))*completeFactor Q k :=
      rootComplex_fourier_expansion Q _
    _ = ∑ k : ZMod Q, ZMod.stdAddChar ((-k)*(m : ZMod Q))*completeFactor Q (-k) := by
      symm
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => rfl)
    _ = _ := by
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_comm (ZMod.stdAddChar _)]
      congr 1
      have hcast : (-k)*(m : ZMod Q) = ((-(k.val : ℤ)*m : ℤ) : ZMod Q) := by
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hcast,stdChar_int_eq_e]
      push_cast
      rfl

noncomputable def weightedModel (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j ∈ range (7*M),
    rootComplex Q ((M+j : ℕ) : ZMod Q)*(w j : ℂ)*e (θ*((M+j : ℕ) : ℝ))

noncomputable def weightedSampler (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j ∈ range (7*M),(w j : ℂ)*e (θ*((M+j : ℕ) : ℝ))

theorem weightedModel_exact_expansion (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) :
    weightedModel Q M w θ =
    ∑ k : ZMod Q, completeFactor Q (-k)*weightedSampler M w (θ-(k.val : ℝ)/(Q : ℝ)) := by
  unfold weightedModel weightedSampler
  calc
    _ = (M : ℂ)⁻¹ * ∑ j ∈ range (7*M), ∑ k : ZMod Q,
       completeFactor Q (-k)*((w j : ℂ)*e ((θ-(k.val : ℝ)/(Q : ℝ))*((M+j : ℕ) : ℝ))) := by
      congr 1
      refine sum_congr rfl (fun j _ => ?_)
      have hx : rootComplex Q ((M+j : ℕ) : ZMod Q) =
          ∑ k : ZMod Q, completeFactor Q (-k)*e (-(k.val : ℝ)*((M+j : ℕ) : ℝ)/(Q : ℝ)) := by
        simpa only [Int.cast_natCast] using rootComplex_negative_expansion Q ((M+j : ℕ) : ℤ)
      rw [hx,sum_mul,sum_mul]
      refine sum_congr rfl (fun k _ => ?_)
      have heq : e ((θ-(k.val : ℝ)/(Q : ℝ))*((M+j : ℕ) : ℝ)) =
          e (-(k.val : ℝ)*((M+j : ℕ) : ℝ)/(Q : ℝ))*e (θ*((M+j : ℕ) : ℝ)) := by
        rw [←e_add]
        congr 1
        ring
      rw [heq]
      ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [←mul_sum]
      ring

end CubeFourierModelKernel

end CubeFlatUnit53

/- local dependency: CubeFourierNearestHarmonic -/
section CubeFlatUnit54

/-! At most one mesh frequency can be within half a mesh step.
    The statement allows arbitrary α on the real line. -/
namespace CubeFourierNearestHarmonic

open CubeFourierLinear

noncomputable def nearestIndex (Q : ℕ) (α : ℝ) : ℤ :=
  round ((Q : ℝ)*α)

theorem nearest_index_close (Q : ℕ) (hQ : 0 < Q) (α : ℝ) :
    |α-(nearestIndex Q α : ℝ)/(Q : ℝ)| ≤ 1/(2*(Q : ℝ)) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hm := abs_sub_round ((Q : ℝ)*α)
  have he : α-(nearestIndex Q α : ℝ)/(Q : ℝ) =
      (((Q : ℝ)*α)-(nearestIndex Q α : ℝ))/(Q : ℝ) := by field_simp
  rw [he,abs_div,abs_of_pos hQ']
  calc
    _ ≤ (1/2)/(Q : ℝ) := div_le_div_of_nonneg_right hm hQ'.le
    _ = _ := by ring

theorem other_residue_dist_lower (Q : ℕ) (hQ : 0 < Q) (α : ℝ) (b : ℤ)
    (hb : (b : ZMod Q) ≠ (nearestIndex Q α : ZMod Q)) :
    1/(2*(Q : ℝ)) ≤ circleDist (α-(b : ℝ)/(Q : ℝ)) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let t : ℤ := round (α-(b : ℝ)/(Q : ℝ))
  let k : ℤ := nearestIndex Q α
  let v : ℤ := b+(Q : ℤ)*t
  have hvmod : (v : ZMod Q) = (b : ZMod Q) := by
    dsimp [v]
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]
  have hvk : v ≠ k := by
    intro h
    apply hb
    change (b : ZMod Q) = (k : ZMod Q)
    rw [← h, hvmod]
  have hvk_abs : (1:ℤ) ≤ |v-k| := by
    have hp : 0 < |v-k| := abs_pos.mpr (sub_ne_zero.mpr hvk)
    omega
  have hgap : (1:ℝ) ≤ |(v : ℝ)-(k : ℝ)| := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast hvk_abs
  have hround : |(Q:ℝ)*α-(k : ℝ)| ≤ 1/2 := abs_sub_round _
  have hnear : (1:ℝ)/2 ≤ |(Q:ℝ)*α-(v : ℝ)| := by
    have he : (v : ℝ)-(k : ℝ) =
      ((v : ℝ)-(Q:ℝ)*α)+((Q:ℝ)*α-(k : ℝ)) := by ring
    rw [he] at hgap
    have htri := abs_add_le ((v : ℝ)-(Q:ℝ)*α) ((Q:ℝ)*α-(k : ℝ))
    rw [abs_sub_comm (v : ℝ) ((Q:ℝ)*α)] at htri
    linarith
  have he : α-(b : ℝ)/(Q : ℝ)-(t : ℝ) = (((Q:ℝ)*α)-(v : ℝ))/(Q : ℝ) := by
    dsimp [v]
    push_cast
    field_simp
    ring
  change _ ≤ |α-(b : ℝ)/(Q : ℝ)-(t : ℝ)|
  rw [he,abs_div,abs_of_pos hQ']
  calc
    _ = (1/2)/(Q:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hnear hQ'.le

end CubeFourierNearestHarmonic

end CubeFlatUnit54

/- local dependency: CubeFourierArcGeometry -/
section CubeFlatUnit55

/-! Arc representatives on an arbitrary real lift. -/
namespace CubeFourierArcGeometry

open CubeFourierLinear CubeFourierNearestHarmonic

theorem circleDist_eq_abs_of_half {x : ℝ} (hx : |x| ≤ 1/2) :
    circleDist x = |x| := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  by_cases h : x = 1/2
  · rw [h, circleDist]
    have r : round ((1:ℝ)/2) = 1 := by
      apply round_eq_iff.mpr
      constructor <;> norm_num
    rw [r]
    norm_num
  · have hh : round x = 0 := by
      apply round_eq_zero_iff.mpr
      exact ⟨hlo,lt_of_le_of_ne hhi h⟩
    simp [circleDist,hh]

theorem nearestIndex_eq_of_strict {Q : ℕ} (hQ : 0 < Q) {α : ℝ} {k : ℤ}
    (h : |α-(k : ℝ)/(Q : ℝ)| < 1/(2*(Q : ℝ))) :
    nearestIndex Q α = k := by
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hb : |(Q : ℝ)*α-(k : ℝ)| < 1/2 := by
    have he : (Q : ℝ)*α-(k : ℝ) = (Q : ℝ)*(α-(k : ℝ)/(Q : ℝ)) := by field_simp
    rw [he,abs_mul,abs_of_pos hQ']
    calc
      _ < (Q : ℝ)*(1/(2*(Q : ℝ))) := mul_lt_mul_of_pos_left h hQ'
      _ = _ := by field_simp
  obtain ⟨hl,hr⟩ := abs_lt.mp hb
  unfold nearestIndex
  apply round_eq_iff.mpr
  exact ⟨by linarith,by linarith⟩

theorem mesh_representative {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d) (hdiv : d ∣ Q)
    (b : ℤ) : ∃ k : ℤ, (b : ℝ)/(d : ℝ) = (k : ℝ)/(Q : ℝ) := by
  obtain ⟨c,hc⟩ := hdiv
  have hcpos : 0 < c := by
    by_contra! hz
    have : c=0 := by omega
    rw [this,mul_zero] at hc
    omega
  refine ⟨b*(c : ℤ),?_⟩
  subst Q
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hcpos.ne'
  push_cast
  field_simp [hd',hc']

theorem val_frequency_diff_integer (Q : ℕ) [NeZero Q] (k : ℤ) :
    ∃ t : ℤ, (k : ℝ)/(Q : ℝ) =
      (((k : ZMod Q).val : ℕ) : ℝ)/(Q : ℝ)+(t : ℝ) := by
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_iff Q k (k : ZMod Q)).mp rfl
  refine ⟨t,?_⟩
  have h' : (k : ℝ) = (((k : ZMod Q).val : ℕ) : ℝ)+(Q : ℝ)*(t : ℝ) := by exact_mod_cast ht
  rw [h']
  field_simp
  <;> ring

theorem fixed_mesh_exists (D : ℕ) : ∃ Q : ℕ, 0 < Q ∧ ∀ d : ℕ, 0 < d → d ≤ D → d ∣ Q := by
  refine ⟨D.factorial, Nat.factorial_pos _, ?_⟩
  exact fun _ h hD => Nat.dvd_factorial h hD

end CubeFourierArcGeometry

end CubeFlatUnit55

/- local dependency: CubeFourierCyclicPush -/
section CubeFlatUnit56

/-! Finitely supported kernels pushed to a cyclic group. All support
    and summation conventions are explicit. -/
namespace CubeFourierCyclicPush

open Finset CubeFourierFiniteTransfer CubeFourierModelKernel CubeFourierLinear
open scoped BigOperators

variable {L : ℕ} [NeZero L]

noncomputable def push {ι : Type*} (s : Finset ι) (p : ι → ZMod L) (w : ι → ℂ)
    (x : ZMod L) : ℂ := ∑ j ∈ s, if p j=x then w j else 0

theorem dft_push {ι : Type*} (s : Finset ι) (p : ι → ZMod L) (w : ι → ℂ)
    (k : ZMod L) :
    ZMod.dft (push s p w) k = ∑ j ∈ s, ZMod.stdAddChar (-(p j*k))* w j := by
  rw [ZMod.dft_apply]
  simp only [push,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem convolution_push_left {ι : Type*} (s : Finset ι) (p : ι → ZMod L)
    (w : ι → ℂ) (f : ZMod L → ℂ) (x : ZMod L) :
    CubeFourierFiniteTransfer.convolution L (push s p w) f x = ∑ j ∈ s, w j*f (x-p j) := by
  unfold CubeFourierFiniteTransfer.convolution CubeFourierCyclicPush.push
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem push_apply_single {ι : Type*} (s : Finset ι) (p : ι → ZMod L) (w : ι → ℂ)
    (i : ι) (hi : i ∈ s) (h : ∀ j ∈ s, p j=p i → j=i) :
    push s p w (p i) = w i := by
  classical
  unfold push
  rw [sum_eq_single i]
  · simp
  · intro j hj hji
    simp [show p j ≠ p i from fun hh => hji (h j hj hh)]
  · exact fun h' => (h' hi).elim

theorem push_one_normsq {ι : Type*} (s : Finset ι) (p : ι → ZMod L)
    (hp : Set.InjOn p (↑s : Set ι)) :
    (∑ x : ZMod L, ‖push s p (fun _ => 1) x‖^2) = s.card := by
  classical
  have hval (x : ZMod L) :
      push s p (fun _ => 1) x = if x ∈ s.image p then 1 else 0 := by
    by_cases hx : x ∈ s.image p
    · obtain ⟨i,hi,he⟩ := mem_image.mp hx
      rw [if_pos hx,←he]
      exact push_apply_single s p _ i hi (fun j hj heq => hp hj hi heq)
    · rw [if_neg hx]
      unfold push
      exact sum_eq_zero (fun j hj => if_neg (fun he => hx (mem_image.mpr ⟨j,hj,he⟩)))
  simp_rw [hval]
  have hex (x : ZMod L) : ‖ite (x ∈ s.image p) (1:ℂ) 0‖^2 =
      ite (x ∈ s.image p) (1:ℝ) 0 := by split <;> simp
  simp_rw [hex]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_one]
  exact_mod_cast card_image_of_injOn hp

theorem dft_push_int_lift {ι : Type*} (s : Finset ι) (p : ι → ℤ)
    (w : ι → ℂ) (k : ZMod L) :
    ZMod.dft (push s (fun j => (p j : ZMod L)) w) k =
      ∑ j ∈ s, w j * e ((-(k.val : ℝ)/(L : ℝ))*(p j : ℝ)) := by
  rw [dft_push]
  refine sum_congr rfl (fun j _ => ?_)
  have he : -((p j : ZMod L)*k) = ((-((p j)*(k.val : ℤ)) : ℤ) : ZMod L) := by
    simp [Int.cast_mul,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,stdChar_int_eq_e,mul_comm]
  congr 1
  push_cast
  ring

end CubeFourierCyclicPush

end CubeFlatUnit56

/- local dependency: CubeFourierNoWrap -/
section CubeFlatUnit57

/-! Exact no-wrap lemmas for a zero-padded cubic phase on ZMod (4*N+1). -/
namespace CubeFourierNoWrap

theorem intCast_eq_of_close {m : ℕ} {x y : ℤ}
    (hlo : -(m : ℤ) < y-x) (hhi : y-x < (m : ℤ))
    (he : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have hd : (m : ℤ) ∣ y-x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp he
  have hn : (y-x).natAbs < (m : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn)).symm

/-- Each residue has a signed representative in [-2N,2N]. -/
theorem centered_representative (N : ℕ) (u : ZMod (4*N+1)) :
    ∃ h : ℤ, -(2*(N : ℤ)) ≤ h ∧ h ≤ 2*(N : ℤ) ∧
      (h : ZMod (4*N+1)) = u := by
  have huv := ZMod.val_lt u
  by_cases hb : u.val ≤ 2*N
  · refine ⟨(u.val : ℤ), by omega, by omega, ?_⟩
    simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val u
  · refine ⟨(u.val : ℤ) - ((4*N+1 : ℕ) : ℤ), by omega, by omega, ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    exact ZMod.natCast_zmod_val u

/-- Every nonzero four-corner term lifts to a literal integer overlap. The
    hypotheses for a,b,c are the three additional cutoff conditions. -/
theorem four_corner_no_wrap (N : ℕ) (n h k a b c : ℤ)
    (hn₀ : 0 ≤ n) (hn₁ : n < N)
    (hh₀ : -(2*(N : ℤ)) ≤ h) (hh₁ : h ≤ 2*(N : ℤ))
    (hk₀ : -(2*(N : ℤ)) ≤ k) (hk₁ : k ≤ 2*(N : ℤ))
    (ha₀ : 0 ≤ a) (ha₁ : a < N) (hb₀ : 0 ≤ b) (hb₁ : b < N)
    (hc₀ : 0 ≤ c) (hc₁ : c < N)
    (ha : ((n+h : ℤ) : ZMod (4*N+1)) = (a : ZMod (4*N+1)))
    (hb : ((n+k : ℤ) : ZMod (4*N+1)) = (b : ZMod (4*N+1)))
    (hc : ((n+h+k : ℤ) : ZMod (4*N+1)) = (c : ZMod (4*N+1))) :
    n+h = a ∧ n+k = b ∧ n+h+k = c := by
  have A := intCast_eq_of_close (by omega) (by omega) ha
  have B := intCast_eq_of_close (by omega) (by omega) hb
  exact ⟨A, B, intCast_eq_of_close (by omega) (by omega) hc⟩

end CubeFourierNoWrap

end CubeFlatUnit57

/- local dependency: CubeFourierPhaseLipschitz -/
section CubeFlatUnit58

/-! Quantitative variation for the low-denominator major-arc profile. -/
namespace CubeFourierPhaseLipschitz

open CubeFourierLinear

theorem phase_diff_le (x y : ℝ) : ‖e x-e y‖ ≤ 2*Real.pi*|x-y| := by
  have he : e x-e y = e y*(e (x-y)-1) := by
    rw [mul_sub, ← e_add, mul_one, show y+(x-y)=x by ring]
  rw [he, norm_mul, norm_e, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  unfold e
  refine h.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi)]

theorem cube_difference_le {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2) (hy₀ : 0 ≤ y) (hy₂ : y ≤ 2) :
    |x^3-y^3| ≤ 12*|x-y| := by
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x^2+x*y+y^2), mul_comm 12]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hx := pow_le_pow_left₀ hx₀ hx₂ 2
  have hy := pow_le_pow_left₀ hy₀ hy₂ 2
  have hxy := mul_le_mul hx₂ hy₂ hy₀ (by norm_num : (0:ℝ) ≤ 2)
  linarith

theorem scaled_cube_phase_diff_le (β : ℝ) {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2) (hy₀ : 0 ≤ y) (hy₂ : y ≤ 2) :
    ‖e (β*x^3)-e (β*y^3)‖ ≤ 24*Real.pi*|β| *|x-y| := by
  calc
    _ ≤ 2*Real.pi*|β*x^3-β*y^3| := phase_diff_le _ _
    _ = (2*Real.pi*|β|)*|x^3-y^3| := by rw [← mul_sub, abs_mul]; ring
    _ ≤ (2*Real.pi*|β|)*(12*|x-y|) :=
      mul_le_mul_of_nonneg_left (cube_difference_le hx₀ hx₂ hy₀ hy₂)
        (by positivity)
    _ = _ := by ring

end CubeFourierPhaseLipschitz

end CubeFlatUnit58

/- local dependency: CubeFourierRiemannCell -/
section CubeFlatUnit59

/-! One-cell Riemann sum error for the rescaled cubic profile. This
    isolates the only integral estimate in the low-denominator argument. -/
namespace CubeFourierRiemannCell

open CubeFourierLinear CubeFourierPhaseLipschitz MeasureTheory
open scoped Interval

theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

theorem interval_error_of_uniform_difference (f : ℝ → ℂ)
    (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (E : ℝ)
    (hE : ∀ x ∈ Set.Icc a b, ‖f x-f a‖ ≤ E) :
    ‖(∫ x in a..b, f x) - (b-a) • f a‖ ≤ (b-a)*E := by
  have hfI : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hcI : IntervalIntegrable (fun _ : ℝ => f a) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hfI hcI]
  calc
    _ ≤ ∫ x in a..b, ‖f x-f a‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ : ℝ in a..b, E := by
      refine intervalIntegral.integral_mono_on hab ?_ ?_ hE
      · exact (hf.sub continuous_const).norm.intervalIntegrable a b
      · exact continuous_const.intervalIntegrable a b
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem cubic_profile_cell_error (β : ℝ) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    ‖(∫ x in a..b, e (β*x^3)) - (b-a) • e (β*a^3)‖ ≤
      24*Real.pi*|β| *(b-a)^2 := by
  have hf : Continuous (fun x : ℝ => e (β*x^3)) :=
    continuous_e.comp (continuous_const.mul (continuous_id.pow 3))
  calc
    _ ≤ (b-a)*(24*Real.pi*|β| *(b-a)) := by
      apply interval_error_of_uniform_difference _ hf hab
      intro x hx
      have h₀ : 0 ≤ x := by linarith [hx.1]
      have h₂ : x ≤ 2 := hx.2.trans hb
      have ha₀ : 0 ≤ a := by linarith
      have ha₂ : a ≤ 2 := hab.trans hb
      have hh := scaled_cube_phase_diff_le β h₀ h₂ ha₀ ha₂
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
    _ = _ := by ring

end CubeFourierRiemannCell

end CubeFlatUnit59

/- local dependency: CubeFourierRiemannGrid -/
section CubeFlatUnit60

/-! Uniform grid Riemann error and terminal-cell truncation for the
    rescaled cubic profile. -/
namespace CubeFourierRiemannGrid

open Finset CubeFourierLinear CubeFourierPhaseLipschitz CubeFourierRiemannCell MeasureTheory
open scoped BigOperators Interval

noncomputable def profile (β : ℝ) : ℂ := ∫ t in (1:ℝ)..2, e (β*t^3)

theorem cubic_anchor_grid_error (β d : ℝ) (hd : 0 ≤ d) (L : ℕ)
    (hlen : (L : ℝ)*d ≤ 1) :
    ‖(∫ t in (1:ℝ)..(1+(L : ℝ)*d), e (β*t^3)) -
      d • (∑ j ∈ range L, e (β*(1+(j : ℝ)*d)^3))‖ ≤
    (L : ℝ)*(24*Real.pi*|β| *d^2) := by
  let A (j : ℕ) : ℝ := 1+(j : ℝ)*d
  let f (t : ℝ) : ℂ := e (β*t^3)
  have hf : Continuous f := continuous_e.comp (continuous_const.mul (continuous_id.pow 3))
  have hA₀ : A 0 = 1 := by simp [A]
  have hstep (j : ℕ) : A (j+1)-A j = d := by simp only [A, Nat.cast_add, Nat.cast_one]; ring
  have hsum : (∑ j ∈ range L, ∫ t in A j..A (j+1), f t) = ∫ t in (1:ℝ)..A L, f t := by
    rw [← hA₀]
    exact intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.intervalIntegrable _ _)
  change ‖(∫ t in (1:ℝ)..A L, f t) - d • (∑ j ∈ range L, f (A j))‖ ≤
    (L : ℝ)*(24*Real.pi*|β| *d^2)
  rw [← hsum, smul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range L, 24*Real.pi*|β| *d^2 := by
      apply sum_le_sum
      intro j hj
      have hj' : (((j+1 : ℕ) : ℝ)) ≤ L := by exact_mod_cast (mem_range.mp hj)
      have ha : 1 ≤ A j := by
        have hn : (0:ℝ) ≤ (j:ℝ)*d := by positivity
        dsimp [A]
        linarith
      have hab : A j ≤ A (j+1) := by linarith [hstep j]
      have hb : A (j+1) ≤ 2 := by
        have h := mul_le_mul_of_nonneg_right hj' hd
        dsimp [A]
        linarith
      have hcell := cubic_profile_cell_error β ha hab hb
      change ‖(∫ t in A j..A (j+1), f t) - (A (j+1)-A j) • f (A j)‖ ≤ _ at hcell
      rwa [hstep j] at hcell
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem cubic_anchor_truncation_error (β d : ℝ) (hd : 0 ≤ d) (L : ℕ)
    (hlen : (L : ℝ)*d ≤ 1) :
    ‖profile β - d • (∑ j ∈ range L, e (β*(1+(j : ℝ)*d)^3))‖ ≤
      (L : ℝ)*(24*Real.pi*|β| *d^2) + (1-(L : ℝ)*d) := by
  let a : ℝ := 1+(L : ℝ)*d
  let f (t : ℝ) : ℂ := e (β*t^3)
  have hf : Continuous f := continuous_e.comp (continuous_const.mul (continuous_id.pow 3))
  have hsplit :
      (∫ t in (1:ℝ)..a, f t) + ∫ t in a..2, f t = profile β :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  have ha₂ : a ≤ 2 := by dsimp [a]; linarith
  have htail : ‖∫ t in a..2, f t‖ ≤ 1-(L : ℝ)*d := by
    calc
      _ ≤ ∫ t in a..2, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm ha₂
      _ = _ := by
        simp only [f,norm_e,intervalIntegral.integral_const,smul_eq_mul,mul_one,a]
        ring
  rw [← hsplit]
  rw [add_comm (∫ t in (1:ℝ)..a, f t), add_sub_assoc]
  have hgrid := cubic_anchor_grid_error β d hd L hlen
  exact (norm_add_le _ _).trans ((add_le_add htail hgrid).trans_eq (add_comm _ _))

end CubeFourierRiemannGrid

end CubeFlatUnit60

/- local dependency: CubeFourierProfileDensity -/
section CubeFlatUnit61

/-! The positive bounded-variation image-density of the uniform cube
    root profile, and its exact Riemann--Lebesgue decay. -/
namespace CubeFourierProfileDensity

open CubeFourierLinear CubeFourierRiemannCell CubeFourierRiemannGrid
  MeasureTheory Filter Topology
open scoped Interval FourierTransform

noncomputable def density (x : ℝ) : ℝ :=
  1/(3*(max 1 x)^((2:ℝ)/3))

theorem density_pos (x : ℝ) : 0 < density x := by
  unfold density
  have h : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos h _))

theorem continuous_density : Continuous density := by
  have hp : Continuous (fun x : ℝ => (max 1 x)^((2:ℝ)/3)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).comp
      (continuous_const.max continuous_id)
  change Continuous ((fun _ : ℝ => (1 : ℝ)) / ((fun _ : ℝ => (3 : ℝ)) * fun x => (max 1 x)^((2:ℝ)/3)))
  exact continuous_const.div (continuous_const.mul hp)
    (fun x => ne_of_gt (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)) _)))

theorem density_antitone : Antitone density := by
  intro x y hxy
  unfold density
  have h₀ : 0 ≤ max 1 x := le_trans zero_le_one (le_max_left _ _)
  have h₁ : max 1 x ≤ max 1 y := max_le_max le_rfl hxy
  exact one_div_le_one_div_of_le
    (by have := density_pos x; exact (one_div_pos.mp this))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ h₁ (by norm_num)) (by norm_num))

theorem cubic_density_cancel {x : ℝ} (hx : 1 ≤ x) :
    (3*x^2)*density (x^3) = 1 := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hc : 1 ≤ x^3 := one_le_pow₀ hx
  have hp : (x^3)^((2:ℝ)/3) = x^2 := by
    rw [← Real.rpow_natCast_mul hx₀.le 3]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_ofNat x 2
  rw [density,max_eq_right hc,hp]
  field_simp

theorem density_lower {x : ℝ} (hx : x ≤ 8) : (1:ℝ)/12 ≤ density x := by
  have h := cubic_density_cancel (x := 2) (by norm_num)
  norm_num at h
  linarith [density_antitone hx]

theorem profile_eq_density_integral (β : ℝ) :
    profile β = ∫ v in (1:ℝ)..8, density v • e (β*v) := by
  let G (v : ℝ) : ℂ := density v • e (β*v)
  have hG : Continuous G := continuous_density.smul (continuous_e.comp (continuous_const.mul continuous_id))
  have hder : ∀ u ∈ Set.uIcc (1:ℝ) 2, HasDerivAt (fun x : ℝ => x^3) (3*u^2) u := by
    intro u hu
    change HasDerivAt ((id : ℝ → ℝ)^3) (3*u^2) u
    simpa using (hasDerivAt_id u).pow 3
  have hdcont : ContinuousOn (fun u : ℝ => 3*u^2) (Set.uIcc (1:ℝ) 2) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn
  have hChange := intervalIntegral.integral_deriv_smul_comp hder hdcont hG
  change (∫ u in (1:ℝ)..2, (3*u^2) • G (u^3)) =
    ∫ v in (1:ℝ)^3..(2:ℝ)^3, G v at hChange
  norm_num only [one_pow,show (2:ℝ)^3=8 by norm_num] at hChange
  unfold profile
  rw [← hChange]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu₀ : 1 ≤ u := by
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
    exact hu.1
  change e (β*u^3) = (3*u^2) • (density (u^3) • e (β*u^3))
  rw [smul_smul,cubic_density_cancel hu₀,one_smul]

noncomputable def complexDensity (x : ℝ) : ℂ :=
  (Set.Ioc (1:ℝ) 8).indicator (fun y => (density y : ℂ)) x

theorem profile_as_fourier (β : ℝ) :
    profile β = ∫ v : ℝ, 𝐞 (-(v * (-β))) • complexDensity v := by
  rw [profile_eq_density_integral,intervalIntegral.integral_of_le (by norm_num),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases h : v ∈ Set.Ioc (1:ℝ) 8
  · simp only [Set.indicator_of_mem h,complexDensity,Circle.smul_def,Real.fourierChar_apply]
    have harg : -(v * (-β)) = β*v := by ring
    rw [harg]
    simp [e,Algebra.smul_def,mul_comm]
  · simp [complexDensity,Set.indicator_of_notMem h]

theorem profile_tendsto_cocompact_zero : Tendsto profile (cocompact ℝ) (𝓝 0) := by
  have hneg := (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact complexDensity).comp hneg
  convert h using 1
  funext β
  exact profile_as_fourier β

end CubeFourierProfileDensity

end CubeFlatUnit61

/- local dependency: CubeFourierWeightedGeometric -/
section CubeFlatUnit62

/-! Abel summation and the off-arc estimate for monotone profile weights.
    No Riemann integrals appear in this module. -/
namespace CubeFourierWeightedGeometric

open Finset CubeFourierLinear
open scoped BigOperators

theorem finite_abel (a : ℕ → ℝ) (g : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, (a j : ℂ)*g j) =
    (∑ k ∈ range n, ((a k-a (k+1) : ℝ) : ℂ)*(∑ j ∈ range (k+1),g j)) +
      (a n : ℂ)*(∑ j ∈ range n,g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Nat.succ_eq_add_one, Complex.ofReal_sub]
    rw [sum_range_succ g n]
    ring

lemma telescope (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (a k-a (k+1))) = a 0-a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    ring

theorem monotone_weighted_phase_mul_dist (a : ℕ → ℝ) (α β : ℝ) (n : ℕ)
    (hn : ∀ j, 0 ≤ a j) (ha : Antitone a) :
    ‖∑ j ∈ range n,(a j : ℂ)*e (β+(j : ℝ)*α)‖ * circleDist α ≤ a 0 / 2 := by
  let g (j : ℕ) := e (β+(j : ℝ)*α)
  let P (k : ℕ) := ∑ j ∈ range k,g j
  let w (k : ℕ) := a k-a (k+1)
  let d := circleDist α
  have hd : 0 ≤ d := abs_nonneg _
  have hw (k : ℕ) : 0 ≤ w k := sub_nonneg.mpr (ha (Nat.le_succ k))
  have hP (k : ℕ) : ‖P k‖*d ≤ 1/2 := affine_phase_mul_dist_le_half α β k
  have hw_norm (k : ℕ) : ‖(w k : ℂ)*P (k+1)‖*d ≤ w k*(1/2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw k),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP (k+1)) (hw k)
  have h_last : ‖(a n : ℂ)*P n‖*d ≤ a n*(1/2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP n) (hn n)
  change ‖∑ j ∈ range n,(a j : ℂ)*g j‖*d ≤ a 0 / 2
  rw [finite_abel]
  change ‖(∑ k ∈ range n,(w k : ℂ)*P (k+1))+(a n : ℂ)*P n‖*d ≤ _
  calc
    _ ≤ (‖∑ k ∈ range n,(w k : ℂ)*P (k+1)‖+‖(a n : ℂ)*P n‖)*d :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) hd
    _ ≤ (∑ k ∈ range n, ‖(w k : ℂ)*P (k+1)‖*d)+a n*(1/2) := by
      rw [add_mul]
      apply add_le_add _ h_last
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) hd
    _ ≤ (∑ k ∈ range n, w k*(1/2))+a n*(1/2) :=
      add_le_add (sum_le_sum (fun k _ => hw_norm k)) le_rfl
    _ = _ := by
      rw [← sum_mul]
      change (∑ k ∈ range n, (a k-a (k+1)))*(1/2)+a n*(1/2)=a 0/2
      rw [telescope]
      ring

end CubeFourierWeightedGeometric

end CubeFlatUnit62

/- local dependency: CubeFourierModelProfile -/
section CubeFlatUnit63

/-! Discrete cube-image profile: near-frequency uniform Riemann
    convergence and an off-frequency Dirichlet bound. -/
namespace CubeFourierModelProfile

open Finset CubeFourierLinear CubeFourierRiemannCell CubeFourierRiemannGrid
  CubeFourierProfileDensity CubeFourierWeightedGeometric MeasureTheory
open scoped BigOperators Interval

noncomputable def samplePoint (M j : ℕ) : ℝ := 1+(j : ℝ)/(M : ℝ)

noncomputable def sampledProfile (M : ℕ) (θ : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j ∈ range (7*M),
      (density (samplePoint M j) : ℂ)*e (θ*((M+j : ℕ) : ℝ))

theorem sampledProfile_weighted_off_arc (M : ℕ) (hM : 0 < M) (θ : ℝ) :
    ‖sampledProfile M θ‖*circleDist θ ≤ 1/(6*(M : ℝ)) := by
  let a (j : ℕ) := density (samplePoint M j)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have ha₀ (j : ℕ) : 0 ≤ a j := (density_pos _).le
  have ha : Antitone a := by
    intro r s hrs
    apply density_antitone
    dsimp [samplePoint]
    exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast hrs) hMp.le) _
  have hb := monotone_weighted_phase_mul_dist a θ (θ*(M : ℝ)) (7*M) ha₀ ha
  have hr (j : ℕ) : θ*((M+j : ℕ) : ℝ) = θ*(M : ℝ)+(j : ℝ)*θ := by
    push_cast
    ring
  unfold sampledProfile
  simp_rw [hr]
  rw [norm_mul,norm_inv,Complex.norm_natCast,mul_assoc]
  change (M : ℝ)⁻¹ * (‖∑ j ∈ range (7*M), (a j : ℂ)*e (θ*(M : ℝ)+(j : ℝ)*θ)‖*
    circleDist θ) ≤ _
  have ha1 : a 0 = 1/3 := by norm_num [a,samplePoint,density]
  calc
    _ ≤ (M : ℝ)⁻¹*(a 0/2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [ha1]; ring

theorem sampledProfile_uniform_rescaled (B ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ b : ℝ, |b| ≤ B →
      ‖sampledProfile M (b/(M : ℝ))-profile b‖ < ε := by
  let F (p : ℝ×ℝ) : ℂ := density p.2 • e (p.1*p.2)
  let K : Set (ℝ×ℝ) := (Set.Icc (-B) B).prod (Set.Icc 1 8)
  have hF : Continuous F :=
    (continuous_density.comp continuous_snd).smul
      (continuous_e.comp (continuous_fst.mul continuous_snd))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU := hK.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hδt⟩ := (Metric.uniformContinuousOn_iff.mp hU) (ε/8) (by positivity)
  obtain ⟨M₀,hM₀⟩ := exists_nat_gt (max 1 (1/δ))
  have hM₀r : (1:ℝ) < M₀ := (le_max_left _ _).trans_lt hM₀
  have hM₀n : 1 ≤ M₀ := by exact_mod_cast hM₀r.le
  refine ⟨M₀,hM₀n,?_⟩
  intro M hM b hb
  let A (j : ℕ) := samplePoint M j
  let d : ℝ := 1/(M : ℝ)
  let f (x : ℝ) : ℂ := F (b,x)
  have hMpos : (0:ℝ)<M := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hM₀n.trans hM)
  have hMlarge : 1/δ < (M : ℝ) :=
    ((le_max_right _ _).trans_lt hM₀).trans_le (by exact_mod_cast hM)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdlt : d < δ := by
    dsimp [d]
    apply (div_lt_iff₀ hMpos).mpr
    have hh := (div_lt_iff₀ hδ).mp hMlarge
    nlinarith
  have hf : Continuous f := hF.comp (continuous_const.prodMk continuous_id)
  have hA0 : A 0 = 1 := by simp [A,samplePoint]
  have hAend : A (7*M) = 8 := by
    dsimp [A,samplePoint]
    push_cast
    field_simp
    <;> ring
  have hspacing (j : ℕ) : A (j+1)-A j=d := by
    dsimp [A,samplePoint,d]
    push_cast
    ring
  have hAs (j : ℕ) (hj : j ≤ 7*M) : 1 ≤ A j ∧ A j ≤ 8 := by
    dsimp [A,samplePoint]
    have hn : 0 ≤ (j:ℝ)/(M:ℝ) := by positivity
    have hu : (j:ℝ)/(M:ℝ) ≤ 7 := by
      apply (div_le_iff₀ hMpos).mpr
      exact_mod_cast hj
    exact ⟨by linarith, by linarith⟩
  have hsum : (∑ j ∈ range (7*M), ∫ x in A j..A (j+1), f x) =
      ∫ x in (1:ℝ)..8, f x := by
    rw [← hA0, ← hAend]
    exact intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.intervalIntegrable _ _)
  have hprof : profile b = ∫ x in (1:ℝ)..8,f x := profile_eq_density_integral b
  have hmodel : sampledProfile M (b/(M:ℝ)) = d • (∑ j ∈ range (7*M), f (A j)) := by
    unfold sampledProfile
    rw [Algebra.smul_def]
    have hs : (M : ℂ)⁻¹ = algebraMap ℝ ℂ d := by simp [d, one_div]
    rw [← hs]
    congr 1
    refine sum_congr rfl (fun j hj => ?_)
    change _ = density (A j) • e (b*A j)
    rw [Algebra.smul_def]
    congr 1
    congr 1
    dsimp [A,samplePoint]
    push_cast
    field_simp
    <;> ring
  have hdist : ‖(∫ x in (1:ℝ)..8,f x) - d • ∑ j ∈ range (7*M),f (A j)‖ ≤
      (7*(M : ℝ))*(d*(ε/8)) := by
    rw [← hsum,smul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range (7*M), d*(ε/8) := by
        refine sum_le_sum (fun j hj => ?_)
        have hj' := mem_range.mp hj
        have ha := hAs j hj'.le
        have hc := hAs (j+1) (by omega)
        have hab : A j ≤ A (j+1) := by linarith [hspacing j]
        have hcell := interval_error_of_uniform_difference f hf hab (ε/8) (by
          intro x hx
          have hb' := abs_le.mp hb
          have hAx : (b,A j) ∈ K := ⟨hb',ha⟩
          have hXx : (b,x) ∈ K := ⟨hb',⟨ha.1.trans hx.1,hx.2.trans hc.2⟩⟩
          have hxsub : 0 ≤ x-A j := sub_nonneg.mpr hx.1
          have hh : dist (b,x) (b,A j) < δ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg hxsub, max_eq_right hxsub]
            have hdiff := hspacing j
            linarith [hx.2]
          simpa only [f, dist_eq_norm] using (hδt _ hXx _ hAx hh).le)
        rwa [hspacing j] at hcell
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [hmodel,hprof,← norm_neg,neg_sub]
  exact hdist.trans_lt (by dsimp [d]; field_simp; linarith)

end CubeFourierModelProfile

end CubeFlatUnit63

/- local dependency: CubeFourierMajorBlock -/
section CubeFlatUnit64

/-! Exact periodicity of cubic rational phases and one full major-arc
    block estimate after rescaling to [1,2]. -/
namespace CubeFourierMajorBlock

open Finset CubeFourierLinear CubeFourierPhaseLipschitz
open scoped BigOperators

theorem rational_cubic_periodic (a : ℤ) (q : ℕ) (hq : 0 < q) :
    Function.Periodic (fun t : ℕ => e (((a : ℝ)/(q : ℝ))*(t : ℝ)^3)) q := by
  intro t
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  let u : ℤ := a*(3*(t : ℤ)^2+3*(q : ℤ)*(t : ℤ)+(q : ℤ)^2)
  have h : ((a : ℝ)/(q : ℝ))*((t+q : ℕ) : ℝ)^3 =
      ((a : ℝ)/(q : ℝ))*(t : ℝ)^3+(u : ℝ) := by
    dsimp [u]
    push_cast
    field_simp [ne_of_gt hqp]
    <;> ring
  change e (((a : ℝ)/(q : ℝ))*((t+q : ℕ) : ℝ)^3) = _
  rw [h,e_add,e_int_cast,mul_one]

theorem finite_period_block_rotate (f : ℕ → ℂ) (q : ℕ)
    (hf : Function.Periodic f q) (L : ℕ) :
    (∑ j ∈ range q, f (L+j)) = ∑ j ∈ range q, f j := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep : (∑ j ∈ range q, f (L+1+j))+f L =
        (∑ j ∈ range q, f (L+j))+f L := by
      calc
        _ = ∑ j ∈ range (q+1), f (L+j) := by
          rw [sum_range_succ']
          simp only [Nat.add_zero, Nat.succ_eq_add_one]
          congr 1
          exact sum_congr rfl (fun j _ => congrArg f (by omega))
        _ = _ := by rw [sum_range_succ, hf L]
    exact (add_right_cancel hstep).trans ih

theorem rational_block_profile_error (a : ℤ) (N q L : ℕ) (hN : 0 < N) (hq : 0 < q)
    (hL₀ : N ≤ L) (hL₁ : L+q ≤ 2*N) (b : ℝ) :
    ‖(∑ j ∈ range q,
        e (((a : ℝ)/(q : ℝ))*((L+j : ℕ) : ℝ)^3) *
        e (b*(((L+j : ℕ) : ℝ)/(N : ℝ))^3)) -
      e (b*((L : ℝ)/(N : ℝ))^3) * ∑ j ∈ range q,
        e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)‖ ≤
    (q : ℝ)*(24*Real.pi*|b| *((q : ℝ)/(N : ℝ))) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let F (j : ℕ) := e (((a : ℝ)/(q : ℝ))*((L+j : ℕ) : ℝ)^3)
  let P (j : ℕ) := e (b*(((L+j : ℕ) : ℝ)/(N : ℝ))^3)
  have hrot : (∑ j ∈ range q, F j) =
      ∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3) :=
    finite_period_block_rotate _ q (rational_cubic_periodic a q hq) L
  change ‖(∑ j ∈ range q, F j * P j) -
      P 0 * ∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)‖ ≤ _
  rw [← hrot, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range q, 24*Real.pi*|b| *((q : ℝ)/(N : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hLn : L+j ≤ 2*N := by omega
      have hL : L ≤ 2*N := by omega
      have hLr : (L : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hL
      have hLnr : ((L+j : ℕ) : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hLn
      have hLratio : (L : ℝ)/(N : ℝ) ≤ 2 := (div_le_iff₀ hNp).mpr hLr
      have hLnratio : ((L+j : ℕ) : ℝ)/(N : ℝ) ≤ 2 := (div_le_iff₀ hNp).mpr hLnr
      have hunit : ‖F j‖=1 := norm_e _
      rw [mul_comm (P 0), ← mul_sub, norm_mul, hunit, one_mul]
      have hdiff : |((L+j : ℕ) : ℝ)/(N : ℝ) -(L : ℝ)/(N : ℝ)| ≤ (q : ℝ)/(N : ℝ) := by
        rw [show ((L+j : ℕ) : ℝ)/(N : ℝ) -(L : ℝ)/(N : ℝ) = (j : ℝ)/(N : ℝ) by
          push_cast
          ring, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hj'.le) hNp.le
      refine (scaled_cube_phase_diff_le b (by positivity) hLnratio (by positivity) hLratio).trans ?_
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end CubeFourierMajorBlock

end CubeFlatUnit64

/- local dependency: CubeFourierBlockAccumulation -/
section CubeFlatUnit65

/-! Generic finite block partition and accumulation of error. -/
namespace CubeFourierBlockAccumulation

open Finset
open scoped BigOperators

theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M q : ℕ) :
    (∑ j ∈ range (M*q), f j) =
      ∑ k ∈ range M, ∑ j ∈ range q, f (k*q+j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem accumulation (f g : ℕ → ℂ) (M q : ℕ) (E : ℝ)
    (h : ∀ k < M, ‖(∑ j ∈ range q, f (k*q+j)) - g k‖ ≤ E) :
    ‖(∑ j ∈ range (M*q), f j) - ∑ k ∈ range M, g k‖ ≤ (M : ℝ)*E := by
  rw [sum_range_blocks, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range M, ‖(∑ j ∈ range q, f (k*q+j))-g k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range M, E := sum_le_sum (fun k hk => h k (mem_range.mp hk))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem prefix_truncation_norm_le (f : ℕ → ℂ) (K N : ℕ) (hKN : K ≤ N)
    (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖(∑ j ∈ range N, f j)-(∑ j ∈ range K, f j)‖ ≤ (N-K : ℕ) := by
  rw [← sum_range_add_sum_Ico f hKN, add_sub_cancel_left]
  calc
    _ ≤ ∑ j ∈ Ico K N, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Ico K N, (1 : ℝ) := sum_le_sum (fun j _ => hf j)
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

end CubeFourierBlockAccumulation

end CubeFlatUnit65

/- local dependency: CubeFourierGridArc -/
section CubeFlatUnit66

/-! Geometric core of the shifted-grid count: an arbitrary translated grid
    has at most W+1 residues with lifts in a circular arc of length W/q. -/
namespace CubeFourierGridArc

open Finset

theorem card_le_of_integer_lifts (q : ℕ) (S : Finset (ZMod q)) (x : ℝ) (W : ℕ)
    (h : ∀ a ∈ S, ∃ m : ℤ, x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x+(W : ℝ) ∧
      (m : ZMod q) = a) :
    S.card ≤ W+1 := by
  let I : Finset ℤ := Icc ⌈x⌉ (⌈x⌉+(W : ℤ))
  have hs : S ⊆ I.image ((↑) : ℤ → ZMod q) := by
    intro a ha
    obtain ⟨m,hm₀,hm₁,hm₂⟩ := h a ha
    refine mem_image.mpr ⟨m, mem_Icc.mpr ⟨Int.ceil_le.mpr hm₀, ?_⟩,hm₂⟩
    have hupper : (m : ℝ) ≤ ((⌈x⌉+(W : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil x]
    exact_mod_cast hupper
  calc
    S.card ≤ (I.image ((↑) : ℤ → ZMod q)).card := card_le_card hs
    _ ≤ I.card := card_image_le
    _ = W+1 := by simp [I, Int.card_Icc] <;> omega

theorem card_le_of_translated_grid_arc (q : ℕ) (hq : 0 < q)
    (S : Finset (ZMod q)) (x θ : ℝ) (W : ℕ)
    (h : ∀ a ∈ S, ∃ r z : ℤ, (r : ZMod q) = a ∧
      x ≤ θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ∧
      θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ≤ x+(W : ℝ)/(q : ℝ)) :
    S.card ≤ W+1 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply card_le_of_integer_lifts q S ((x-θ)*(q : ℝ)) W
  intro a ha
  obtain ⟨r,z,hr,hh₀,hh₁⟩ := h a ha
  let m := r-(q : ℤ)*z
  have hm : (m : ℝ) = ((r : ℝ)/(q : ℝ)-(z : ℝ))*(q : ℝ) := by
    dsimp [m]
    push_cast
    field_simp [ne_of_gt hq']
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [hm]
    exact mul_le_mul_of_nonneg_right (by linarith) hq'.le
  · rw [hm]
    calc
      _ ≤ ((x-θ)+(W : ℝ)/(q : ℝ))*(q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hq'.le
      _ = _ := by field_simp [ne_of_gt hq']
  · dsimp [m]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, hr]

end CubeFourierGridArc

end CubeFlatUnit66

/- local dependency: CubeFourierGridShell -/
section CubeFlatUnit67

/-! An arbitrary common translation and perturbations of size 1/q
    preserve the uniform eight-point circle-distance shell bound. -/
namespace CubeFourierGridShell

open Finset CubeFourierGridArc CubeFourierLinear

theorem card_perturbed_grid_shell_le_eight (q : ℕ) (hq : 0 < q)
    (S : Finset (ZMod q)) (θ : ℝ) (k : ℕ)
    (hs : ∀ a ∈ S, ∃ r : ℤ, ∃ y : ℝ, (r : ZMod q) = a ∧
      |y-(θ+(r : ℝ)/(q : ℝ))| ≤ 1/(q : ℝ) ∧
      (k : ℝ)/(q : ℝ) ≤ circleDist y ∧
      circleDist y < ((k : ℝ)+1)/(q : ℝ)) :
    S.card ≤ 8 := by
  classical
  let xP : ℝ := (k : ℝ)/(q : ℝ)-1/(q : ℝ)
  let xM : ℝ := -((k : ℝ)/(q : ℝ))-2/(q : ℝ)
  let P : ZMod q → Prop := fun a => ∃ r z : ℤ, (r : ZMod q) = a ∧
    xP ≤ θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ∧
    θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ≤ xP+3/(q : ℝ)
  let M : ZMod q → Prop := fun a => ∃ r z : ℤ, (r : ZMod q) = a ∧
    xM ≤ θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ∧
    θ+(r : ℝ)/(q : ℝ)-(z : ℝ) ≤ xM+3/(q : ℝ)
  have hP : (S.filter P).card ≤ 4 :=
    card_le_of_translated_grid_arc q hq _ xP θ 3 (fun _ ha => (mem_filter.mp ha).2)
  have hM : (S.filter M).card ≤ 4 :=
    card_le_of_translated_grid_arc q hq _ xM θ 3 (fun _ ha => (mem_filter.mp ha).2)
  have htwo : (2 : ℝ)/(q : ℝ) = 2*(1/(q : ℝ)) := by ring
  have hthree : (3 : ℝ)/(q : ℝ) = 3*(1/(q : ℝ)) := by ring
  have hk : ((k : ℝ)+1)/(q : ℝ) = (k : ℝ)/(q : ℝ)+1/(q : ℝ) := by ring
  have hcover : S ⊆ S.filter P ∪ S.filter M := by
    intro a ha
    obtain ⟨r,y,hr,he,hlo,hhi⟩ := hs a ha
    rw [hk] at hhi
    have ⟨he₀,he₁⟩ := abs_le.mp he
    unfold circleDist at hlo hhi
    by_cases hy : 0 ≤ y-(round y : ℝ)
    · rw [abs_of_nonneg hy] at hlo hhi
      apply mem_union_left
      refine mem_filter.mpr ⟨ha,r,round y,hr,?_,?_⟩
      · dsimp [xP]
        linarith
      · dsimp [xP]
        rw [hthree]
        linarith
    · rw [abs_of_neg (lt_of_not_ge hy)] at hlo hhi
      apply mem_union_right
      refine mem_filter.mpr ⟨ha,r,round y,hr,?_,?_⟩
      · dsimp [xM]
        rw [htwo]
        linarith
      · dsimp [xM]
        rw [htwo,hthree]
        linarith
  exact (card_le_card hcover).trans (card_union_le _ _ |>.trans (by omega))

end CubeFourierGridShell

end CubeFlatUnit67

/- local dependency: CubeFourierGridWeight -/
section CubeFlatUnit68

/-! Weighted reciprocal-distance estimate on a single perturbed translated
    grid. This is independent of any Dirichlet approximant construction. -/
namespace CubeFourierGridWeight

open Finset CubeFourierLinear CubeFourierGridShell
open scoped BigOperators

noncomputable def reciprocalWeight (N : ℕ) (x : ℝ) : ℝ :=
  if 0 < circleDist x then min (N : ℝ) (1/(2*circleDist x)) else N

lemma reciprocalWeight_le_length (N : ℕ) (x : ℝ) :
    reciprocalWeight N x ≤ N := by
  unfold reciprocalWeight
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma shell_lower_upper (q : ℕ) (hq : 0 < q) (y : ℝ) :
    let k := ⌊(q : ℝ)*circleDist y⌋₊
    (k : ℝ)/(q : ℝ) ≤ circleDist y ∧ circleDist y < ((k : ℝ)+1)/(q : ℝ) := by
  intro k
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 ≤ circleDist y := abs_nonneg _
  exact ⟨(div_le_iff₀ hr).mpr (by
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hr.le hd)), (lt_div_iff₀ hr).mpr (by
    rw [mul_comm]
    exact Nat.lt_floor_add_one _)⟩

lemma reciprocalWeight_le_at_nonzero_shell (N q k : ℕ) (hq : 0 < q) (hk : 0 < k)
    (x : ℝ) (h : (k : ℝ)/(q : ℝ) ≤ circleDist x) :
    reciprocalWeight N x ≤ (q : ℝ)/(2*(k : ℝ)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ)/(q : ℝ) := div_pos hk' hq'
  rw [reciprocalWeight, if_pos (hp.trans_le h)]
  calc
    _ ≤ 1/(2*circleDist x) := min_le_right _ _
    _ ≤ 1/(2*((k : ℝ)/(q : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = _ := by field_simp [ne_of_gt hk',ne_of_gt hq']

theorem sum_reciprocalWeight_le_block (q : ℕ) (hq : 0 < q) (N : ℕ)
    (S : Finset (ZMod q)) (θ : ℝ) (sample : ZMod q → ℝ)
    (happrox : ∀ a ∈ S, ∃ r : ℤ, (r : ZMod q) = a ∧
      |sample a-(θ+(r : ℝ)/(q : ℝ))| ≤ 1/(q : ℝ)) :
    (∑ a ∈ S, reciprocalWeight N (sample a)) ≤
      8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ) := by
  let g (a : ZMod q) : ℕ := ⌊(q : ℝ)*circleDist (sample a)⌋₊
  let w (k : ℕ) : ℝ := if k=0 then (N : ℝ) else (q : ℝ)/(2*(k : ℝ))
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hmaps : (↑S : Set (ZMod q)).MapsTo g (range (q+1)) := by
    intro a ha
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    change ⌊(q : ℝ)*circleDist (sample a)⌋₊ ≤ q
    apply Nat.floor_le_of_le
    have hd : circleDist (sample a) ≤ 1/2 := abs_sub_round (sample a)
    calc
      _ ≤ (q : ℝ)*(1/2) := mul_le_mul_of_nonneg_left hd hq'.le
      _ ≤ _ := by linarith
  have hlocal (k : ℕ) : ∑ a ∈ S with g a=k, reciprocalWeight N (sample a) ≤ 8*w k := by
    let F := S.filter (fun a => g a=k)
    have hF : F.card ≤ 8 := by
      refine card_perturbed_grid_shell_le_eight q hq F θ k ?_
      intro a ha
      have ha' := (mem_filter.mp ha).1
      have hk := (mem_filter.mp ha).2
      obtain ⟨r, hr, hclose⟩ := happrox a ha'
      have hg := shell_lower_upper q hq (sample a)
      change (g a : ℝ)/(q : ℝ) ≤ circleDist (sample a) ∧
        circleDist (sample a) < ((g a : ℝ)+1)/(q : ℝ) at hg
      rw [hk] at hg
      exact ⟨r,sample a,hr,hclose,hg⟩
    have hw : 0 ≤ w k := by dsimp [w]; split <;> positivity
    calc
      _ ≤ ∑ _ ∈ F, w k := by
        refine sum_le_sum (fun a ha => ?_)
        have hk := (mem_filter.mp ha).2
        by_cases hk' : k=0
        · simpa [w,hk'] using reciprocalWeight_le_length N (sample a)
        · simp only [w,hk',if_false]
          have hg := (shell_lower_upper q hq (sample a)).1
          change (g a : ℝ)/(q : ℝ) ≤ circleDist (sample a) at hg
          rw [hk] at hg
          exact reciprocalWeight_le_at_nonzero_shell N q k hq (by omega) _ hg
      _ = (F.card : ℝ)*w k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hw
  calc
    _ = ∑ k ∈ range (q+1), ∑ a ∈ S with g a=k, reciprocalWeight N (sample a) :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ range (q+1), 8*w k := sum_le_sum (fun k _ => hlocal k)
    _ = _ := by
      rw [Finset.sum_range_succ']
      simp only [w, Nat.succ_ne_zero, if_false, if_pos rfl, harmonic, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast, ← Finset.mul_sum]
      calc
        _ = 8*(N : ℝ)+8*∑ i ∈ range q, (q : ℝ)/(2*((i+1 : ℕ) : ℝ)) := by ring
        _ = _ := by
          congr 1
          simp only [mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring

end CubeFourierGridWeight

end CubeFlatUnit68

/- local dependency: CubeFourierRationalBlock -/
section CubeFlatUnit69

/-! Apply translated-grid arithmetic to one full q-block of beta*m. -/
namespace CubeFourierRationalBlock

open Finset CubeFourierGridWeight
open scoped BigOperators

theorem sum_zmod_vals (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    (∑ r : ZMod q, f r.val) = ∑ j ∈ range q, f j := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      _ = ∑ r : Fin (q+1), f r.val := by
        symm
        exact Fintype.sum_equiv (ZMod.finEquiv (q+1)).toEquiv _ _ (fun _ => rfl)
      _ = _ := Fin.sum_univ_eq_sum_range f (q+1)

theorem reciprocalWeight_le_rational_block (N q : ℕ) (hq : 0 < q) (a L : ℤ)
    (β : ℝ) (hcop : IsCoprime (q : ℤ) a)
    (hclose : |β-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2) :
    (∑ j ∈ range q, reciprocalWeight N (β*((L : ℝ)+(j : ℝ)))) ≤
    8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ) := by
  letI : NeZero q := ⟨ne_of_gt hq⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨u, hu⟩ := (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr hcop
  let E : ZMod q ≃ ZMod q := {
    toFun := fun x => (u : ZMod q)*x
    invFun := fun x => (↑u⁻¹ : ZMod q)*x
    left_inv := by
      intro x
      simp [← mul_assoc]
    right_inv := by
      intro x
      simp [← mul_assoc] }
  let sample (x : ZMod q) := β*((L : ℝ)+((E.symm x).val : ℝ))
  have happrox : ∀ x ∈ (univ : Finset (ZMod q)), ∃ r : ℤ, (r : ZMod q) = x ∧
      |sample x-(β*(L : ℝ)+(r : ℝ)/(q : ℝ))| ≤ 1/(q : ℝ) := by
    intro x hx
    let j := (E.symm x).val
    let r := a*(j : ℤ)
    refine ⟨r, ?_, ?_⟩
    · dsimp [r]
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ← hu]
      exact E.apply_symm_apply x
    · have hdiff :
          sample x-(β*(L : ℝ)+(r : ℝ)/(q : ℝ)) = (j : ℝ)*(β-(a : ℝ)/(q : ℝ)) := by
        dsimp [sample, r, j]
        push_cast
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hj : (j : ℝ) ≤ q := by exact_mod_cast (ZMod.val_lt (E.symm x)).le
      calc
        _ ≤ (q : ℝ)*(1/(q : ℝ)^2) :=
          mul_le_mul hj hclose (abs_nonneg _) hq'.le
        _ = _ := by field_simp [ne_of_gt hq']
  have hest := sum_reciprocalWeight_le_block q hq N univ (β*(L : ℝ)) sample happrox
  have heq : (∑ x : ZMod q, reciprocalWeight N (β*((L : ℝ)+(x.val : ℝ)))) =
      ∑ x : ZMod q, reciprocalWeight N (sample x) := by
    refine Fintype.sum_equiv E _ _ ?_
    intro x
    simp [sample]
  rw [← sum_zmod_vals q, heq]
  exact hest

end CubeFourierRationalBlock

end CubeFlatUnit69

/- local dependency: CubeFourierCubicBridge -/
section CubeFlatUnit70

/-! Algebra and exact interval geometry for the doubly differenced cubic phase.
    It does not yet link to the finite cyclic zero extension. -/
namespace CubeFourierCubicBridge

open CubeFourierLinear
open scoped ComplexConjugate BigOperators

lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

/-- The double multiplicative difference of a cubic phase is affine. -/
theorem cubic_double_diff (α n h k : ℝ) :
    (e (α*(n+k+h)^3) * conj (e (α*(n+k)^3))) *
      conj (e (α*(n+h)^3) * conj (e (α*n^3))) =
    e ((3*α*h*k*(h+k)) + n*(6*α*h*k)) := by
  rw [← e_sub, ← e_sub, ← e_sub]
  congr 1
  ring

def overlapLo (h k : ℤ) : ℤ := max (max 0 (-h)) (max (-k) (-h-k))
def overlapHi (N h k : ℤ) : ℤ := min (min N (N-h)) (min (N-k) (N-h-k))

theorem overlap_iff (N h k n : ℤ) :
    (0 ≤ n ∧ n < N) ∧ (0 ≤ n+h ∧ n+h < N) ∧
      (0 ≤ n+k ∧ n+k < N) ∧ (0 ≤ n+h+k ∧ n+h+k < N) ↔
    overlapLo h k ≤ n ∧ n < overlapHi N h k := by
  simp only [overlapLo, overlapHi, max_le_iff, lt_min_iff]
  omega

theorem overlap_length_le (N h k : ℤ) :
    overlapHi N h k - overlapLo h k ≤ N := by
  have hlo : 0 ≤ overlapLo h k := by
    unfold overlapLo
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hhi : overlapHi N h k ≤ N := by
    unfold overlapHi
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  omega

end CubeFourierCubicBridge

end CubeFlatUnit70

/- local dependency: CubeFourierDifferencing -/
section CubeFlatUnit71

/-! Full finite autocorrelation inequality for the fourth moment.
    The next bridge is zero-extension to a cyclic group of size 4*N+1
    and identification of the double-difference overlap intervals. -/

namespace CubeFourierDifferencing

open Finset
open scoped BigOperators ComplexConjugate

variable {G : Type*} [Fintype G] [AddGroup G]

def shifted (f : G → ℂ) (h : G) (n : G) : ℂ :=
  f (n + h) * conj (f n)

def corr (f : G → ℂ) (h : G) : ℂ :=
  ∑ n, shifted f h n

theorem sum_corr (f : G → ℂ) :
    (∑ h, corr f h) = (∑ n, f n) * conj (∑ n, f n) := by
  simp only [corr, shifted]
  rw [Finset.sum_comm]
  calc
    (∑ n, ∑ h, f (n + h) * conj (f n))
       = ∑ n, (∑ a, f a) * conj (f n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addLeft n) _ _ (fun _ => rfl)
    _ = _ := by rw [map_sum, Finset.mul_sum]

theorem norm_sum_corr (f : G → ℂ) :
    ‖∑ h, corr f h‖ = ‖∑ n, f n‖ ^ 2 := by
  rw [sum_corr, Complex.norm_mul, Complex.norm_conj, pow_two]

omit [AddGroup G] in
lemma norm_sum_sq_le_card_mul (f : G → ℂ) :
    ‖∑ n, f n‖^2 ≤ (Fintype.card G : ℝ) * ∑ n, ‖f n‖^2 := by
  calc
    ‖∑ n, f n‖^2 ≤ (∑ n, ‖f n‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset G))
        (fun _ => (1 : ℝ)) (fun n => ‖f n‖)

/-- Two exact autocorrelations and one Cauchy–Schwarz inequality. -/
theorem fourth_le_double_corr (f : G → ℂ) :
    ‖∑ n, f n‖ ^ 4 ≤
      (Fintype.card G : ℝ) * ∑ h, ∑ k, ‖corr (shifted f h) k‖ := by
  calc
    ‖∑ n, f n‖ ^ 4 = ‖∑ h, corr f h‖ ^ 2 := by
      rw [norm_sum_corr]
      ring
    _ ≤ (Fintype.card G : ℝ) * ∑ h, ‖corr f h‖ ^ 2 := norm_sum_sq_le_card_mul _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro h hh
      change ‖∑ n, shifted f h n‖ ^ 2 ≤ _
      rw [← norm_sum_corr]
      exact norm_sum_le _ _

end CubeFourierDifferencing

end CubeFlatUnit71

/- local dependency: CubeFourierCutoff -/
section CubeFlatUnit72

/-! Applies the algebraic second difference and no-wrap result to a
    zero-extended finite cyclic cubic phase. The subsequent interval
    sum reindex is not included here. -/

namespace CubeFourierCutoff

open CubeFourierLinear CubeFourierCubicBridge CubeFourierDifferencing CubeFourierNoWrap

noncomputable def cut (N : ℕ) (α : ℝ) (i : ZMod (4*N+1)) : ℂ :=
  if i.val < N then e (α*(i.val : ℝ)^3) else 0

theorem cut_intCast_of_in (N : ℕ) (α : ℝ) {n : ℤ}
    (hn₀ : 0 ≤ n) (hn₁ : n < N) :
    cut N α (n : ZMod (4*N+1)) = e (α*(n : ℝ)^3) := by
  have hfirst : (n : ZMod (4*N+1)) = (n.toNat : ZMod (4*N+1)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn₀]
  have hlt : n.toNat < 4*N+1 := by omega
  have hsmall : n.toNat < N := by omega
  rw [hfirst, cut, ZMod.val_natCast_of_lt hlt, if_pos hsmall]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn₀]

theorem doubleTerm_of_overlap (N : ℕ) (α : ℝ) (n h k : ℤ)
    (H : overlapLo h k ≤ n ∧ n < overlapHi (N : ℤ) h k) :
    shifted (shifted (cut N α) (h : ZMod (4*N+1))) (k : ZMod (4*N+1))
      (n : ZMod (4*N+1)) =
    e ((3*α*(h : ℝ)*(k : ℝ)*((h : ℝ)+(k : ℝ))) + (n : ℝ)*(6*α*(h : ℝ)*(k : ℝ))) := by
  have ⟨hn, hnh, hnk, hnhk⟩ := (overlap_iff (N : ℤ) h k n).mpr H
  unfold shifted
  simp only [← Int.cast_add]
  rw [show n+k+h = n+h+k by omega, cut_intCast_of_in N α hnhk.1 hnhk.2,
    cut_intCast_of_in N α hnk.1 hnk.2,
    cut_intCast_of_in N α hnh.1 hnh.2,
    cut_intCast_of_in N α hn.1 hn.2]
  push_cast
  rw [show (n:ℝ)+(h:ℝ)+(k:ℝ) = (n:ℝ)+(k:ℝ)+(h:ℝ) by ring]
  exact cubic_double_diff α n h k

theorem val_lt_of_cut_ne (N : ℕ) (α : ℝ) {i : ZMod (4*N+1)}
    (hi : cut N α i ≠ 0) : i.val < N := by
  by_contra h
  simp [cut, h] at hi

theorem doubleTerm_ne_zero_implies_overlap (N : ℕ) (α : ℝ) (n h k : ℤ)
    (hn₀ : 0 ≤ n) (hn₁ : n < N)
    (hh₀ : -(2*(N : ℤ)) ≤ h) (hh₁ : h ≤ 2*(N : ℤ))
    (hk₀ : -(2*(N : ℤ)) ≤ k) (hk₁ : k ≤ 2*(N : ℤ))
    (H : shifted (shifted (cut N α) (h : ZMod (4*N+1))) (k : ZMod (4*N+1))
      (n : ZMod (4*N+1)) ≠ 0) :
    overlapLo h k ≤ n ∧ n < overlapHi (N : ℤ) h k := by
  unfold shifted at H
  simp only [← Int.cast_add, ne_eq, mul_eq_zero, map_eq_zero] at H
  have ha : cut N α ((n+h : ℤ) : ZMod (4*N+1)) ≠ 0 := by tauto
  have hb : cut N α ((n+k : ℤ) : ZMod (4*N+1)) ≠ 0 := by tauto
  have ch : cut N α ((n+k+h : ℤ) : ZMod (4*N+1)) ≠ 0 := by tauto
  have horder : n+k+h = n+h+k := by omega
  rw [horder] at ch
  let a : ℤ := ((n+h : ℤ) : ZMod (4*N+1)).val
  let b : ℤ := ((n+k : ℤ) : ZMod (4*N+1)).val
  let c : ℤ := ((n+h+k : ℤ) : ZMod (4*N+1)).val
  have a₀ : 0 ≤ a := by dsimp [a]; positivity
  have b₀ : 0 ≤ b := by dsimp [b]; positivity
  have c₀ : 0 ≤ c := by dsimp [c]; positivity
  have a₁ : a < N := by dsimp [a]; exact_mod_cast val_lt_of_cut_ne N α ha
  have b₁ : b < N := by dsimp [b]; exact_mod_cast val_lt_of_cut_ne N α hb
  have c₁ : c < N := by dsimp [c]; exact_mod_cast val_lt_of_cut_ne N α ch
  have ea : ((n+h : ℤ) : ZMod (4*N+1)) = (a : ZMod (4*N+1)) := by simp [a]
  have eb : ((n+k : ℤ) : ZMod (4*N+1)) = (b : ZMod (4*N+1)) := by simp [b]
  have ec : ((n+h+k : ℤ) : ZMod (4*N+1)) = (c : ZMod (4*N+1)) := by simp [c]
  obtain ⟨Ea,Eb,Ec⟩ :=
    four_corner_no_wrap N n h k a b c hn₀ hn₁ hh₀ hh₁ hk₀ hk₁ a₀ a₁ b₀ b₁ c₀ c₁ ea eb ec
  exact (overlap_iff (N : ℤ) h k n).mp
    ⟨⟨hn₀,hn₁⟩, ⟨by omega,by omega⟩, ⟨by omega,by omega⟩, ⟨by omega,by omega⟩⟩

end CubeFourierCutoff

end CubeFlatUnit72

/- local dependency: CubeFourierOverlapSum -/
section CubeFlatUnit73

/-! Converts a cyclic double autocorrelation to a literal affine interval sum. -/
namespace CubeFourierOverlapSum

open CubeFourierLinear CubeFourierCubicBridge CubeFourierDifferencing CubeFourierCutoff
open scoped BigOperators ComplexConjugate
open Finset

theorem sum_eq_prefix (N : ℕ) (f : ZMod (4*N+1) → ℂ)
    (hf : ∀ x, N ≤ x.val → f x = 0) :
    (∑ x, f x) = ∑ j ∈ range N, f (j : ZMod (4*N+1)) := by
  calc
    (∑ x, f x) = ∑ j : Fin (4*N+1), f (j.val : ZMod (4*N+1)) := by
      symm
      refine Fintype.sum_equiv (ZMod.finEquiv (4*N+1)).toEquiv _ _ ?_
      intro j
      have hval : (ZMod.finEquiv (4*N+1) j).val = j.val := rfl
      rw [← hval, ZMod.natCast_zmod_val]
      rfl
    _ = ∑ j ∈ range (4*N+1), f (j : ZMod (4*N+1)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j : ZMod (4*N+1))) (4*N+1)
    _ = _ := by
      rw [← sum_range_add_sum_Ico _ (by omega : N ≤ 4*N+1)]
      have hzero : ∑ j ∈ Ico N (4*N+1), f (j : ZMod (4*N+1)) = 0 := by
        apply sum_eq_zero
        intro j hj
        rcases mem_Ico.mp hj with ⟨hN, h4N⟩
        apply hf
        simpa only [ZMod.val_natCast_of_lt h4N]
      rw [hzero, add_zero]

lemma filter_range_overlap (N : ℕ) (h k : ℤ) :
    (range N).filter (fun j : ℕ => overlapLo h k ≤ (j : ℤ) ∧ (j : ℤ) < overlapHi (N : ℤ) h k) =
    (range ((overlapHi (N : ℤ) h k - overlapLo h k).toNat)).image
      (fun j => (overlapLo h k).toNat+j) := by
  have hlo : 0 ≤ overlapLo h k := by
    unfold overlapLo
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hhi : overlapHi (N : ℤ) h k ≤ (N : ℤ) := by
    unfold overlapHi
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  ext j
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hj, hj₀, hj₁⟩
    refine ⟨j-(overlapLo h k).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by omega, by omega, by omega⟩

theorem correlation_is_affine_interval (N : ℕ) (α : ℝ) (h k : ℤ)
    (hh₀ : -(2*(N : ℤ)) ≤ h) (hh₁ : h ≤ 2*(N : ℤ))
    (hk₀ : -(2*(N : ℤ)) ≤ k) (hk₁ : k ≤ 2*(N : ℤ)) :
    corr (shifted (cut N α) (h : ZMod (4*N+1))) (k : ZMod (4*N+1)) =
    ∑ j ∈ range (overlapHi (N : ℤ) h k - overlapLo h k).toNat,
      e ((3*α*(h : ℝ)*(k : ℝ)*((h : ℝ)+(k : ℝ))
          + ((overlapLo h k).toNat : ℝ)*(6*α*(h : ℝ)*(k : ℝ)))
         + (j : ℝ)*(6*α*(h : ℝ)*(k : ℝ))) := by
  classical
  unfold corr
  rw [sum_eq_prefix N _ (fun x hx => by simp [shifted, cut, not_lt_of_ge hx])]
  calc
    _ = ∑ j ∈ range N,
      if overlapLo h k ≤ (j : ℤ) ∧ (j : ℤ) < overlapHi (N : ℤ) h k then
        e ((3*α*(h : ℝ)*(k : ℝ)*((h : ℝ)+(k : ℝ))) + (j : ℝ)*(6*α*(h : ℝ)*(k : ℝ)))
      else 0 := by
      apply sum_congr rfl
      intro j hj
      by_cases hc : overlapLo h k ≤ (j : ℤ) ∧ (j : ℤ) < overlapHi (N : ℤ) h k
      · rw [if_pos hc]
        simpa only [Int.cast_natCast] using doubleTerm_of_overlap N α (j : ℤ) h k hc
      · rw [if_neg hc]
        by_contra hz
        have hz' : shifted (shifted (cut N α) (h : ZMod (4*N+1))) (k : ZMod (4*N+1))
          ((j : ℤ) : ZMod (4*N+1)) ≠ 0 := by exact_mod_cast hz
        exact hc (doubleTerm_ne_zero_implies_overlap N α (j : ℤ) h k
          (by omega) (by have := mem_range.mp hj; omega) hh₀ hh₁ hk₀ hk₁ hz')
    _ = _ := by
      rw [← sum_filter, filter_range_overlap, sum_image (by intro x _ y _ hxy; exact Nat.add_left_cancel hxy)]
      apply sum_congr rfl
      intro j hj
      congr 1
      push_cast
      ring

end CubeFourierOverlapSum

end CubeFlatUnit73

/- local dependency: CubeFourierPrefixWeyl -/
section CubeFlatUnit74

/-! The Weyl fourth-moment differencing bound for cubic prefix sums,
    before grouping shifts by divisors or comparing rational frequencies. -/
namespace CubeFourierPrefixWeyl

open CubeFourierLinear CubeFourierCubicBridge CubeFourierDifferencing
  CubeFourierCutoff CubeFourierNoWrap CubeFourierOverlapSum
open scoped BigOperators
open Finset

noncomputable def center (N : ℕ) (u : ZMod (4*N+1)) : ℤ :=
  Classical.choose (centered_representative N u)

lemma center_spec (N : ℕ) (u : ZMod (4*N+1)) :
    -(2*(N : ℤ)) ≤ center N u ∧ center N u ≤ 2*(N : ℤ) ∧
      (center N u : ZMod (4*N+1)) = u :=
  Classical.choose_spec (centered_representative N u)

noncomputable def phaseBound (N : ℕ) (θ : ℝ) : ℝ :=
  if 0 < circleDist θ then min (N : ℝ) (1/(2*circleDist θ)) else N

lemma corr_le_phaseBound (N : ℕ) (α : ℝ) (u v : ZMod (4*N+1)) :
    ‖corr (shifted (cut N α) u) v‖ ≤
      phaseBound N (6*α*(center N u : ℝ)*(center N v : ℝ)) := by
  obtain ⟨hu₀, hu₁, hu⟩ := center_spec N u
  obtain ⟨hv₀, hv₁, hv⟩ := center_spec N v
  rw [← hu, ← hv] at ⊢
  -- Only rewrite the correlation inputs; retain the original representatives.
  simp only [hu, hv]
  conv_lhs => rw [← hu, ← hv, correlation_is_affine_interval N α _ _ hu₀ hu₁ hv₀ hv₁]
  let L := (overlapHi (N : ℤ) (center N u) (center N v) -
    overlapLo (center N u) (center N v)).toNat
  have hL : L ≤ N := by
    have hh := overlap_length_le (N : ℤ) (center N u) (center N v)
    dsimp [L]
    omega
  let θ := 6*α*(center N u : ℝ)*(center N v : ℝ)
  let β := 3*α*(center N u : ℝ)*(center N v : ℝ)*
      ((center N u : ℝ)+(center N v : ℝ))
    + ((overlapLo (center N u) (center N v)).toNat : ℝ)*θ
  change ‖∑ j ∈ range L, e (β+(j : ℝ)*θ)‖ ≤ phaseBound N θ
  by_cases hp : 0 < circleDist θ
  · rw [phaseBound, if_pos hp]
    exact (affine_phase_le_min θ β L hp).trans (min_le_min (by exact_mod_cast hL) le_rfl)
  · rw [phaseBound, if_neg hp]
    exact (affine_phase_le_length θ β L).trans (by exact_mod_cast hL)

theorem cube_prefix_fourth_differenced (N : ℕ) (α : ℝ) :
    ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖ ^ 4 ≤
      (4*(N : ℝ)+1) *
      ∑ u : ZMod (4*N+1), ∑ v : ZMod (4*N+1),
        phaseBound N (6*α*(center N u : ℝ)*(center N v : ℝ)) := by
  have hsum : (∑ x, cut N α x) = ∑ j ∈ range N, e (α*(j : ℝ)^3) := by
    rw [sum_eq_prefix N _ (fun x hx => by simp [cut, not_lt_of_ge hx])]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    simpa only [Int.cast_natCast] using cut_intCast_of_in N α (n := (j : ℤ))
      (by omega) (by omega)
  rw [← hsum]
  calc
    _ ≤ (Fintype.card (ZMod (4*N+1)) : ℝ) *
         ∑ u : ZMod (4*N+1), ∑ v : ZMod (4*N+1), ‖corr (shifted (cut N α) u) v‖ :=
      fourth_le_double_corr (cut N α)
    _ ≤ _ := by
      rw [ZMod.card]
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      exact corr_le_phaseBound N α u v

end CubeFourierPrefixWeyl

end CubeFlatUnit74

/- local dependency: CubeFourierCenterSum -/
section CubeFlatUnit75

/-! Reindex centered Weyl shifts and pair the two signs. -/
namespace CubeFourierCenterSum

open Finset CubeFourierPrefixWeyl CubeFourierNoWrap CubeFourierLinear
open scoped BigOperators

theorem sum_center_eq_sum_Icc (N : ℕ) (f : ℤ → ℝ) :
    (∑ u : ZMod (4*N+1), f (center N u)) =
    ∑ h ∈ Icc (-(2*(N : ℤ))) (2*(N : ℤ)), f h := by
  refine sum_bij (fun u _ => center N u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_Icc.mpr ⟨(center_spec N u).1,(center_spec N u).2.1⟩
  · intro u _ v _ huv
    have hu := (center_spec N u).2.2
    have hv := (center_spec N v).2.2
    rw [huv, hv] at hu
    exact hu.symm
  · intro h hh
    refine ⟨(h : ZMod (4*N+1)), mem_univ _, ?_⟩
    rcases mem_Icc.mp hh with ⟨hh₀,hh₁⟩
    have ⟨hu₀,hu₁,hu⟩ := center_spec N (h : ZMod (4*N+1))
    exact intCast_eq_of_close (by omega) (by omega) hu
  · intro u hu
    rfl

theorem circleDist_neg (θ : ℝ) : circleDist (-θ) = circleDist θ := by
  have h (x : ℝ) : ‖(x : UnitAddCircle)‖ = circleDist x := UnitAddCircle.norm_eq
  rw [← h, ← h]
  simp

theorem phaseBound_neg (N : ℕ) (θ : ℝ) : phaseBound N (-θ) = phaseBound N θ := by
  simp [phaseBound, circleDist_neg]

theorem phaseBound_zero (N : ℕ) : phaseBound N 0 = N := by
  have h : circleDist 0 = 0 := by simp [circleDist]
  simp [phaseBound, h]

theorem sum_int_positive_eq_nat (R : ℕ) (f : ℤ → ℝ) :
    (∑ h ∈ Icc (1 : ℤ) (R : ℤ), f h) =
     ∑ n ∈ Icc (1 : ℕ) R, f (n : ℤ) := by
  symm
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro u hu v hv huv
    omega
  · intro n hn
    have hn' := mem_Icc.mp hn
    exact ⟨n.toNat, mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
  · intro n hn
    rfl

theorem sum_symmetric_even (R : ℕ) (f : ℤ → ℝ) (hf : ∀ x, f (-x) = f x) :
    (∑ h ∈ Icc (-(R : ℤ)) (R : ℤ), f h) =
    f 0 + 2*∑ n ∈ Icc (1 : ℕ) R, f (n : ℤ) := by
  let P := Icc (1 : ℤ) (R : ℤ)
  let M := P.image (fun x => -x)
  have hdisj : Disjoint P M := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hy
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp hy
    omega
  have hnot : (0 : ℤ) ∉ P ∪ M := by
    intro hz
    rcases mem_union.mp hz with hp | hm
    · have h := mem_Icc.mp hp
      omega
    · obtain ⟨y,hy,hyx⟩ := mem_image.mp hm
      have h := mem_Icc.mp hy
      omega
  have heq : Icc (-(R : ℤ)) (R : ℤ) = insert 0 (P ∪ M) := by
    ext x
    constructor
    · intro hx
      have hx' := mem_Icc.mp hx
      by_cases hz : x = 0
      · rw [hz]; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        by_cases hpos : 0 < x
        · apply mem_union_left
          exact mem_Icc.mpr ⟨by omega,by omega⟩
        · apply mem_union_right
          exact mem_image.mpr ⟨-x,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro hx
      rcases mem_insert.mp hx with hz | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · rcases mem_union.mp hx with hp | hm
        · have hp' := mem_Icc.mp hp
          exact mem_Icc.mpr ⟨by omega,by omega⟩
        · obtain ⟨y,hy,hyx⟩ := mem_image.mp hm
          have hy' := mem_Icc.mp hy
          exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hM : (∑ x ∈ M, f x) = ∑ x ∈ P, f x := by
    rw [show M = P.image (fun x => -x) from rfl, sum_image (by intro x _ y _ h; exact neg_injective h)]
    exact sum_congr rfl (fun x _ => hf x)
  rw [heq, sum_insert hnot, sum_union hdisj, hM]
  change f 0 + ((∑ x ∈ Icc (1 : ℤ) (R : ℤ), f x) +
    ∑ x ∈ Icc (1 : ℤ) (R : ℤ), f x) = _
  rw [sum_int_positive_eq_nat]
  ring

end CubeFourierCenterSum

end CubeFlatUnit75

/- local dependency: CubeFourierOneDimensional -/
section CubeFlatUnit76

/-! The cubic differencing inequality as one divisor-weighted sum of
    reciprocal-distance terms. No rational approximation is assumed here. -/
namespace CubeFourierOneDimensional

open Finset CubeFourierLinear CubeFourierPrefixWeyl
  CubeFourierCenterSum CubeFourierDivisors
open scoped BigOperators

theorem cube_prefix_fourth_divisor_grouped (N : ℕ) (α : ℝ) :
    ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖ ^ 4 ≤
    (4*(N : ℝ)+1) * ((8*(N : ℝ)+1)*(N : ℝ) +
      4*∑ m ∈ Icc 1 ((2*N)*(2*N)), (m.divisors.card : ℝ)*
        phaseBound N (6*α*(m : ℝ))) := by
  let R : ℕ := 2*N
  let I := Icc (-(R : ℤ)) (R : ℤ)
  let G (h k : ℤ) := phaseBound N (6*α*(h : ℝ)*(k : ℝ))
  let w (m : ℕ) := phaseBound N (6*α*(m : ℝ))
  have heven₁ (h k : ℤ) : G (-h) k = G h k := by
    simp [G, mul_neg, neg_mul, phaseBound_neg]
  have heven₂ (h k : ℤ) : G h (-k) = G h k := by
    simp [G, mul_neg, phaseBound_neg]
  have h0₁ (k : ℤ) : G 0 k = N := by simp [G, phaseBound_zero]
  have h0₂ (h : ℤ) : G h 0 = N := by simp [G, phaseBound_zero]
  have hI : Icc (-(2*(N : ℤ))) (2*(N : ℤ)) = I := by simp [I,R]
  have hrow (h : ℤ) :
      (∑ v : ZMod (4*N+1), G h (center N v)) = ∑ k ∈ I, G h k :=
    (sum_center_eq_sum_Icc N _).trans (by rw [hI])
  have hevenRow (h : ℤ) : (∑ k ∈ I, G (-h) k) = ∑ k ∈ I, G h k :=
    sum_congr rfl (fun k _ => heven₁ h k)
  have hrowReal (h : ℤ) :
      (∑ k ∈ I, G h k) = G h 0 + 2*∑ k ∈ Icc 1 R, G h k :=
    sum_symmetric_even R _ (heven₂ h)
  have hpositive (h k : ℕ) : G h k = w (h*k) := by
    dsimp [G,w]
    congr 1
    push_cast
    ring
  have hcard : (Icc (1 : ℕ) R).card = R := by simp
  have hsum :
      (∑ u : ZMod (4*N+1), ∑ v : ZMod (4*N+1), G (center N u) (center N v)) =
      (8*(N : ℝ)+1)*(N : ℝ) + 4*∑ h ∈ Icc 1 R, ∑ k ∈ Icc 1 R, w (h*k) := by
    calc
      _ = ∑ h ∈ I, ∑ k ∈ I, G h k := by
        rw [sum_center_eq_sum_Icc N (fun h : ℤ => ∑ v : ZMod (4*N+1), G h (center N v)), hI]
        exact sum_congr rfl (fun h _ => hrow h)
      _ = _ := by
        rw [show (∑ h ∈ I, ∑ k ∈ I, G h k) =
              (∑ k ∈ I, G 0 k) + 2*∑ h ∈ Icc 1 R, ∑ k ∈ I, G h k
            from sum_symmetric_even R _ hevenRow]
        simp_rw [hrowReal, h0₁, h0₂, hpositive, sum_add_distrib,
          sum_const, nsmul_eq_mul, hcard, ← mul_sum]
        dsimp [R]
        push_cast
        ring
  have hw (m : ℕ) : 0 ≤ w m := by
    unfold w phaseBound
    split
    · positivity
    · positivity
  calc
    _ ≤ (4*(N : ℝ)+1) *
        ∑ u : ZMod (4*N+1), ∑ v : ZMod (4*N+1), G (center N u) (center N v) :=
      cube_prefix_fourth_differenced N α
    _ = (4*(N : ℝ)+1) *
        ((8*(N : ℝ)+1)*(N : ℝ) + 4*∑ h ∈ Icc 1 R, ∑ k ∈ Icc 1 R, w (h*k)) := by
      rw [hsum]
    _ ≤ _ := by
      gcongr
      exact sum_products_le_divisor_weight R w hw

end CubeFourierOneDimensional

end CubeFlatUnit76

/- local dependency: CubeFourierQuantitativeWeyl -/
section CubeFlatUnit77

/-! Explicit quantitative cubic fourth-moment bound, before taking a
    subpower limit in the divisor parameter or choosing Dirichlet ranges. -/

namespace CubeFourierQuantitativeWeyl

open Finset CubeFourierGridWeight CubeFourierRationalBlock
  CubeFourierOneDimensional CubeFourierLinear
open scoped BigOperators

lemma reciprocalWeight_nonneg (N : ℕ) (x : ℝ) : 0 ≤ reciprocalWeight N x := by
  unfold reciprocalWeight
  split <;> positivity

theorem reciprocalWeight_le_blocks (N q : ℕ) (hq : 0 < q) (a L : ℤ)
    (β : ℝ) (hcop : IsCoprime (q : ℤ) a)
    (hclose : |β-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2)
    (J : ℕ) :
    (∑ j ∈ range (J*q), reciprocalWeight N (β*((L : ℝ)+(j : ℝ)))) ≤
    (J : ℝ)*(8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ)) := by
  let C : ℝ := 8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ)
  change (∑ j ∈ range (J*q), reciprocalWeight N (β*((L : ℝ)+(j : ℝ)))) ≤ (J : ℝ)*C
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    apply add_le_add ih
    have h := reciprocalWeight_le_rational_block N q hq a
      (L + (J*q : ℕ)) β hcop hclose
    calc
      _ = ∑ i ∈ range q,
          reciprocalWeight N (β*(((L + (J*q : ℕ) : ℤ) : ℝ)+(i : ℝ))) := by
        refine sum_congr rfl (fun i _ => ?_)
        congr 2
        push_cast
        ring
      _ ≤ _ := h

theorem reciprocalWeight_le_initial (N q : ℕ) (hq : 0 < q) (a : ℤ)
    (β : ℝ) (hcop : IsCoprime (q : ℤ) a)
    (hclose : |β-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2)
    (H : ℕ) :
    (∑ m ∈ Icc 1 H, reciprocalWeight N (β*(m : ℝ))) ≤
    ((H/q+1 : ℕ) : ℝ)*(8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ)) := by
  let J := H/q+1
  have hJ : H ≤ J*q := by
    have hrem := Nat.mod_lt H hq
    have hsum := Nat.mod_add_div H q
    dsimp [J]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (H/q) q]
    omega
  have hrewrite :
      (∑ m ∈ Icc 1 H, reciprocalWeight N (β*(m : ℝ))) =
      ∑ j ∈ range H, reciprocalWeight N (β*((1:ℝ)+(j : ℝ))) := by
    symm
    rw [range_eq_Ico]
    have he (j : ℕ) : (1:ℝ)+(j:ℝ) = ((j+1 : ℕ) : ℝ) := by push_cast; ring
    simp_rw [he]
    rw [sum_Ico_add' (fun j : ℕ => reciprocalWeight N (β*(j : ℝ))) 0 H (c := 1)]
    simp only [Nat.zero_add, Ico_add_one_right_eq_Icc]
  rw [hrewrite]
  calc
    _ ≤ ∑ j ∈ range (J*q), reciprocalWeight N (β*((1:ℝ)+(j : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hJ)
        (fun j _ _ => reciprocalWeight_nonneg N _)
    _ ≤ _ := by simpa [J] using reciprocalWeight_le_blocks N q hq a 1 β hcop hclose J

/-- Explicit classical cubic Weyl bound on a prefix. A nonnegative D
    majorizing the divisor count up to 4N² can be chosen using the
    separately proved uniform elementary divisor bound. -/
theorem cube_prefix_weyl_explicit (N q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ)
    (hcop : IsCoprime (q : ℤ) a)
    (hclose : |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2)
    (D : ℕ) (hD : ∀ m ∈ Icc 1 ((2*N)*(2*N)), m.divisors.card ≤ D) :
    ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖ ^ 4 ≤
    (4*(N : ℝ)+1) * ((8*(N : ℝ)+1)*(N : ℝ) +
      4*(D : ℝ)*(((((2*N)*(2*N))/q+1 : ℕ) : ℝ) *
        (8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ)))) := by
  let H : ℕ := (2*N)*(2*N)
  change ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖^4 ≤
      (4*(N : ℝ)+1)*((8*(N : ℝ)+1)*(N : ℝ)+4*(D : ℝ)*
      (((H/q+1 : ℕ) : ℝ)*(8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ))))
  apply (cube_prefix_fourth_divisor_grouped N α).trans
  have hB : (∑ m ∈ Icc 1 H, (m.divisors.card : ℝ)*
        reciprocalWeight N (6*α*(m : ℝ))) ≤
      (D : ℝ) * (((H/q+1 : ℕ) : ℝ)*(8*(N : ℝ)+4*(q : ℝ)*(harmonic q : ℝ))) := by
    calc
      _ ≤ ∑ m ∈ Icc 1 H, (D : ℝ)*reciprocalWeight N (6*α*(m : ℝ)) := by
        apply sum_le_sum
        intro m hm
        apply mul_le_mul_of_nonneg_right _ (reciprocalWeight_nonneg N _)
        exact_mod_cast hD m hm
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (reciprocalWeight_le_initial N q hq a (6*α) hcop hclose H) (Nat.cast_nonneg _)
  change (4*(N : ℝ)+1)*((8*(N : ℝ)+1)*(N : ℝ)+4*
    ∑ m ∈ Icc 1 H, (m.divisors.card : ℝ)*reciprocalWeight N (6*α*(m : ℝ))) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hB (by norm_num)

end CubeFourierQuantitativeWeyl

end CubeFlatUnit77

/- local dependency: CubeFourierGaussReduction -/
section CubeFlatUnit78

/-! A complete cubic sum at length q uses a rational approximant to 6α
    whose reduced denominator lies between q/6 and q. -/
namespace CubeFourierGaussReduction

open Finset CubeFourierDivisors CubeFourierLinear CubeFourierQuantitativeWeyl
open scoped BigOperators

theorem reduce_six_rational (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime (q : ℤ) a) :
    ∃ b : ℤ, ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ q ≤ 6*r ∧ IsCoprime (r : ℤ) b ∧
      6*((a : ℝ)/(q : ℝ)) = (b : ℝ)/(r : ℝ) := by
  let z : ℚ := Rat.divInt (6*a) q
  have hr : 0 < z.den := z.den_pos
  have hden : z.den ∣ q := by
    dsimp [z]
    exact_mod_cast Rat.den_dvd (6*a) (q : ℤ)
  have hfrac : 6*((a : ℝ)/(q : ℝ)) = (z.num : ℝ)/(z.den : ℝ) := by
    rw [← Rat.cast_def z]
    dsimp [z]
    rw [Rat.cast_divInt]
    push_cast
    ring
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hr' : (z.den : ℝ) ≠ 0 := by positivity
  have hcross : (6*a)*(z.den : ℤ) = z.num*(q : ℤ) := by
    have hfrac' : (6*(a : ℝ))/(q : ℝ) = (z.num : ℝ)/(z.den : ℝ) := by
      exact (by ring : (6*(a : ℝ))/(q : ℝ) = 6*((a : ℝ)/(q : ℝ))).trans hfrac
    exact_mod_cast (div_eq_div_iff hq' hr').mp hfrac'
  have hmul : (q : ℤ) ∣ (6*(z.den : ℤ))*a := by
    refine ⟨z.num, ?_⟩
    calc
      _ = (6*a)*(z.den : ℤ) := by ring
      _ = _ := hcross.trans (mul_comm _ _)
  have hlow : q ∣ 6*z.den := by exact_mod_cast hcop.dvd_of_dvd_mul_right hmul
  exact ⟨z.num,z.den,hr,Nat.le_of_dvd hq hden,Nat.le_of_dvd (by positivity) hlow,
    (Int.isCoprime_iff_nat_coprime.mpr z.reduced).symm,hfrac⟩

def sqrtDivisorConstant : ℕ := 4*((4:ℕ)^4)^(2^4)

theorem divisor_le_sqrt_bound (q : ℕ) {m : ℕ} (hm : m ≠ 0)
    (hcap : m ≤ (2*q)*(2*q)) :
    m.divisors.card ≤ sqrtDivisorConstant*(q.sqrt+1) := by
  let C : ℕ := ((4:ℕ)^4)^(2^4)
  have hc : 0 < sqrtDivisorConstant := by
    unfold sqrtDivisorConstant
    positivity
  have hbase : sqrtDivisorConstant ≤ sqrtDivisorConstant^4 := by
    simpa using Nat.pow_le_pow_right hc (by decide : 1 ≤ 4)
  have hs : q ≤ (q.sqrt+1)^2 := (Nat.lt_succ_sqrt' q).le
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ ≤ C*m := divisors_pow_le_explicit_mul 4 (by decide) hm
    _ ≤ C*((2*q)*(2*q)) := Nat.mul_le_mul_left _ hcap
    _ = sqrtDivisorConstant*q^2 := by unfold sqrtDivisorConstant C; ring
    _ ≤ sqrtDivisorConstant*((q.sqrt+1)^2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = sqrtDivisorConstant*(q.sqrt+1)^4 := by rw [← pow_mul]
    _ ≤ sqrtDivisorConstant^4*(q.sqrt+1)^4 := Nat.mul_le_mul_right _ hbase
    _ = _ := by rw [mul_pow]

end CubeFourierGaussReduction

end CubeFlatUnit78

/- local dependency: CubeFourierGaussBound -/
section CubeFlatUnit79

/-! Decay of normalized complete cubic Gauss factors, uniformly in
    reduced numerators. Uses the exact quantitative prefix bound. -/
namespace CubeFourierGaussBound

open Finset CubeFourierGaussReduction CubeFourierQuantitativeWeyl CubeFourierLinear
open scoped BigOperators

noncomputable def completeGauss (q : ℕ) (a : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)

noncomputable def quarterRoot (q : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (q : ℝ))

lemma quarterRoot_sq (q : ℕ) : (quarterRoot q)^2 = Real.sqrt (q : ℝ) :=
  Real.sq_sqrt (by positivity)

lemma quarterRoot_fourth (q : ℕ) : (quarterRoot q)^4 = q := by
  rw [show (quarterRoot q)^4 = ((quarterRoot q)^2)^2 by ring, quarterRoot_sq,
    Real.sq_sqrt (by positivity)]

lemma quarterRoot_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ quarterRoot q := by
  unfold quarterRoot
  rw [Real.one_le_sqrt, Real.one_le_sqrt]
  exact_mod_cast (show 1 ≤ q by omega)

theorem complete_gauss_fourth_le (q : ℕ) (hq : 0 < q) (a : ℤ)
    (hcop : IsCoprime (q : ℤ) a) :
    ‖completeGauss q a‖^4 ≤ (45 + 24000*(sqrtDivisorConstant : ℝ))/quarterRoot q := by
  obtain ⟨b,r,hr₀,hr₁,hr₂,hrcop,hfrac⟩ := reduce_six_rational q hq a hcop
  let Q : ℝ := q
  let V : ℝ := r
  let U : ℝ := quarterRoot q
  let C : ℝ := sqrtDivisorConstant
  let D : ℕ := sqrtDivisorConstant*(q.sqrt+1)
  let α : ℝ := (a : ℝ)/Q
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have hV : 0 < V := by dsimp [V]; exact_mod_cast hr₀
  have hVr : V ≤ Q := by dsimp [V,Q]; exact_mod_cast hr₁
  have hVq : Q ≤ 6*V := by dsimp [V,Q]; exact_mod_cast hr₂
  have hQ1 : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (show 1 ≤ q by omega)
  have hU1 : 1 ≤ U := quarterRoot_ge_one hq
  have hUp : 0 < U := by linarith
  have hU4 : U^4 = Q := quarterRoot_fourth q
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hD : ∀ m ∈ Icc 1 ((2*q)*(2*q)), m.divisors.card ≤ D := by
    intro m hm
    obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
    exact divisor_le_sqrt_bound q (by omega) hm₁
  have hD' : (D : ℝ) ≤ 2*C*U^2 := by
    have hs_n : ((q.sqrt : ℕ) : ℝ)^2 ≤ Q := by
      dsimp [Q]
      exact_mod_cast Nat.sqrt_le' q
    have hs : ((q.sqrt : ℕ) : ℝ) ≤ U^2 := by
      rw [show U^2 = Real.sqrt Q from quarterRoot_sq q]
      exact Real.le_sqrt_of_sq_le hs_n
    have hU2 : 1 ≤ U^2 := by nlinarith
    have hsum : (q.sqrt : ℝ)+1 ≤ 2*U^2 := by linarith
    have h := mul_le_mul_of_nonneg_left hsum hC
    simpa only [D,C,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm, mul_left_comm,
      mul_assoc] using h
  have hlogV : Real.log V ≤ Real.log Q := Real.log_le_log hV hVr
  have hlogQ : Real.log Q = 4*Real.log U := by
    rw [← hU4, Real.log_pow]
    norm_num
  have hHr : (harmonic r : ℝ) ≤ 4*U := by
    have h₁ := harmonic_le_one_add_log r
    change (harmonic r : ℝ) ≤ 1+Real.log V at h₁
    have h₂ := Real.log_le_sub_one_of_pos hUp
    linarith
  have hsize : 8*Q+4*V*(harmonic r : ℝ) ≤ 24*Q*U := by
    have h : (4*V)*(harmonic r : ℝ) ≤ (4*Q)*(4*U) :=
      mul_le_mul (by linarith) hHr (by
        rw [harmonic]
        push_cast
        positivity) (by positivity)
    have hs : Q ≤ Q*U := by
      simpa using mul_le_mul_of_nonneg_left hU1 hQ.le
    nlinarith
  have hcount : (((2*q)*(2*q)/r+1 : ℕ) : ℝ) ≤ 25*Q := by
    have hK : (((2*q)*(2*q)/r : ℕ) : ℝ)*V ≤ 4*Q^2 := by
      dsimp [V,Q]
      exact_mod_cast (show (((2*q)*(2*q)/r)*r) ≤ 4*q^2 by
        calc
          _ ≤ (2*q)*(2*q) := Nat.div_mul_le_self _ _
          _ = _ := by ring)
    have hx : 4*Q^2 ≤ (24*Q)*V := by
      have h := mul_le_mul_of_nonneg_left hVq (by positivity : 0 ≤ 4*Q)
      nlinarith
    have hK' : (((2*q)*(2*q)/r : ℕ) : ℝ) ≤ 24*Q :=
      le_of_mul_le_mul_right (hK.trans hx) hV
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hzero : |6*α-(b : ℝ)/(r : ℝ)| ≤ 1/(r : ℝ)^2 := by
    change |6*((a : ℝ)/(q : ℝ))-(b : ℝ)/(r : ℝ)| ≤ _
    rw [hfrac, sub_self, abs_zero]
    positivity
  have hquant := cube_prefix_weyl_explicit q r hr₀ b α hrcop hzero D hD
  have hClean : ‖∑ j ∈ range q, e (α*(j : ℝ)^3)‖^4 ≤
      (45+24000*C)*Q^3*U^3 := by
    apply hquant.trans
    change (4*Q+1)*((8*Q+1)*Q+4*(D : ℝ)*
        (((((2*q)*(2*q)/r+1 : ℕ) : ℝ))*(8*Q+4*V*(harmonic r : ℝ)))) ≤ _
    calc
      _ ≤ 5*Q*(9*Q^2+4*(2*C*U^2)*((25*Q)*(24*Q*U))) := by
        have hharm₀ : (0:ℝ) ≤ (harmonic r : ℝ) := by
          rw [harmonic,Rat.cast_sum]
          positivity
        have hk := mul_le_mul hcount hsize
          (by positivity : 0 ≤ 8*Q+4*V*(harmonic r : ℝ)) (by positivity : 0 ≤ 25*Q)
        have hdc := mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 4)
        have hprod := mul_le_mul hdc hk (by positivity) (by positivity)
        have hsum := add_le_add (by nlinarith : (8*Q+1)*Q ≤ 9*Q^2) hprod
        exact mul_le_mul (by linarith) hsum (by positivity) (by positivity)
      _ = 45*Q^3+24000*C*Q^3*U^3 := by ring
      _ ≤ _ := by
        have hU3 : 1 ≤ U^3 := one_le_pow₀ hU1
        have h := mul_le_mul_of_nonneg_left hU3 (by positivity : 0 ≤ 45*Q^3)
        nlinarith
  rw [completeGauss, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  change Q⁻¹^4 * ‖∑ j ∈ range q, e (α*(j : ℝ)^3)‖^4 ≤ (45+24000*C)/U
  calc
    _ ≤ Q⁻¹^4 * ((45+24000*C)*Q^3*U^3) :=
      mul_le_mul_of_nonneg_left hClean (by positivity)
    _ = _ := by
      rw [← hU4]
      field_simp [ne_of_gt hUp]
      <;> ring

end CubeFourierGaussBound

end CubeFlatUnit79

/- local dependency: CubeFourierGaussDecay -/
section CubeFlatUnit80

/-! Complete cubic Gauss decay, uniform in reduced numerators. -/
namespace CubeFourierGaussDecay

open CubeFourierGaussBound CubeFourierGaussReduction

theorem complete_gauss_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, IsCoprime (q : ℤ) a →
      ‖completeGauss q a‖ < ε := by
  let C : ℝ := 45+24000*(sqrtDivisorConstant : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (C/ε^4))
  have hT1 : (1:ℝ) < T := (le_max_left _ _).trans_lt hT
  have hTp : (0:ℝ) < T := by linarith
  have hTnat : 0 < T := by exact_mod_cast hTp
  have hε₄ : 0 < ε^4 := by positivity
  have hCT : C/(T:ℝ) < ε^4 := by
    apply (div_lt_iff₀ hTp).2
    have h := (div_lt_iff₀ hε₄).1 ((le_max_right _ _).trans_lt hT)
    linarith
  refine ⟨T^4,?_⟩
  intro q hq a hc
  have hqp : 0 < q := (pow_pos hTnat _).trans_le hq
  have hqr : ((T:ℝ)^4) ≤ q := by exact_mod_cast hq
  have hroot : (T:ℝ) ≤ quarterRoot q := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by
      unfold quarterRoot
      positivity : 0 ≤ quarterRoot q) (by norm_num : 4 ≠ 0)
    rw [quarterRoot_fourth] at h'
    exact (not_lt.mpr hqr) h'
  have hval : ‖completeGauss q a‖^4 < ε^4 :=
    ((complete_gauss_fourth_le q hqp a hc).trans
      (div_le_div_of_nonneg_left hC.le hTp hroot)).trans_lt hCT
  by_contra! h
  exact (not_lt.mpr (pow_le_pow_left₀ hε.le h 4)) hval

end CubeFourierGaussDecay

end CubeFlatUnit80

/- local dependency: CubeFourierHarmonicReduction -/
section CubeFlatUnit81

/-! Every periodic-model harmonic coefficient is a complete cubic
    Gauss sum at the reduced denominator of its frequency. -/
namespace CubeFourierHarmonicReduction

open Finset CubeFourierLinear CubeFourierMajorBlock CubeFourierBlockAccumulation
  CubeFourierRootMultiplicity CubeFourierModelKernel CubeFourierGaussBound
open scoped BigOperators

theorem sum_zmod_cast_range {A : Type*} [AddCommMonoid A] (Q : ℕ) [NeZero Q]
    (f : ℕ → A) :
    (∑ r : ZMod Q, f r.val) = ∑ r ∈ range Q, f r := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q =>
    calc
      _ = ∑ r : Fin (Q+1), f r.val := by
        symm
        exact Fintype.sum_equiv (ZMod.finEquiv (Q+1)).toEquiv _ _ (fun _ => rfl)
      _ = _ := Fin.sum_univ_eq_sum_range f (Q+1)

theorem completeFactor_neg_reduced (Q q : ℕ) [NeZero Q] (hq : 0 < q)
    (k b : ℤ) (hdiv : q ∣ Q) (hfrac : (k : ℝ)/(Q : ℝ) = (b : ℝ)/(q : ℝ)) :
    completeFactor Q (-(k : ZMod Q)) = completeGauss q b := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  let f (j : ℕ) : ℂ := e (((b : ℝ)/(q : ℝ))*(j : ℝ)^3)
  have hcoef : (∑ r : ZMod Q, ZMod.stdAddChar (-((r^3)*(-(k : ZMod Q))))) =
      ∑ r ∈ range Q,f r := by
    rw [← sum_zmod_cast_range]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_neg,neg_neg]
    have hcast : r^3*(k : ZMod Q) = (((r.val : ℤ)^3*k : ℤ) : ZMod Q) := by
      simp [Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [hcast,stdChar_int_eq_e]
    dsimp [f]
    push_cast
    congr 1
    rw [← hfrac]
    ring
  obtain ⟨M,hM⟩ := hdiv
  have hMp : 0 < M := by
    by_contra! hz
    have : M=0 := by omega
    rw [this,mul_zero] at hM
    omega
  have hsum : (∑ r ∈ range Q, f r) = (M : ℂ)*(∑ r ∈ range q, f r) := by
    rw [hM, mul_comm q M, sum_range_blocks]
    calc
      _ = ∑ _ ∈ range M, ∑ r ∈ range q,f r := by
        refine sum_congr rfl fun j hj => ?_
        exact finite_period_block_rotate f q (rational_cubic_periodic b q hq) (j*q)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  unfold completeFactor completeGauss
  rw [hcoef,hsum,hM,Nat.cast_mul]
  have hqn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMn : (M : ℂ) ≠ 0 := by exact_mod_cast hMp.ne'
  field_simp [hqn,hMn]
  refine sum_congr rfl fun x _ => ?_
  dsimp [f]
  congr 1
  ring

theorem harmonic_denominator (Q : ℕ) [NeZero Q] (k : ℤ) :
    ∃ q : ℕ, ∃ b : ℤ, 0 < q ∧ q ∣ Q ∧ IsCoprime (q : ℤ) b ∧
      (k : ℝ)/(Q : ℝ) = (b : ℝ)/(q : ℝ) ∧
      completeFactor Q (-(k : ZMod Q)) = completeGauss q b := by
  let z := Rat.divInt k Q
  have hn : 0 < z.den := z.den_pos
  have hc : IsCoprime (z.den : ℤ) z.num :=
    (Int.isCoprime_iff_nat_coprime.mpr z.reduced).symm
  have hd : z.den ∣ Q := by
    dsimp [z]
    exact_mod_cast Rat.den_dvd k (Q : ℤ)
  have he : (k : ℝ)/(Q : ℝ) = (z.num : ℝ)/(z.den : ℝ) := by
    rw [← Rat.cast_def z]
    dsimp [z]
    rw [Rat.cast_divInt]
    push_cast
    rfl
  exact ⟨z.den,z.num,hn,hd,hc,he,completeFactor_neg_reduced Q z.den hn k z.num hd he⟩

theorem norm_completeFactor_le_one (Q : ℕ) [NeZero Q] (k : ZMod Q) :
    ‖completeFactor Q k‖ ≤ 1 := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  unfold completeFactor
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hsum : ‖∑ r : ZMod Q, ZMod.stdAddChar (-((r^3)*k))‖ ≤ (Q : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [AddChar.norm_apply,card_univ,ZMod.card]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hQ.ne')

end CubeFourierHarmonicReduction

end CubeFlatUnit81

/- local dependency: CubeFourierModelArcs -/
section CubeFlatUnit82

/-! Quantitative localization of the positive periodic model. -/
namespace CubeFourierModelArcs

open Finset CubeFourierLinear CubeFourierNearestHarmonic CubeFourierArcGeometry
  CubeFourierModelProfile CubeFourierModelKernel CubeFourierRootMultiplicity
  CubeFourierHarmonicReduction CubeFourierProfileDensity
open scoped BigOperators

noncomputable def modelAmplitude (Q : ℕ) [NeZero Q] (M : ℕ) (α : ℝ) : ℂ :=
  weightedModel Q M (fun j => density (samplePoint M j)) α

theorem sampledProfile_periodic_int (M : ℕ) (θ : ℝ) (k : ℤ) :
    sampledProfile M (θ+(k : ℝ)) = sampledProfile M θ := by
  unfold sampledProfile
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  have he : (θ+(k : ℝ))*((M+j : ℕ) : ℝ) = θ*((M+j : ℕ) : ℝ) +
      (((M+j : ℕ) : ℤ)*k : ℤ) := by push_cast; ring
  rw [he,e_add,e_int_cast,mul_one]

theorem norm_sampledProfile_le_three (M : ℕ) (hM : 0 < M) (θ : ℝ) :
    ‖sampledProfile M θ‖ ≤ 3 := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hden : density 1 = 1/3 := by norm_num [density]
  have hweight (j : ℕ) : density (samplePoint M j) ≤ 1/3 := by
    rw [← hden]
    apply density_antitone
    unfold samplePoint
    exact le_add_of_nonneg_right (by positivity)
  unfold sampledProfile
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hs : ‖∑ j ∈ range (7*M),
      (density (samplePoint M j) : ℂ)*e (θ*((M+j : ℕ) : ℝ))‖ ≤ (7*(M : ℝ))/3 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range (7*M), (1:ℝ)/3 := by
        refine sum_le_sum (fun j _ => ?_)
        rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (density_pos _)]
        exact hweight j
      _ = _ := by simp [sum_const,nsmul_eq_mul,Nat.cast_mul]; ring
  calc
    _ ≤ (M : ℝ)⁻¹*((7*(M:ℝ))/3) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by field_simp; nlinarith

theorem off_core_norm (M : ℕ) (hM : 0 < M) (θ D : ℝ)
    (hD : 0 < D) (hθ : D ≤ circleDist θ) :
    ‖sampledProfile M θ‖ ≤ 1/(6*(M : ℝ)*D) := by
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  apply (le_div_iff₀ (by positivity)).mpr
  have hbase := sampledProfile_weighted_off_arc M hM θ
  have hprod := (mul_le_mul_of_nonneg_left hθ (norm_nonneg (sampledProfile M θ))).trans hbase
  have hm := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 6*(M : ℝ) by positivity)
  rw [one_div_mul_cancel (by positivity : (6*(M : ℝ)) ≠ 0)] at hm
  nlinarith

theorem model_nearest_error (Q : ℕ) [NeZero Q] (M : ℕ) (hM : 0 < M) (α : ℝ) :
    ‖modelAmplitude Q M α -
      completeFactor Q (-(nearestIndex Q α : ZMod Q)) *
        sampledProfile M (α-(nearestIndex Q α : ℝ)/(Q : ℝ))‖ ≤
      (Q : ℝ)^2/(3*(M : ℝ)) := by
  classical
  let k := nearestIndex Q α
  let r : ZMod Q := k
  let f (b : ZMod Q) := completeFactor Q (-b) * sampledProfile M (α-(b.val : ℝ)/(Q : ℝ))
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hexp : modelAmplitude Q M α = ∑ b : ZMod Q, f b :=
    weightedModel_exact_expansion Q M _ α
  have hmain : f r =
      completeFactor Q (-r) * sampledProfile M (α-(k : ℝ)/(Q : ℝ)) := by
    obtain ⟨t,ht⟩ := val_frequency_diff_integer Q k
    dsimp [f]
    change _*_ = _*_
    rw [show α-(r.val : ℝ)/(Q : ℝ) =
        (α-(k : ℝ)/(Q : ℝ))+(t : ℝ) by dsimp [r]; linarith]
    rw [sampledProfile_periodic_int]
  rw [hexp]
  change ‖(∑ b : ZMod Q,f b) -
    completeFactor Q (-r)*sampledProfile M (α-(k : ℝ)/(Q : ℝ))‖ ≤ _
  rw [← hmain,← sum_erase_add _ _ (mem_univ r),add_sub_cancel_right]
  have hs (b : ZMod Q) (hb : b ∈ (univ : Finset (ZMod Q)).erase r) :
      ‖f b‖ ≤ (Q : ℝ)/(3*(M : ℝ)) := by
    have hbr : ((b.val : ℤ) : ZMod Q) ≠ (k : ZMod Q) := by
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (mem_erase.mp hb).1
    have hd := other_residue_dist_lower Q hQ α (b.val : ℤ) hbr
    push_cast at hd
    have ho := off_core_norm M hM (α-(b.val : ℝ)/(Q : ℝ))
      (1/(2*(Q : ℝ))) (by positivity) hd
    have he : 1/(6*(M : ℝ)*(1/(2*(Q : ℝ)))) = (Q : ℝ)/(3*(M : ℝ)) := by
      field_simp
      <;> ring
    rw [he] at ho
    dsimp [f]
    rw [norm_mul]
    exact (mul_le_mul (norm_completeFactor_le_one Q (-b)) ho (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  refine (norm_sum_le _ _).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((univ : Finset (ZMod Q)).erase r).card ≤ Q := by
    have := card_le_card (erase_subset r (univ : Finset (ZMod Q)))
    simpa only [card_univ,ZMod.card] using this
  calc
    _ ≤ (Q : ℝ)*((Q : ℝ)/(3*(M : ℝ))) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end CubeFourierModelArcs

end CubeFlatUnit82

/- local dependency: CubeFourierMajorArcEstimate -/
section CubeFlatUnit83

/-! The finite low-denominator major-arc approximation. Integrates
    exact rational-period blocks, a finite remainder, and Riemann cells. -/
namespace CubeFourierMajorArcEstimate

open Finset CubeFourierLinear CubeFourierMajorBlock CubeFourierRiemannGrid
  CubeFourierBlockAccumulation
open scoped BigOperators

noncomputable def blockAmplitude (N : ℕ) (α : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j ∈ range N, e (α*((N+j : ℕ) : ℝ)^3)

noncomputable def rationalFactor (q : ℕ) (a : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)

lemma rationalFactor_norm_le_one (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ‖rationalFactor q a‖ ≤ 1 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  unfold rationalFactor
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hs : ‖∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel₀ hq'.ne')

theorem major_arc_rescaled_error (N q : ℕ) (hN : 0 < N) (hq : 0 < q)
    (a : ℤ) (b : ℝ) :
    ‖blockAmplitude N ((a : ℝ)/(q : ℝ)+b/(N : ℝ)^3) -
      rationalFactor q a * profile b‖ ≤
      2*(1+24*Real.pi*|b|)*((q : ℝ)/(N : ℝ)) := by
  let M := N/q
  let d : ℝ := (q : ℝ)/(N : ℝ)
  let K : ℝ := 24*Real.pi*|b|
  let f (j : ℕ) : ℂ :=
    e (((a : ℝ)/(q : ℝ))*((N+j : ℕ) : ℝ)^3) *
    e (b*(((N+j : ℕ) : ℝ)/(N : ℝ))^3)
  let A : ℂ := ∑ j ∈ range q, e (((a : ℝ)/(q : ℝ))*(j : ℝ)^3)
  let F (j : ℕ) : ℂ := e (b*(1+(j : ℝ)*d)^3)
  let B : ℂ := ∑ j ∈ range M, F j
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hMq : M*q ≤ N := Nat.div_mul_le_self _ _
  have hrem : N-M*q < q := by
    dsimp [M]
    have hre := Nat.mod_lt N hq
    have hsum := Nat.mod_add_div N q
    rw [Nat.mul_comm q (N/q)] at hsum
    omega
  have hMqr : (M : ℝ)*(q : ℝ) ≤ N := by exact_mod_cast hMq
  have hlen : (M : ℝ)*d ≤ 1 := by
    dsimp [d]
    rw [← mul_div_assoc]
    exact (div_le_one hNp).mpr hMqr
  have hremr : (N : ℝ)-(M : ℝ)*(q : ℝ) ≤ q := by
    have ht : ((N-M*q : ℕ) : ℝ) ≤ q := by exact_mod_cast hrem.le
    simpa only [Nat.cast_sub hMq, Nat.cast_mul] using ht
  have htailIntegral : 1-(M : ℝ)*d ≤ d := by
    dsimp [d]
    rw [← mul_div_assoc, ← div_self hNp.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hremr hNp.le
  have hblock (k : ℕ) (hk : k < M) :
      ‖(∑ j ∈ range q, f (k*q+j))-F k*A‖ ≤ (q : ℝ)*(K*d) := by
    have hkq : (k+1)*q ≤ N := (Nat.mul_le_mul_right q (Nat.succ_le_of_lt hk)).trans hMq
    have hL₁ : (N+k*q)+q ≤ 2*N := by
      rw [Nat.add_mul, Nat.one_mul] at hkq
      omega
    have hb := rational_block_profile_error a N q (N+k*q) hN hq (by omega) hL₁ b
    have hanchor : ((N+k*q : ℕ) : ℝ)/(N : ℝ) = 1+(k : ℝ)*d := by
      dsimp [d]
      push_cast
      field_simp
    rw [hanchor] at hb
    change ‖(∑ j ∈ range q, f (k*q+j))-F k*A‖ ≤ (q : ℝ)*(K*d)
    simpa only [f, F, A, K, d, Nat.add_assoc, mul_assoc] using hb
  have hraw₁ : ‖(∑ j ∈ range (M*q), f j)-B*A‖ ≤ (M : ℝ)*((q : ℝ)*(K*d)) := by
    simpa only [B,sum_mul] using accumulation f (fun k => F k*A) M q _ hblock
  have hraw₂ : ‖(∑ j ∈ range N, f j)-(∑ j ∈ range (M*q), f j)‖ ≤ (q : ℝ) :=
    (prefix_truncation_norm_le f (M*q) N hMq (fun j=> by simp [f,norm_mul,norm_e])).trans
      (by exact_mod_cast hrem.le)
  have hraw : ‖(∑ j ∈ range N, f j)-B*A‖ ≤ (N : ℝ)*(d+K*d) := by
    have hsplit : (∑ j ∈ range N,f j)-B*A =
        ((∑ j ∈ range N,f j)-(∑ j ∈ range (M*q),f j)) +
        ((∑ j ∈ range (M*q),f j)-B*A) := by ring
    rw [hsplit]
    calc
      _ ≤ (q : ℝ)+(M : ℝ)*((q : ℝ)*(K*d)) :=
        (norm_add_le _ _).trans (add_le_add hraw₂ hraw₁)
      _ ≤ (q : ℝ)+(N : ℝ)*(K*d) := by
        apply add_le_add_right
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hMqr (mul_nonneg hK hd)
      _ = _ := by dsimp [d]; field_simp <;> ring
  have hAMP :
      blockAmplitude N ((a : ℝ)/(q : ℝ)+b/(N : ℝ)^3) =
      (N : ℂ)⁻¹*(∑ j ∈ range N,f j) := by
    unfold blockAmplitude
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    dsimp only [f]
    rw [← e_add]
    congr 1
    field_simp
    <;> ring
  have hG : (N : ℂ)⁻¹ * (B*A) = rationalFactor q a * (d • B) := by
    unfold rationalFactor
    change (N : ℂ)⁻¹*(B*A)=((q : ℂ)⁻¹*A)*(d • B)
    rw [Algebra.smul_def]
    dsimp [d]
    push_cast
    have hnC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp [hnC,hqC] <;> ring
  have hAMPerror : ‖blockAmplitude N ((a : ℝ)/(q : ℝ)+b/(N : ℝ)^3) -
      rationalFactor q a * (d • B)‖ ≤ d+K*d := by
    rw [hAMP,← hG,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast]
    calc
      _ ≤ (N : ℝ)⁻¹*((N : ℝ)*(d+K*d)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hNp.ne',one_mul]
  have hIntegral : ‖(d • B)-profile b‖ ≤ K*d+d := by
    rw [← norm_neg,neg_sub]
    have hgrid := cubic_anchor_truncation_error b d hd M hlen
    change ‖profile b-d • B‖ ≤ _ at hgrid
    apply hgrid.trans
    change (M : ℝ)*(K*d^2)+(1-(M : ℝ)*d) ≤ _
    have hL : (M : ℝ)*(K*d^2) ≤ K*d := by
      have ht := mul_le_mul_of_nonneg_right hlen (mul_nonneg hK hd)
      nlinarith
    linarith
  have hpost : ‖rationalFactor q a*(d • B)-rationalFactor q a*profile b‖ ≤ K*d+d := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (rationalFactor_norm_le_one q hq a) hIntegral
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  calc
    _ = ‖(blockAmplitude N ((a : ℝ)/(q : ℝ)+b/(N : ℝ)^3) -
       rationalFactor q a*(d • B)) + (rationalFactor q a*(d • B)- rationalFactor q a*profile b)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hAMPerror hpost).trans
      (by change d + K*d + (K*d+d) ≤ 2*(1+K)*d; nlinarith))

end CubeFourierMajorArcEstimate

end CubeFlatUnit83

/- local dependency: CubeFourierCofinalMinorArc -/
section CubeFlatUnit84

/-! Explicit minor-arc power saving on cofinal scales T^40. This does not
    select a Dirichlet approximant or establish the low-q major arcs. -/
namespace CubeFourierCofinalMinorArc

open Finset CubeFourierLinear CubeFourierDivisors CubeFourierQuantitativeWeyl
open scoped BigOperators

theorem exists_divisor_linear_in_powers (K : ℕ) (hK : 0 < K) :
    ∃ A : ℕ, 0 < A ∧ ∀ T m : ℕ, m ≠ 0 → m ≤ 16*T^K → m.divisors.card ≤ A*T := by
  let C : ℕ := (K^K)^(2^K)
  let A : ℕ := 16*C
  have hA : 0 < A := by dsimp [A,C]; positivity
  refine ⟨A,hA,?_⟩
  intro T m hm hcap
  have hbase : A ≤ A^K := by
    have h := Nat.pow_le_pow_right hA (by omega : 1 ≤ K)
    simpa using h
  apply (Nat.pow_le_pow_iff_left (by omega : K ≠ 0)).mp
  calc
    _ ≤ C*m := divisors_pow_le_explicit_mul K hK hm
    _ ≤ C*(16*T^K) := Nat.mul_le_mul_left _ hcap
    _ = A*T^K := by dsimp [A]; ring
    _ ≤ A^K*T^K := Nat.mul_le_mul_right _ hbase
    _ = _ := (mul_pow A T K).symm

theorem scaled_cap (T c : ℕ) (hc : c ≤ 2) :
    (2*(c*T^40))*(2*(c*T^40)) ≤ 16*T^80 := by
  calc
    _ ≤ (2*(2*T^40))*(2*(2*T^40)) := by gcongr
    _ = _ := by ring

lemma harmonic_le_linear_scale (T q : ℕ) (hT : 1 ≤ T) (hq : 0 < q) (hcap : q ≤ T^116) :
    (harmonic q : ℝ) ≤ 117*(T : ℝ) := by
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hcap' : (q : ℝ) ≤ (T:ℝ)^116 := by exact_mod_cast hcap
  have hlog := Real.log_le_log hq' hcap'
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlin := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < T)
  have hh := harmonic_le_one_add_log q
  linarith

/-- A uniform bound in q throughout the cofinal minor-arc denominator range. -/
theorem cofinal_cubic_prefix_fourth_le (A T c q : ℕ)
    (hA : 0 < A)
    (hmajor : ∀ t m : ℕ, m ≠ 0 → m ≤ 16*t^80 → m.divisors.card ≤ A*t)
    (hT : 1 ≤ T) (hc₀ : 1 ≤ c) (hc₁ : c ≤ 2)
    (hq₀ : T^4 ≤ q) (hq₁ : q ≤ T^116)
    (a : ℤ) (α : ℝ) (hcop : IsCoprime (q : ℤ) a)
    (hclose : |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2) :
    ‖∑ j ∈ range (c*T^40), e (α*(j : ℝ)^3)‖^4 ≤
      ((45+47600*(A : ℝ))/(T : ℝ)^2) * ((c*T^40 : ℕ) : ℝ)^4 := by
  let N : ℕ := c*T^40
  let D : ℕ := A*T
  let u : ℝ := T
  let n : ℝ := N
  let C : ℝ := A
  let Q : ℝ := q
  have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast hT
  have hup : 0 < u := by linarith
  have hn : u^40 ≤ n := by
    dsimp [n,N,u]
    push_cast
    have hc : (1:ℝ) ≤ c := by exact_mod_cast hc₀
    simpa [one_mul] using mul_le_mul_of_nonneg_right hc (show 0 ≤ (T:ℝ)^40 by positivity)
  have hn1 : 1 ≤ n := (one_le_pow₀ hu).trans hn
  have hnp : 0 < n := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 < q := (pow_pos (by omega : 0 < T) _).trans_le hq₀
  have hQp : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have hQlo : u^4 ≤ Q := by dsimp [u,Q]; exact_mod_cast hq₀
  have hQhi : Q ≤ u^116 := by dsimp [u,Q]; exact_mod_cast hq₁
  have hD : ∀ m ∈ Icc 1 ((2*N)*(2*N)), m.divisors.card ≤ D := by
    intro m hm
    obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
    exact hmajor T m (by omega) (hm₁.trans (scaled_cap T c hc₁))
  have hquant := cube_prefix_weyl_explicit N q hq a α hcop hclose D hD
  have hharm : (harmonic q : ℝ) ≤ 117*u := harmonic_le_linear_scale T q hT hq hq₁
  have hblocks : (((((2*N)*(2*N))/q+1 : ℕ)) : ℝ) ≤ 4*n^2/Q+1 := by
    have hm := Nat.div_mul_le_self ((2*N)*(2*N)) q
    have hm' : (((2*N)*(2*N))/q : ℕ)*(q : ℝ) ≤ 4*n^2 := by
      dsimp [n]
      exact_mod_cast (show (((2*N)*(2*N))/q)*q ≤ 4*N^2 by grind)
    rw [Nat.cast_add, Nat.cast_one]
    apply add_le_add_left
    exact (le_div_iff₀ hQp).2 hm'
  have haxis : (8*n+1)*n ≤ 9*n^2 := by nlinarith
  have hout : 4*n+1 ≤ 5*n := by linarith
  have hDcast : (D : ℝ)=C*u := by simp [D,C,u]
  have hblockSize : 8*n+4*Q*(harmonic q : ℝ) ≤ 8*n+468*Q*u := by
    apply add_le_add_right
    calc
      _ ≤ (4*Q)*(117*u) := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = _ := by ring
  have hclean :
    ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖^4 ≤
      5*n*(9*n^2+4*(C*u)*(4*n^2/Q+1)*(8*n+468*Q*u)) := by
    apply hquant.trans
    change (4*n+1)*((8*n+1)*n+4*(D : ℝ)*
      (((((2*N)*(2*N))/q+1 : ℕ) : ℝ)*(8*n+4*Q*(harmonic q : ℝ)))) ≤ _
    rw [hDcast]
    have hharm₀ : (0:ℝ) ≤ (harmonic q : ℝ) := by
      rw [harmonic,Rat.cast_sum]
      positivity
    have hsize₀ : 0 ≤ 8*n+4*Q*(harmonic q : ℝ) := by positivity
    have hp := mul_le_mul hblocks hblockSize hsize₀ (by positivity : 0 ≤ 4*n^2/Q+1)
    have hs := add_le_add haxis
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*(C*u)))
    simpa only [mul_assoc] using mul_le_mul hout hs (by positivity) (by positivity)
  have h₁ : 1/n ≤ 1/u^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact (pow_le_pow_right₀ hu (by decide : 2 ≤ 40)).trans hn
  have h₂ : u/Q ≤ 1/u^2 := by
    apply (div_le_div_iff₀ hQp (by positivity : 0 < u^2)).2
    rw [one_mul, ← pow_succ']
    exact (pow_le_pow_right₀ hu (by decide : 3 ≤ 4)).trans hQlo
  have h₃ : u^2/n ≤ 1/u^2 := by
    apply (div_le_div_iff₀ hnp (by positivity : 0 < u^2)).2
    rw [one_mul, ← pow_add]
    exact (pow_le_pow_right₀ hu (by decide : 4 ≤ 40)).trans hn
  have h₄ : u/n^2 ≤ 1/u^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < n^2) (by positivity : 0 < u^2)).2
    rw [one_mul, ← pow_succ']
    exact ((pow_le_pow_right₀ hu (by decide : 3 ≤ 40)).trans hn).trans (by nlinarith)
  have h₅ : Q*u^2/n^3 ≤ 1/u^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < n^3) (by positivity : 0 < u^2)).2
    rw [one_mul, mul_assoc, ← pow_add]
    calc
      _ ≤ u^116*u^4 := mul_le_mul_of_nonneg_right hQhi (by positivity)
      _ = (u^40)^3 := by rw [← pow_add, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hn 3
  change ‖∑ j ∈ range N, e (α*(j : ℝ)^3)‖^4 ≤ ((45+47600*C)/u^2)*n^4
  calc
    _ ≤ _ := hclean
    _ = (45*(1/n)+640*C*(u/Q)+37440*C*(u^2/n)+160*C*(u/n^2)+
          9360*C*(Q*u^2/n^3))*n^4 := by
      field_simp [ne_of_gt hQp,ne_of_gt hnp]
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have a₁ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 45 by norm_num)
      have a₂ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 640*C by positivity)
      have a₃ := mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 37440*C by positivity)
      have a₄ := mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 160*C by positivity)
      have a₅ := mul_le_mul_of_nonneg_left h₅ (show (0:ℝ) ≤ 9360*C by positivity)
      calc
        _ ≤ 45*(1/u^2)+640*C*(1/u^2)+37440*C*(1/u^2)+160*C*(1/u^2)+
            9360*C*(1/u^2) := by linarith
        _ = _ := by ring

end CubeFourierCofinalMinorArc

end CubeFlatUnit84

/- local dependency: CubeFourierDirichletArithmetic -/
section CubeFlatUnit85

/-! Exact cofinal Dirichlet arithmetic for N=T^40 and approximating 6α. -/
namespace CubeFourierDirichletArithmetic

theorem cofinal_dirichlet_choice (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ T^116 ∧ IsCoprime (q : ℤ) a ∧
      |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(((T : ℝ)^116+1)*(q : ℝ)) ∧
      |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 := by
  have hTp : 0 < T := by omega
  obtain ⟨z,hclose,hcap⟩ := Real.exists_rat_abs_sub_le_and_den_le (6*α)
    (pow_pos hTp 116)
  have hr : 0 < z.den := z.den_pos
  have hcop : IsCoprime (z.den : ℤ) z.num :=
    (Int.isCoprime_iff_nat_coprime.mpr z.reduced).symm
  have hnear : |6*α-(z.num : ℝ)/(z.den : ℝ)| ≤
      1/(((T : ℝ)^116+1)*(z.den : ℝ)) := by
    simpa only [Rat.cast_def,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using hclose
  refine ⟨z.num,z.den,hr,hcap,hcop,hnear,hnear.trans ?_⟩
  have hcap' : (z.den : ℝ) ≤ (T : ℝ)^116 := by exact_mod_cast hcap
  have hzp : (0:ℝ) < z.den := by exact_mod_cast hr
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hzp.le

theorem cofinal_major_rescaled_radius (T q : ℕ) (hT : 1 ≤ T) (hq : 0 < q)
    (a : ℤ) (α : ℝ)
    (hnear : |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(((T : ℝ)^116+1)*(q : ℝ))) :
    (T : ℝ)^120*|α-(a : ℝ)/(6*(q : ℝ))| ≤ (T : ℝ)^4/(6*(q : ℝ)) := by
  have hTp_N : 0 < T := by omega
  have hTp : (0:ℝ) < T := by exact_mod_cast hTp_N
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hs : α-(a : ℝ)/(6*(q : ℝ)) = (6*α-(a : ℝ)/(q : ℝ))/6 := by ring
  have hcap : 1/(((T : ℝ)^116+1)*(q : ℝ)) ≤ 1/((T : ℝ)^116*(q : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hqp.le
  rw [hs, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  calc
    _ ≤ (T : ℝ)^120*(1/((T : ℝ)^116*(q : ℝ))/6) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hnear.trans hcap) (by norm_num)) (by positivity)
    _ = _ := by
      rw [show (T : ℝ)^120 = (T : ℝ)^116*(T : ℝ)^4 by rw [← pow_add]]
      field_simp
      <;> ring

/-- For the unreduced rational alpha-center a/(6q), the normalized
    progression error is of order T^-36 uniformly over q≤T⁴. -/
theorem cofinal_major_progression_error (T q : ℕ) (hT : 1 ≤ T) (hq : 0 < q)
    (hsmall : q ≤ T^4) (a : ℤ) (α : ℝ)
    (hnear : |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(((T : ℝ)^116+1)*(q : ℝ))) :
    (6*(q : ℝ))/(T : ℝ)^40 *
      (1+(T : ℝ)^120*|α-(a : ℝ)/(6*(q : ℝ))|) ≤ 7/(T : ℝ)^36 := by
  have hTp_N : 0 < T := by omega
  have hTp : (0:ℝ) < T := by exact_mod_cast hTp_N
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hqT : (q : ℝ) ≤ (T : ℝ)^4 := by exact_mod_cast hsmall
  calc
    _ ≤ (6*(q : ℝ))/(T : ℝ)^40 * (1+(T : ℝ)^4/(6*(q : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (cofinal_major_rescaled_radius T q hT hq a α hnear) _)
        (by positivity)
    _ = (6*(q : ℝ)+(T : ℝ)^4)/(T : ℝ)^40 := by field_simp <;> ring
    _ ≤ (7*(T : ℝ)^4)/(T : ℝ)^40 := by
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [show (T : ℝ)^40 = (T : ℝ)^36*(T : ℝ)^4 by rw [← pow_add]]
      field_simp

end CubeFourierDirichletArithmetic

end CubeFlatUnit85

/- local dependency: CubeFourierMinorArcDecay -/
section CubeFlatUnit86

/-! Uniform decay on cofinal cubic minor arcs, including passage from
    prefixes to the interval [N,2N). -/
namespace CubeFourierMinorArcDecay

open Finset CubeFourierLinear CubeFourierCofinalMinorArc
  CubeFourierDirichletArithmetic
open scoped BigOperators

noncomputable def intervalAmplitude (N : ℕ) (α : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j ∈ range N, e (α*((N+j : ℕ) : ℝ)^3)

theorem cofinal_minor_interval_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ q : ℕ, ∀ a : ℤ, ∀ α : ℝ,
      T^4 ≤ q → q ≤ T^116 → IsCoprime (q : ℤ) a →
      |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 →
      ‖intervalAmplitude (T^40) α‖ < ε := by
  obtain ⟨A,hA,hmajor⟩ := exists_divisor_linear_in_powers 80 (by decide)
  let B : ℝ := 45+47600*(A : ℝ)
  let δ : ℝ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T₀,hT₀⟩ := exists_nat_gt (max 1 (B/δ^4))
  have hT₀r : (1 : ℝ) < T₀ := (le_max_left _ _).trans_lt hT₀
  have hT₀n : 1 ≤ T₀ := by exact_mod_cast hT₀r.le
  refine ⟨T₀,hT₀n,?_⟩
  intro T hT q a α hq₀ hq₁ hcop hclose
  have hT₁ : 1 ≤ T := hT₀n.trans hT
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast hT₁
  have hTpos : (0:ℝ) < T := by linarith
  have hTcmp : B/δ^4 < (T:ℝ) :=
    ((le_max_right _ _).trans_lt hT₀).trans_le (by exact_mod_cast hT)
  have hsmall : B/(T:ℝ)^2 < δ^4 := by
    apply (div_lt_iff₀ (by positivity)).2
    have ha := (div_lt_iff₀ (pow_pos hδ 4)).1 hTcmp
    have hb : (T:ℝ) ≤ (T:ℝ)^2 := by nlinarith
    exact ha.trans_le (mul_le_mul_of_nonneg_right hb (by positivity))
      |>.trans_eq (by ring)
  let f (j : ℕ) : ℂ := e (α*(j : ℝ)^3)
  let N := T^40
  have hN : 0 < N := pow_pos (by omega : 0 < T) _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hprefix (c : ℕ) (hc₀ : 1 ≤ c) (hc₁ : c ≤ 2) :
      ‖∑ j ∈ range (c*N), f j‖ < δ*((c*N : ℕ) : ℝ) := by
    have hb := cofinal_cubic_prefix_fourth_le A T c q hA hmajor hT₁ hc₀ hc₁ hq₀ hq₁ a α hcop hclose
    change ‖∑ j ∈ range (c*N), f j‖^4 ≤ (B/(T:ℝ)^2)*((c*N:ℕ):ℝ)^4 at hb
    have hNc : (0:ℝ) < ((c*N:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < c) hN
    have hp : ‖∑ j ∈ range (c*N), f j‖^4 < (δ*((c*N : ℕ) : ℝ))^4 := by
      rw [mul_pow]
      exact hb.trans_lt (mul_lt_mul_of_pos_right hsmall (by positivity))
    by_contra! hr
    exact (not_lt.mpr (pow_le_pow_left₀ (by positivity) hr 4)) hp
  have hsplit : (∑ j ∈ range N,f (N+j)) =
      (∑ j ∈ range (2*N),f j)-(∑ j ∈ range N,f j) := by
    rw [two_mul, sum_range_add, add_sub_cancel_left]
  change ‖intervalAmplitude N α‖ < ε
  unfold intervalAmplitude
  change ‖(N : ℂ)⁻¹ * ∑ j ∈ range N, f (N+j)‖ < ε
  rw [hsplit,norm_mul,norm_inv,Complex.norm_natCast]
  have h₂ : ‖∑ j ∈ range (2*N),f j‖ < δ*(2*(N:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hprefix 2 (by decide) (by decide)
  have h₁ : ‖∑ j ∈ range N,f j‖ < δ*(N:ℝ) := by
    simpa only [one_mul] using hprefix 1 (by decide) (by decide)
  have hdifference : ‖(∑ j ∈ range (2*N),f j)-(∑ j ∈ range N,f j)‖ < 3*δ*(N:ℝ) :=
    (norm_sub_le _ _).trans_lt ((add_lt_add h₂ h₁).trans_eq (by ring))
  calc
    _ < (N:ℝ)⁻¹*(3*δ*(N:ℝ)) := mul_lt_mul_of_pos_left hdifference (inv_pos.mpr hNr)
    _ = 3*δ := by field_simp
    _ < _ := by dsimp [δ]; linarith

theorem cofinal_amplitude_dichotomy (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ α : ℝ,
      ‖intervalAmplitude (T^40) α‖ < ε ∨
      ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q < T^4 ∧ IsCoprime (q : ℤ) a ∧
        |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(((T : ℝ)^116+1)*(q : ℝ)) := by
  obtain ⟨T₀,h₀,hminor⟩ := cofinal_minor_interval_uniform_small ε hε
  refine ⟨T₀,h₀,?_⟩
  intro T hT α
  obtain ⟨a,q,hq₀,hq₁,hcop,hnear,hclose⟩ := cofinal_dirichlet_choice T (h₀.trans hT) α
  by_cases hq : T^4 ≤ q
  · exact Or.inl (hminor T hT q a α hq hq₁ hcop hclose)
  · exact Or.inr ⟨a,q,hq₀,by omega,hcop,hnear⟩

end CubeFourierMinorArcDecay

end CubeFlatUnit86

/- local dependency: CubeFourierRawArcs -/
section CubeFlatUnit87

/-! Uniform spectral localization of the normalized cube interval mass. -/
namespace CubeFourierRawArcs

open CubeFourierLinear CubeFourierMinorArcDecay CubeFourierMajorArcEstimate
  CubeFourierRiemannGrid CubeFourierProfileDensity CubeFourierGaussBound
  CubeFourierGaussDecay CubeFourierDirichletArithmetic Filter Topology MeasureTheory

open scoped BigOperators Interval

theorem norm_profile_le_one (b : ℝ) : ‖profile b‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1:ℝ)) (b := (2:ℝ)) (C := (1:ℝ)) (f := fun x => e (b*x^3))
    (fun x hx => le_of_eq (norm_e _))
  norm_num [profile] at *
  exact h

theorem norm_gauss_le_one (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ‖completeGauss q a‖ ≤ 1 := rationalFactor_norm_le_one q hq a

theorem profile_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, B < |b| → ‖profile b‖ < ε := by
  have h := (Metric.tendsto_nhds.mp profile_tendsto_cocompact_zero) ε hε
  rw [Filter.Eventually, mem_cocompact] at h
  obtain ⟨K,hK,hsub⟩ := h
  obtain ⟨B,hB⟩ := (isBounded_iff_forall_norm_le.mp hK.isBounded)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro b hb
  have hbK : b ∈ Kᶜ := by
    intro hin
    have hh := hB b hin
    rw [Real.norm_eq_abs] at hh
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hb)) hh
  have hx := hsub hbK
  simpa only [Set.mem_setOf_eq, dist_zero_right] using hx

theorem rational_center (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ∃ d : ℕ, ∃ c : ℤ, 0 < d ∧ d ≤ q ∧ IsCoprime (d : ℤ) c ∧
      (a : ℝ)/(q : ℝ) = (c : ℝ)/(d : ℝ) := by
  let z := Rat.divInt a q
  have hdiv : z.den ∣ q := by
    dsimp [z]
    exact_mod_cast Rat.den_dvd a (q : ℤ)
  have hcop : IsCoprime (z.den : ℤ) z.num :=
    (Int.isCoprime_iff_nat_coprime.mpr z.reduced).symm
  refine ⟨z.den,z.num,z.den_pos,Nat.le_of_dvd hq hdiv,hcop,?_⟩
  rw [← Rat.cast_def z]
  dsimp [z]
  rw [Rat.cast_divInt]
  push_cast
  rfl

theorem local_arc_error (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (a : ℤ) (α : ℝ) :
    ‖intervalAmplitude N α - completeGauss d a *
      profile ((N : ℝ)^3*(α-(a : ℝ)/(d : ℝ)))‖ ≤
      2*(1+24*Real.pi*|((N : ℝ)^3*(α-(a : ℝ)/(d : ℝ)))|)*((d : ℝ)/(N : ℝ)) := by
  let b : ℝ := (N : ℝ)^3*(α-(a : ℝ)/(d : ℝ))
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have h := major_arc_rescaled_error N d hN hd a b
  have he : ((a : ℝ)/(d : ℝ)+b/(N : ℝ)^3) = α := by
    dsimp [b]
    rw [mul_comm ((N : ℝ)^3),mul_div_assoc,div_self (pow_ne_zero _ hNp.ne'),mul_one]
    ring
  rw [he] at h
  exact h

theorem major_arc_cofinal_approximate (T q : ℕ) (hT : 1 ≤ T) (hq : 0 < q)
    (hsmall : q ≤ T^4) (a : ℤ) (α : ℝ)
    (hnear : |6*α-(a : ℝ)/(q : ℝ)| ≤ 1/(((T : ℝ)^116+1)*(q : ℝ))) :
    ∃ d : ℕ, ∃ c : ℤ, 0 < d ∧ IsCoprime (d : ℤ) c ∧
      ‖intervalAmplitude (T^40) α - completeGauss d c *
        profile ((T : ℝ)^120*(α-(c : ℝ)/(d : ℝ)))‖ ≤
      (14*(1+24*Real.pi))/(T : ℝ)^36 := by
  have hTp : 0 < T := hT
  have hT' : (0:ℝ)<T := by exact_mod_cast hTp
  have hN : 0 < T^40 := pow_pos hTp _
  obtain ⟨d,c,hd,hdq,hc,he⟩ := rational_center (6*q) (by positivity) a
  have he' : (c : ℝ)/(d : ℝ) = (a : ℝ)/(6*(q : ℝ)) := by
    rw [← he]
    push_cast
    rfl
  refine ⟨d,c,hd,hc,?_⟩
  have hlocal := local_arc_error (T^40) d hN hd c α
  push_cast at hlocal
  rw [← pow_mul] at hlocal
  norm_num only [show (40:ℕ)*3=120 by decide] at hlocal
  apply hlocal.trans
  have h := cofinal_major_progression_error T q hT hq hsmall a α hnear
  rw [← he'] at h
  rw [← abs_of_pos (pow_pos hT' 120), ← abs_mul] at h
  let u : ℝ := |(T : ℝ)^120 * (α-(c : ℝ)/(d : ℝ))|
  have hu : 0 ≤ u := abs_nonneg _
  have hπ : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
  have hd' : (d : ℝ) ≤ 6*(q : ℝ) := by exact_mod_cast hdq
  have hle₁ : 2*(1+24*Real.pi*u) ≤ (2*(1+24*Real.pi))*(1+u) := by nlinarith
  have hle₂ : (d : ℝ)/(T : ℝ)^40 ≤ (6*(q : ℝ))/(T : ℝ)^40 :=
    div_le_div_of_nonneg_right hd' (by positivity)
  change 2*(1+24*Real.pi*u)*((d:ℝ)/(T:ℝ)^40) ≤ _
  calc
    _ ≤ (2*(1+24*Real.pi))*(1+u)*((6*(q : ℝ))/(T : ℝ)^40) :=
      mul_le_mul hle₁ hle₂ (by positivity) (by positivity)
    _ = (2*(1+24*Real.pi))*((6*(q : ℝ))/(T : ℝ)^40*(1+u)) := by ring
    _ ≤ (2*(1+24*Real.pi))*(7/(T : ℝ)^36) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem positive_power_uniform_small (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, C/(T : ℝ)^p < ε := by
  obtain ⟨T₀,hT⟩ := exists_nat_gt (max 1 (C/ε))
  have hTn : 1 ≤ T₀ := by exact_mod_cast ((le_max_left (1:ℝ) _).trans_lt hT).le
  refine ⟨T₀,hTn,?_⟩
  intro T hT'
  have hTr : (T₀ : ℝ) ≤ T := by exact_mod_cast hT'
  have hT₁ : (1:ℝ) ≤ T := ((le_max_left _ _).trans_lt hT).le.trans hTr
  have hTpow : (T : ℝ) ≤ (T : ℝ)^p := by
    simpa only [pow_one] using (pow_le_pow_right₀ hT₁ hp)
  have hC' : C/ε < (T : ℝ)^p := ((le_max_right _ _).trans_lt hT).trans_le (hTr.trans hTpow)
  have hp' : (0:ℝ) < (T : ℝ)^p := by positivity
  apply (div_lt_iff₀ hp').mpr
  simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp hC'

theorem raw_amplitude_outside_small (δ : ℝ) (hδ : 0 < δ) (D : ℕ) (B : ℝ)
    (hD : ∀ d > D, ∀ a : ℤ, IsCoprime (d : ℤ) a → ‖completeGauss d a‖ < δ)
    (hB : ∀ b : ℝ, B < |b| → ‖profile b‖ < δ) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ α : ℝ,
      (¬ ∃ d : ℕ, ∃ a : ℤ, 0 < d ∧ d ≤ D ∧ IsCoprime (d : ℤ) a ∧
        |(T : ℝ)^120*(α-(a : ℝ)/(d : ℝ))| ≤ B) →
      ‖intervalAmplitude (T^40) α‖ < 2*δ := by
  obtain ⟨S,hS,hm⟩ := cofinal_amplitude_dichotomy δ hδ
  obtain ⟨U,hU,hu⟩ := positive_power_uniform_small (14*(1+24*Real.pi)) δ (by positivity) hδ 36 (by decide)
  refine ⟨max S U,hS.trans (le_max_left _ _),?_⟩
  intro T hT α hout
  have hsT : S ≤ T := (le_max_left _ _).trans hT
  have huT : U ≤ T := (le_max_right _ _).trans hT
  rcases hm T hsT α with h|⟨a,q,hq,hqT,_,hnear⟩
  · linarith
  obtain ⟨d,c,hd,hcop,herr⟩ := major_arc_cofinal_approximate T q (hS.trans hsT)
    hq hqT.le a α hnear
  let b : ℝ := (T : ℝ)^120*(α-(c : ℝ)/(d : ℝ))
  have hprod : ‖completeGauss d c * profile b‖ < δ := by
    rw [norm_mul]
    by_cases hD' : D < d
    · refine lt_of_le_of_lt ?_ (hD d hD' c hcop)
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (norm_profile_le_one b) (norm_nonneg (completeGauss d c)))
    · have hb : B < |b| := lt_of_not_ge (fun h => hout ⟨d,c,hd,by omega,hcop,h⟩)
      refine lt_of_le_of_lt ?_ (hB b hb)
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (norm_gauss_le_one d hd c) (norm_nonneg (profile b)))
  have htri := norm_add_le
    (intervalAmplitude (T^40) α-completeGauss d c * profile b) (completeGauss d c * profile b)
  rw [sub_add_cancel] at htri
  change ‖intervalAmplitude (T^40) α - completeGauss d c * profile b‖ ≤ _ at herr
  linarith [hu T huT]

end CubeFourierRawArcs

end CubeFlatUnit87

/- local dependency: CubeFourierUniformModel -/
section CubeFlatUnit88

/-! Uniform sup-norm approximation of a positive-cube interval by
    a periodic nonnegative lattice density, along N = T^40. -/
namespace CubeFourierUniformModel

open CubeFourierLinear CubeFourierNearestHarmonic CubeFourierArcGeometry
  CubeFourierModelProfile CubeFourierModelArcs CubeFourierRootMultiplicity
  CubeFourierHarmonicReduction CubeFourierGaussBound CubeFourierGaussDecay
  CubeFourierRiemannGrid CubeFourierMinorArcDecay CubeFourierRawArcs

theorem model_on_arc_error (Q : ℕ) [NeZero Q] (M : ℕ) (hM : 0 < M)
    (D : ℕ) (B δ : ℝ) (hB : 0 ≤ B)
    (hmesh : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ Q)
    (hscale : 2*(Q : ℝ)*B < M)
    (happrox : ∀ b : ℝ, |b| ≤ B → ‖sampledProfile M (b/(M : ℝ))-profile b‖ < δ)
    (α : ℝ) (d : ℕ) (hd : 0 < d) (hD : d ≤ D) (a : ℤ)
    (hbeta : |(M : ℝ)*(α-(a : ℝ)/(d : ℝ))| ≤ B) :
    ‖modelAmplitude Q M α -
      completeGauss d a * profile ((M : ℝ)*(α-(a : ℝ)/(d : ℝ)))‖ <
      (Q : ℝ)^2/(3*(M : ℝ))+δ := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  let x : ℝ := α-(a : ℝ)/(d : ℝ)
  let b : ℝ := (M : ℝ)*x
  have hdiv := hmesh d hd hD
  obtain ⟨k,hk⟩ := mesh_representative hQ hd hdiv a
  have hstrict : |x| < 1/(2*(Q : ℝ)) := by
    have hx : (M : ℝ)*|x| ≤ B := by
      change |(M : ℝ)*x| ≤ B at hbeta
      rwa [abs_mul,abs_of_pos hMp] at hbeta
    refine ((le_div_iff₀ hMp).mpr (by linarith : |x| * (M : ℝ) ≤ B)).trans_lt ?_
    exact (div_lt_div_iff₀ hMp (by positivity)).mpr (by nlinarith : B*(2*(Q : ℝ)) < 1*(M : ℝ))
  have hkn : nearestIndex Q α = k := by
    apply nearestIndex_eq_of_strict hQ
    simpa only [← hk,x] using hstrict
  have hn := model_nearest_error Q M hM α
  rw [hkn, completeFactor_neg_reduced Q d hd k a hdiv hk.symm, ←hk] at hn
  have hs : b/(M : ℝ) = x := by dsimp [b]; field_simp
  have ha := happrox b hbeta
  rw [hs] at ha
  have hprod :
      ‖completeGauss d a * sampledProfile M x - completeGauss d a * profile b‖ < δ := by
    rw [← mul_sub,norm_mul]
    refine lt_of_le_of_lt ?_ ha
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (norm_gauss_le_one d hd a) (norm_nonneg (sampledProfile M x-profile b)))
  have he : modelAmplitude Q M α - completeGauss d a * profile b =
      (modelAmplitude Q M α-completeGauss d a * sampledProfile M x) +
      (completeGauss d a * sampledProfile M x-completeGauss d a * profile b) := by ring
  change ‖_ - completeGauss d a * profile b‖ < _
  rw [he]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hn hprod)

theorem model_outside_small (Q : ℕ) [NeZero Q] (M : ℕ) (hM : 0 < M)
    (D : ℕ) (B δ : ℝ) (hδ : 0 < δ) (hB : 1/(6*δ) ≤ B)
    (hD : ∀ d > D, ∀ a : ℤ, IsCoprime (d : ℤ) a → ‖completeGauss d a‖ < δ/3)
    (α : ℝ)
    (hout : ¬ ∃ d : ℕ, ∃ a : ℤ, 0 < d ∧ d ≤ D ∧ IsCoprime (d : ℤ) a ∧
        |(M : ℝ)*(α-(a : ℝ)/(d : ℝ))| ≤ B) :
    ‖modelAmplitude Q M α‖ ≤ (Q : ℝ)^2/(3*(M : ℝ))+δ := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  let k := nearestIndex Q α
  let x : ℝ := α-(k : ℝ)/(Q : ℝ)
  obtain ⟨d,a,hd,_,hc,hcenter,hcoef⟩ := harmonic_denominator Q k
  have hnearest := model_nearest_error Q M hM α
  change ‖modelAmplitude Q M α - completeFactor Q (-(k : ZMod Q))*sampledProfile M x‖ ≤ _
    at hnearest
  rw [hcoef] at hnearest
  have hxhalf : |x| ≤ 1/2 := by
    refine (nearest_index_close Q hQ α).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hprod : ‖completeGauss d a * sampledProfile M x‖ ≤ δ := by
    rw [norm_mul]
    by_cases hD' : D < d
    · calc
        _ ≤ (δ/3)*3 := mul_le_mul (hD d hD' a hc).le
          (norm_sampledProfile_le_three M hM x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hlarge : B < |(M : ℝ)*x| := by
        apply lt_of_not_ge
        intro h
        apply hout
        refine ⟨d,a,hd,by omega,hc,?_⟩
        simpa only [← hcenter,x] using h
      have hden : 0 < 6*δ := by positivity
      have hxB : 1/(6*δ) < (M : ℝ)*|x| := by
        rw [abs_mul,abs_of_pos hMp] at hlarge
        exact hB.trans_lt hlarge
      have hxP : (0:ℝ) < |x| := by
        by_contra! h0
        have hx0 : |x| = 0 := le_antisymm h0 (abs_nonneg _)
        rw [hx0,mul_zero] at hxB
        exact (not_lt_of_ge (by positivity : (0:ℝ) ≤ 1/(6*δ))) hxB
      have hAb := sampledProfile_weighted_off_arc M hM x
      rw [circleDist_eq_abs_of_half hxhalf] at hAb
      have hsample : ‖sampledProfile M x‖ ≤ δ := by
        have hδx : 1/(6*(M : ℝ)) ≤ δ*|x| := by
          apply (div_le_iff₀ (by positivity : (0:ℝ)<6*(M:ℝ))).mpr
          have hh := (div_lt_iff₀ hden).mp hxB
          nlinarith
        by_contra! hn
        exact (not_lt_of_ge (hAb.trans hδx)) (mul_lt_mul_of_pos_right hn hxP)
      simpa only [one_mul] using mul_le_mul (norm_gauss_le_one d hd a)
        hsample (norm_nonneg _) zero_le_one
  have htri := norm_add_le
    (modelAmplitude Q M α-completeGauss d a*sampledProfile M x)
    (completeGauss d a*sampledProfile M x)
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hnearest hprod)

theorem uniform_positive_model (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∃ hQ : NeZero Q, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ α : ℝ,
      ‖intervalAmplitude (T^40) α - @modelAmplitude Q hQ (T^120) α‖ < ε := by
  let δ : ℝ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D,hD⟩ := complete_gauss_uniform_small (δ/3) (by positivity)
  obtain ⟨B₀,hB₀,hBdecay⟩ := profile_uniform_small δ hδ
  let B := max B₀ (1/(6*δ))
  have hB : 0 ≤ B := (show 0 ≤ B₀ by linarith).trans (le_max_left _ _)
  have hB' : 1/(6*δ) ≤ B := le_max_right _ _
  have hD' (d : ℕ) (hd : D < d) (a : ℤ) (hc : IsCoprime (d : ℤ) a) :
      ‖completeGauss d a‖ < δ := (hD d hd.le a hc).trans (by linarith)
  have hBdecay' (b : ℝ) (hb : B < |b|) : ‖profile b‖ < δ :=
    hBdecay b ((le_max_left _ _).trans_lt hb)
  obtain ⟨Q,hQ,hmesh⟩ := fixed_mesh_exists D
  letI hQi : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨S,hS,hrawOutside⟩ := raw_amplitude_outside_small δ hδ D B hD' hBdecay'
  obtain ⟨P,hP,hprof⟩ := sampledProfile_uniform_rescaled B δ hδ
  obtain ⟨U,hU,hmodelErr⟩ := positive_power_uniform_small ((Q : ℝ)^2/3) δ
    (by positivity) hδ 120 (by decide)
  obtain ⟨V,hV,hrawErr⟩ := positive_power_uniform_small
    (2*(1+24*Real.pi*B)*(D : ℝ)) δ (by positivity) hδ 40 (by decide)
  obtain ⟨W,hW⟩ := exists_nat_gt (2*(Q : ℝ)*B)
  let T₀ := max 1 (max S (max P (max U (max V W))))
  refine ⟨Q,hQi,T₀,le_max_left _ _,?_⟩
  intro T hT α
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans hT
  have hTS : S ≤ T := by
    exact (le_max_left S _).trans ((le_max_right 1 _).trans hT)
  have hTP : P ≤ T := by
    have h : P ≤ T₀ := by dsimp [T₀]; simp
    exact h.trans hT
  have hTU : U ≤ T := by
    have h : U ≤ T₀ := by dsimp [T₀]; simp
    exact h.trans hT
  have hTV : V ≤ T := by
    have h : V ≤ T₀ := by dsimp [T₀]; simp
    exact h.trans hT
  have hTW : W ≤ T := by
    have h : W ≤ T₀ := by dsimp [T₀]; simp
    exact h.trans hT
  have hTpow (p : ℕ) (hp : 1 ≤ p) : T ≤ T^p := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hT₁ hp)
  have hN : 0 < T^40 := pow_pos hT₁ _
  have hM : 0 < T^120 := pow_pos hT₁ _
  have hscale : 2*(Q : ℝ)*B < (T^120 : ℕ) := hW.trans_le (by exact_mod_cast hTW.trans (hTpow 120 (by decide)))
  have hpRes := hprof (T^120) (hTP.trans (hTpow 120 (by decide)))
  have hErr : (Q : ℝ)^2/(3*((T^120 : ℕ):ℝ)) < δ := by
    push_cast
    rw [← div_div]
    exact hmodelErr T hTU
  by_cases hon : ∃ d : ℕ, ∃ a : ℤ, 0 < d ∧ d ≤ D ∧ IsCoprime (d : ℤ) a ∧
        |(T : ℝ)^120*(α-(a : ℝ)/(d : ℝ))| ≤ B
  · obtain ⟨d,a,hd,hdD,hcop,hbeta⟩ := hon
    let b := (T : ℝ)^120*(α-(a : ℝ)/(d : ℝ))
    have hRaw : ‖intervalAmplitude (T^40) α - completeGauss d a*profile b‖ < δ := by
      have h := local_arc_error (T^40) d hN hd a α
      push_cast at h
      rw [← pow_mul] at h
      norm_num only [show (40:ℕ)*3=120 by decide] at h
      refine h.trans_lt ?_
      refine lt_of_le_of_lt ?_ (hrawErr T hTV)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hd' : (d : ℝ) ≤ D := by exact_mod_cast hdD
      exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hbeta (show 0 ≤ Real.pi by positivity)])
        hd' (by positivity) (by positivity)
    have hb' : |((T^120 : ℕ):ℝ)*(α-(a : ℝ)/(d : ℝ))| ≤ B := by exact_mod_cast hbeta
    have hMod := model_on_arc_error Q (T^120) hM D B δ hB hmesh hscale hpRes α d hd hdD a hb'
    push_cast at hMod
    have hrev : ‖completeGauss d a*profile b - modelAmplitude Q (T^120) α‖ < 2*δ := by
      rw [norm_sub_rev]
      change ‖modelAmplitude Q (T^120) α - completeGauss d a * profile b‖ < _
      exact hMod.trans (by push_cast at hErr; linarith)
    have htri := norm_add_le (intervalAmplitude (T^40) α - completeGauss d a*profile b)
        (completeGauss d a*profile b - modelAmplitude Q (T^120) α)
    rw [sub_add_sub_cancel] at htri
    dsimp [δ] at hRaw hrev
    linarith
  · have ho : ¬ ∃ d : ℕ, ∃ a : ℤ, 0 < d ∧ d ≤ D ∧ IsCoprime (d : ℤ) a ∧
        |((T^120 : ℕ):ℝ)*(α-(a : ℝ)/(d : ℝ))| ≤ B := by push_cast; exact hon
    have hRaw := hrawOutside T hTS α hon
    have hMod := model_outside_small Q (T^120) hM D B δ hδ hB'
      (fun d hd a hc => hD d hd.le a hc) α ho
    have ht := norm_sub_le (intervalAmplitude (T^40) α) (modelAmplitude Q (T^120) α)
    dsimp [δ] at hRaw hMod hErr
    linarith

end CubeFourierUniformModel

end CubeFlatUnit88

/- local dependency: CubeFourierWalkKernels -/
section CubeFlatUnit89

/-! Exact cyclic pushforwards of the actual cube mass and the model. -/
namespace CubeFourierWalkKernels

open Finset CubeFourierCyclicPush CubeFourierLinear CubeFourierModelKernel
  CubeFourierModelArcs CubeFourierModelProfile CubeFourierRootMultiplicity
  CubeFourierNoWrap CubeFourierMinorArcDecay CubeFourierProfileDensity
open scoped BigOperators

variable (L : ℕ) [NeZero L]

noncomputable def rawKernel (N : ℕ) (x : ZMod L) : ℂ :=
  push (range N) (fun j => (((N+j)^3 : ℕ) : ZMod L))
    (fun _ => (N : ℂ)⁻¹) x

noncomputable def modelKernel (Q : ℕ) [NeZero Q] (M : ℕ) (x : ZMod L) : ℂ :=
  push (range (7*M)) (fun j => ((M+j : ℕ) : ZMod L))
    (fun j => (M : ℂ)⁻¹ * rootComplex Q ((M+j : ℕ) : ZMod Q) *
      (density (samplePoint M j) : ℂ)) x

theorem dft_rawKernel (N : ℕ) (k : ZMod L) :
    ZMod.dft (rawKernel L N) k = intervalAmplitude N (-(k.val : ℝ)/(L : ℝ)) := by
  unfold rawKernel intervalAmplitude
  simp only [← Int.cast_natCast (R := ZMod L)]
  rw [dft_push_int_lift, mul_sum]
  push_cast
  rfl

theorem dft_modelKernel (Q : ℕ) [NeZero Q] (M : ℕ) (k : ZMod L) :
    ZMod.dft (modelKernel L Q M) k = modelAmplitude Q M (-(k.val : ℝ)/(L : ℝ)) := by
  unfold modelKernel modelAmplitude weightedModel
  simp only [← Int.cast_natCast (R := ZMod L)]
  rw [dft_push_int_lift, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

theorem rawKernel_no_integer_cube (N : ℕ) (z : ℤ)
    (hN : 0 < N) (hL : 16*N^3 < L) (hz₁ : (N : ℤ)^3 ≤ z) (hz₂ : z < 8*(N : ℤ)^3)
    (hz : ¬ ∃ j < N, ((N+j : ℕ):ℤ)^3=z) :
    rawKernel L N (z : ZMod L) = 0 := by
  unfold rawKernel push
  refine sum_eq_zero (fun j hj => if_neg ?_)
  intro he
  have hj' : j < N := mem_range.mp hj
  have hN' : (0:ℤ)<N := by exact_mod_cast hN
  have hj₀ : (0:ℤ) ≤ j := by positivity
  have hjN : (j : ℤ) < N := by exact_mod_cast hj'
  have hLo : (N : ℤ)^3 ≤ ((N+j : ℕ):ℤ)^3 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hHi : (((N+j : ℕ):ℤ))^3 < 8*(N : ℤ)^3 := by
    have hp : ((N+j : ℕ):ℤ)^3 < (2*(N : ℤ))^3 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by decide)
      push_cast
      linarith
    nlinarith
  have hL' : 16*(N : ℤ)^3 < (L : ℤ) := by exact_mod_cast hL
  have ee : ((((N+j : ℕ):ℤ)^3 : ℤ) : ZMod L) = (z : ZMod L) := by exact_mod_cast he
  have h := intCast_eq_of_close (by linarith) (by linarith) ee
  exact hz ⟨j,hj',h⟩

theorem modelKernel_integer_value (Q : ℕ) [NeZero Q] (M : ℕ) (hM : 0 < M)
    (hL : 16*M < L) (z : ℤ) (hz₁ : (M : ℤ) ≤ z) (hz₂ : z < 8*(M : ℤ)) :
    modelKernel L Q M (z : ZMod L) =
      ((M : ℂ)⁻¹ * rootComplex Q (z : ZMod Q) * (density ((z : ℝ)/(M : ℝ)) : ℂ)) := by
  let j : ℕ := (z-(M : ℤ)).toNat
  have hjz : ((M+j : ℕ):ℤ) = z := by
    dsimp [j]
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  have hj : j ∈ range (7*M) := by
    apply mem_range.mpr
    have hj' : (j : ℤ) < 7*(M : ℤ) := by
      push_cast at hjz
      linarith
    exact_mod_cast hj'
  have hL' : 16*(M : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have he : ((M+j : ℕ) : ZMod L) = (z : ZMod L) := by
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod L)) hjz
  unfold modelKernel
  rw [← he]
  rw [push_apply_single _ _ _ j hj]
  · have hr : ((M+j : ℕ) : ZMod Q) = (z : ZMod Q) := by
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod Q)) hjz
    rw [hr]
    congr 1
    congr 1
    have hMr : (0:ℝ) < M := by exact_mod_cast hM
    have hjr : (M : ℝ)+(j : ℝ) = z := by exact_mod_cast hjz
    dsimp [samplePoint]
    rw [← hjr,add_div,div_self hMr.ne']
  · intro i hi heq
    have hi' : (i : ℤ) < 7*(M : ℤ) := by exact_mod_cast mem_range.mp hi
    have hj' : (j : ℤ) < 7*(M : ℤ) := by exact_mod_cast mem_range.mp hj
    have hi₀ : (0:ℤ) ≤ i := by positivity
    have hj₀ : (0:ℤ) ≤ j := by positivity
    have hin : (((M+i : ℕ):ℤ) : ZMod L) = (((M+j : ℕ):ℤ) : ZMod L) := by
      exact_mod_cast heq
    have heq' := intCast_eq_of_close (by push_cast; linarith) (by push_cast; linarith) hin
    push_cast at heq'
    omega

end CubeFourierWalkKernels

end CubeFlatUnit89

/- local dependency: CubeFourierCoverage -/
section CubeFlatUnit90

/-! Uniform coverage transfer from positive residue density, independent
    of any route by which the source set obtains its density. -/
namespace CubeFourierCoverage

open Finset CubeFourierCyclicPush CubeFourierFiniteTransfer CubeFourierWalkKernels
  CubeFourierRootMultiplicity CubeFourierProfileDensity CubeFourierNoWrap
  CubeFourierUniformModel CubeFourierModelArcs
open scoped BigOperators

section residue

variable (Q : ℕ) [NeZero Q]

theorem residue_model_sum_lower (U : Finset ℤ) (y : ℤ) (lambda : ℝ)
    (hcount : ∀ r : ZMod Q, lambda ≤ ((U.filter (fun x : ℤ => (x : ZMod Q)=r)).card : ℝ)) :
    lambda*(Q : ℝ) ≤ ∑ x ∈ U, (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ) := by
  classical
  have hf (x : ℤ) : (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ) =
      ∑ r : ZMod Q, if (x : ZMod Q)=(y : ZMod Q)-r^3 then (1:ℝ) else 0 := by
    unfold rootCount
    rw [← sum_filter]
    simp only [sum_const,nsmul_one]
    apply congrArg (fun t : Finset (ZMod Q) => (t.card : ℝ))
    ext r
    simp only [mem_filter,mem_univ,true_and,Int.cast_sub]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hf]
  rw [sum_comm]
  calc
    _ = ∑ r : ZMod Q, lambda := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum (fun r _ => ?_)
      rw [←sum_filter,sum_const,nsmul_one]
      exact hcount ((y : ZMod Q)-r^3)
end residue

noncomputable def cubeCover (U J : Finset ℤ) (N : ℕ) : Finset ℤ := by
  classical
  exact J.filter (fun y => ∃ x ∈ U, ∃ j : ℕ, j < N ∧ ((N+j : ℕ) : ℤ)^3=y-x)

theorem finite_cube_coverage (N Q : ℕ) [NeZero Q] (hN : 0 < N)
    (U J : Finset ℤ) (H : ℕ) (hH : H ≤ N^3)
    (hU : ∀ x ∈ U, -(H : ℤ) ≤ x ∧ x ≤ H)
    (hJ : ∀ y ∈ J, 5*(N : ℤ)^3 ≤ y ∧ y ≤ 6*(N : ℤ)^3)
    (lambda ε : ℝ) (hLambda : 0 ≤ lambda) (hε : 0 ≤ ε)
    (hcount : ∀ r : ZMod Q, lambda ≤ ((U.filter (fun x : ℤ => (x : ZMod Q)=r)).card : ℝ))
    (hfourier : ∀ α : ℝ, ‖CubeFourierMinorArcDecay.intervalAmplitude N α -
      modelAmplitude Q (N^3) α‖ ≤ ε) :
    (((J \ cubeCover U J N).card : ℕ) : ℝ) *
      ((lambda*(Q : ℝ))/(12*(N : ℝ)^3))^2 ≤ ε^2*(U.card : ℝ) := by
  classical
  let M := N^3
  let L := 16*M+1
  letI : NeZero L := ⟨by dsimp [L]; omega⟩
  let b := J \ cubeCover U J N
  let p (x : ℤ) : ZMod L := x
  let u := push U p (fun _ => 1)
  let g := modelKernel L Q M - rawKernel L N
  let f := convolution L u g
  let c : ℝ := lambda*(Q : ℝ)/(12*(M : ℝ))
  have hM : 0 < M := pow_pos hN _
  have hL : 16*M < L := by dsimp [L]; omega
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hLz : (L : ℤ) = 16*(M : ℤ)+1 := by dsimp [L] <;> push_cast
  have hHz : (H : ℤ) ≤ (M : ℤ) := by exact_mod_cast hH
  have hMz : (M : ℤ) = (N : ℤ)^3 := by dsimp [M] <;> push_cast
  have hM' : (0:ℤ) < M := by exact_mod_cast hM
  have hsource : Set.InjOn p (↑U : Set ℤ) := by
    intro x hx y hy he
    obtain ⟨hx₁,hx₂⟩ := hU x hx
    obtain ⟨hy₁,hy₂⟩ := hU y hy
    exact intCast_eq_of_close (by linarith) (by linarith) he
  have htarget : Set.InjOn p (↑b : Set ℤ) := by
    intro x hx y hy he
    have hx' : x ∈ b := hx
    have hy' : y ∈ b := hy
    obtain ⟨hx₁,hx₂⟩ := hJ x (mem_sdiff.mp hx').1
    obtain ⟨hy₁,hy₂⟩ := hJ y (mem_sdiff.mp hy').1
    exact intCast_eq_of_close (by linarith) (by linarith) he
  have hfreq (k : ZMod L) : ‖ZMod.dft g k‖ ≤ ε := by
    have hh : ZMod.dft g k = ZMod.dft (modelKernel L Q M) k - ZMod.dft (rawKernel L N) k := by
      unfold g
      rw [map_sub]
      rfl
    rw [hh,dft_modelKernel,dft_rawKernel,norm_sub_rev]
    exact hfourier _
  have hupper := convolution_l2_bound L u g ε hε hfreq
  rw [show (∑ x : ZMod L, ‖u x‖^2) = U.card from push_one_normsq U p hsource] at hupper
  have hb (y : ℤ) (hy : y ∈ b) : c ≤ ‖f (p y)‖ := by
    have hy' := mem_sdiff.mp hy
    obtain ⟨hy₁,hy₂⟩ := hJ y hy'.1
    have hconv : f (p y) = ∑ x ∈ U, g (p y-p x) := by
      dsimp [f,u]
      rw [convolution_push_left]
      simp only [one_mul]
    rw [hconv]
    have hRaw (x : ℤ) (hx : x ∈ U) : rawKernel L N (p y-p x) = 0 := by
      obtain ⟨hx₁,hx₂⟩ := hU x hx
      have hh : p y-p x = ((y-x : ℤ) : ZMod L) := by simp [p]
      rw [hh]
      refine rawKernel_no_integer_cube L N _ hN hL (by linarith) (by linarith) ?_
      rintro ⟨j,hj,he⟩
      apply hy'.2
      exact mem_filter.mpr ⟨hy'.1,⟨x,hx,j,hj,he⟩⟩
    have hval (x : ℤ) (hx : x ∈ U) :
        g (p y-p x) = Complex.ofReal ((M : ℝ)⁻¹ * (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ) *
          density (((y-x : ℤ) : ℝ)/(M : ℝ))) := by
      obtain ⟨hx₁,hx₂⟩ := hU x hx
      have hh : p y-p x = ((y-x : ℤ) : ZMod L) := by simp [p]
      unfold g
      rw [Pi.sub_apply,hRaw x hx,sub_zero,hh,modelKernel_integer_value L Q M hM hL _ (by linarith) (by linarith)]
      simp only [rootComplex]
      push_cast
      rfl
    have hvalsum : (∑ x ∈ U,g (p y-p x)) =
        Complex.ofReal (∑ x ∈ U, (M : ℝ)⁻¹ * (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ) *
          density (((y-x : ℤ) : ℝ)/(M : ℝ))) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl hval
    rw [hvalsum,Complex.norm_real,Real.norm_eq_abs]
    have hsum_nonneg : 0 ≤ ∑ x ∈ U, (M : ℝ)⁻¹ * (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ) *
        density (((y-x : ℤ) : ℝ)/(M : ℝ)) :=
      sum_nonneg fun x _ => by have := density_pos (((y-x : ℤ) : ℝ)/(M : ℝ)); positivity
    rw [abs_of_nonneg hsum_nonneg]
    have hden (x : ℤ) (hx : x ∈ U) : 1/12 ≤ density (((y-x : ℤ) : ℝ)/(M : ℝ)) := by
      apply density_lower
      apply (div_le_iff₀ hMr).mpr
      have hx' := hU x hx
      have hl : y-x ≤ 8*(M : ℤ) := by linarith
      exact_mod_cast hl
    have hres := residue_model_sum_lower Q U y lambda hcount
    calc
      c = (M : ℝ)⁻¹*(lambda*(Q : ℝ))*(1/12) := by dsimp [c]; ring
      _ ≤ (M : ℝ)⁻¹*(∑ x ∈ U, (rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ))*(1/12) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hres (by positivity)) (by norm_num)
      _ = ∑ x ∈ U, (M : ℝ)⁻¹*(rootCount Q ((y-x : ℤ) : ZMod Q) : ℝ)*(1/12) := by
        rw [mul_sum,sum_mul]
      _ ≤ _ := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hden x hx) (by positivity))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlower : (b.card : ℝ)*c^2 ≤ ∑ x : ZMod L, ‖f x‖^2 := by
    calc
      _ = ∑ y ∈ b, c^2 := by simp [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ b, ‖f (p y)‖^2 := sum_le_sum (fun y hy => pow_le_pow_left₀ hc (hb y hy) 2)
      _ = ∑ x ∈ b.image p, ‖f x‖^2 := by
        symm
        exact sum_image (fun x hx y hy hxy => htarget hx hy hxy)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have h := hlower.trans hupper
  simpa only [b,c,M,Nat.cast_pow] using h

end CubeFourierCoverage

end CubeFlatUnit90

/- local dependency: CubeFourierGapArithmetic -/
section CubeFlatUnit91

/-! Real parameter arithmetic for transferring the Fourier-model gap
    to the strict successor-injection budget. -/
namespace CubeFourierGapArithmetic

theorem small_real_gap
    (δ d Q H M e u : ℝ) (hδ : 0 < δ) (hd : 1 ≤ d) (hQ : 0 < Q)
    (hM : 0 < M) (he : 0 ≤ e) (hHM : M ≤ 64*d*H) (hu : u ≤ M)
    (hcov : e * ((δ*H/Q)*Q/(12*M))^2 ≤ ((δ/(768*d))/(4*d))^2*u) :
    (2*d)*e < M := by
  have hdp : 0 < d := by linarith
  let c : ℝ := δ/(768*d)
  have hc : 0 < c := div_pos hδ (mul_pos (by norm_num) hdp)
  have ha : c ≤ (δ*H/Q)*Q/(12*M) := by
    rw [div_mul_cancel₀ _ hQ.ne']
    dsimp [c]
    apply (div_le_div_iff₀ (by positivity : 0<768*d) (by positivity : 0<12*M)).mpr
    have h := mul_le_mul_of_nonneg_left hHM (show 0 ≤ 12*δ by positivity)
    nlinarith
  have hB : e*c^2 ≤ (c/(4*d))^2*M := by
    calc
      _ ≤ e*((δ*H/Q)*Q/(12*M))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le ha 2) he
      _ ≤ (c/(4*d))^2*u := hcov
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hden : 0 < (4*d)^2 := pow_pos (mul_pos (by norm_num) hdp) _
  have hE : e*(4*d)^2 ≤ M := by
    have h' : e*c^2 ≤ c^2*M/(4*d)^2 := hB.trans_eq (calc
      _ = (c^2/(4*d)^2)*M := congrArg (fun w : ℝ => w*M) (div_pow c (4*d) 2)
      _ = _ := by ring)
    have h'' := (le_div_iff₀ hden).mp h'
    by_contra! hn
    have h := mul_lt_mul_of_pos_right hn (pow_pos hc 2)
    exact (not_lt_of_ge h'') (by nlinarith only [h])
  have h4 : 4*d ≤ (4*d)^2 := le_self_pow₀ (by linarith) (by decide)
  have hcap : 4*d*e ≤ M :=
    (mul_le_mul_of_nonneg_right h4 he).trans (by simpa only [mul_comm e] using hE)
  nlinarith

end CubeFourierGapArithmetic

end CubeFlatUnit91

/- local dependency: CubeRecordStep -/
section CubeFlatUnit92

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

/-- The least positive cubic jump past radius M has controlled overshoot. -/
theorem cube_step_past (M : ℕ) (x : ℤ) (hx : x.natAbs ≤ M) :
    ∃ c : ℕ, 0 < c ∧ (M : ℤ) < x+(c:ℤ)^3 ∧
      x+(c:ℤ)^3 ≤ (M:ℤ)+3*(c:ℤ)^2 ∧ c^3 ≤ 16 * max M 1 := by
  have hlow : -(M:ℤ) ≤ x := by omega
  have hhigh : x ≤ (M:ℤ) := by omega
  let P := fun c : ℕ => (M:ℤ) < x+(c:ℤ)^3
  have hex : ∃ c, P c := by
    let d : ℕ := 2*M+1
    have hd1 : (1:ℤ) ≤ (d:ℤ) := by dsimp [d]; omega
    have hdp : (d:ℤ) ≤ (d:ℤ)^3 := by
      calc
        (d:ℤ) = 1^2 * (d:ℤ) := by ring
        _ ≤ (d:ℤ)^2 * (d:ℤ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd1 2) (by positivity)
        _ = (d:ℤ)^3 := by ring
    refine ⟨d, ?_⟩
    dsimp [P] at *
    change (2*(M:ℤ)+1) ≤ (d:ℤ)^3
      at hdp
    omega
  let c := Nat.find hex
  have hc : (M:ℤ) < x+(c:ℤ)^3 := Nat.find_spec hex
  have hc0 : 0 < c := by
    by_contra! hn
    have he : c=0 := by omega
    simp [he] at hc
    exact (not_lt_of_ge hhigh) hc
  have hsmall : c-1 < c := by omega
  have hp : x+(((c-1:ℕ):ℤ))^3 ≤ (M:ℤ) :=
    le_of_not_gt (Nat.find_min hex hsmall)
  have hprev : (((c-1:ℕ):ℤ)) = (c:ℤ)-1 := by omega
  have hovershoot : x+(c:ℤ)^3 ≤ (M:ℤ)+3*(c:ℤ)^2 := by
    rw [hprev] at hp
    have ht : (1:ℤ) ≤ (c:ℤ) := by omega
    have hpoly : (c:ℤ)^3 - ((c:ℤ)-1)^3 ≤ 3*(c:ℤ)^2 := by
      nlinarith only [ht]
    linarith only [hp, hpoly]
  refine ⟨c,hc0,hc,hovershoot,?_⟩
  by_cases hc1 : c=1
  · rw [hc1]
    have hmax : 1 ≤ max M 1 := le_max_right _ _
    omega
  · have h2 : c ≤ 2*(c-1) := by omega
    have hp' : (c-1)^3 ≤ 2*M := by
      have h' : (((c-1:ℕ):ℤ))^3 ≤ 2*(M:ℤ) := by linarith only [hp,hlow]
      exact_mod_cast h'
    calc
      c^3 ≤ (2*(c-1))^3 := Nat.pow_le_pow_left h2 _
      _ = 8*(c-1)^3 := by ring
      _ ≤ 16*M := by omega
      _ ≤ 16 * max M 1 := Nat.mul_le_mul_left _ (le_max_left _ _)

/-- Bounds the next term by a specific unused candidate outside the present radius.
If the next term is a record, the same estimate bounds the record gap. -/
theorem successor_record_bound (n M : ℕ) (hall : ∀ z ∈ terms n, z.natAbs ≤ M) :
    ∃ c : ℕ, 0 < c ∧ c^3 ≤ 16 * max M 1 ∧
      (prev (n+1)).natAbs ≤ M+3*c^2 := by
  let x := prev n
  have hx : x.natAbs ≤ M := hall x (prev_mem n)
  obtain ⟨c,hc0,hnew,hover,hbound⟩ := cube_step_past M x hx
  let y : ℤ := x+(c:ℤ)^3
  have hy : y.natAbs ≤ M+3*c^2 := by
    have hpos : 0 ≤ y := by dsimp [y]; omega
    have ht : (y.natAbs:ℤ) = y := Int.natAbs_of_nonneg hpos
    dsimp [y] at ht ⊢
    exact_mod_cast (show (((x+(c:ℤ)^3).natAbs):ℤ) ≤ ((M+3*c^2:ℕ):ℤ) by
      rw [ht]
      push_cast
      exact hover)
  have hno : y ∉ terms n := by
    intro hp
    have h := hall y hp
    have h' : y ≤ (M:ℤ) := by omega
    exact (not_lt_of_ge h') hnew
  refine ⟨c,hc0,hbound,successor_small _ _ y hy hno ?_⟩
  refine ⟨c,hc0,?_⟩
  change |x-(x+(c:ℤ)^3)| = (c:ℤ)^3
  rw [show x-(x+(c:ℤ)^3) = -((c:ℤ)^3) by ring, abs_neg,
    abs_of_nonneg (by positivity)]

end CubeWalkCoverage

end CubeFlatUnit92

/- local dependency: CubeRecordRadius -/
section CubeFlatUnit93

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

noncomputable def radius (n : ℕ) : ℕ := (visitSet n).sup Int.natAbs

theorem abs_le_radius {n : ℕ} {x : ℤ} (hx : x ∈ terms n) :
    x.natAbs ≤ radius n := Finset.le_sup (f := Int.natAbs) (mem_visitSet_of_mem_terms hx)

theorem radius_zero : radius 0 = 0 := by
  simp [radius, visitSet, prev, terms, Finset.range_one]

theorem radius_succ (n : ℕ) : radius (n+1) = max (prev (n+1)).natAbs (radius n) := by
  change ((Finset.range (n+1+1)).image prev).sup Int.natAbs = _
  have hr : Finset.range (n+1+1) = insert (n+1) (Finset.range (n+1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hr, Finset.image_insert, Finset.sup_insert]
  rfl

theorem radius_unbounded (M : ℕ) : ∃ n : ℕ, M < radius n := by
  let n := 2*M+1
  refine ⟨n, ?_⟩
  by_contra! hn
  let B : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsub : visitSet n ⊆ B := by
    intro x hx
    have h := (Finset.le_sup (f := Int.natAbs) hx).trans hn
    change x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)
    rw [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  have hV : (visitSet n).card = n+1 := by
    rw [visitSet, Finset.card_image_of_injective _ prev_injective, Finset.card_range]
  have hB : B.card = 2*M+1 := by simp [B, Int.card_Icc] <;> omega
  rw [hV,hB] at hcard
  dsimp [n] at hcard
  omega

/-- Formal first crossing of an arbitrary integral radius, with the controlled
overshoot ready for the asymptotic record-preload construction. -/
theorem controlled_first_crossing (M : ℕ) :
    ∃ n c : ℕ, radius n ≤ M ∧ M < (prev (n+1)).natAbs ∧
      (prev (n+1)).natAbs ≤ M+3*c^2 ∧ c^3 ≤ 16 * max M 1 := by
  let P := fun n => M < radius n
  have hex : ∃ n, P n := radius_unbounded M
  let j := Nat.find hex
  have hj : M < radius j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra! h
    have h0 : j=0 := by omega
    rw [h0, radius_zero] at hj
    omega
  let n := j-1
  have hn : n < j := by dsimp [n]; omega
  have heq : n+1=j := by dsimp [n]; omega
  have hbefore : radius n ≤ M := le_of_not_gt (Nat.find_min hex hn)
  rw [← heq, radius_succ] at hj
  have hnow : M < (prev (n+1)).natAbs := by
    by_contra! h
    have hmax : max (prev (n+1)).natAbs (radius n) ≤ M := max_le h hbefore
    exact (not_lt_of_ge hmax) hj
  obtain ⟨c,_,hc,hsmall⟩ := successor_record_bound n M
    (fun z hz => (abs_le_radius hz).trans hbefore)
  exact ⟨n,c,hbefore,hnow,hsmall,hc⟩

end CubeWalkCoverage

end CubeFlatUnit93

/- local dependency: CubeNearTarget -/
section CubeFlatUnit94

namespace CubeWalkCoverage

/-- A cubical step approximates any target difference lying in the working box
to within an explicitly quadratic loss. -/
theorem signed_cube_close (N : ℕ) (d : ℤ) (hN : 0 < N)
    (hd : d.natAbs ≤ 16*N^3) :
    ∃ u : ℤ, |u^3-d| ≤ 147*(N:ℤ)^2 := by
  let M := d.natAbs
  obtain ⟨c, hc0, hpos, hnear, hc⟩ := cube_step_past M 0 (by simp)
  simp only [zero_add] at hpos hnear
  have hN3 : 0 < N^3 := pow_pos hN _
  have hm : max M 1 ≤ 16*N^3 := max_le hd (by omega)
  have hcube : c^3 ≤ (7*N)^3 := calc
    c^3 ≤ 16 * max M 1 := hc
    _ ≤ 16*(16*N^3) := Nat.mul_le_mul_left _ hm
    _ ≤ (7*N)^3 := by
      rw [mul_pow]
      norm_num
      omega
  have hC : (c:ℤ) ≤ 7*(N:ℤ) := by
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube
  have hquad : 3*(c:ℤ)^2 ≤ 147*(N:ℤ)^2 := calc
    3*(c:ℤ)^2 ≤ 3*(7*(N:ℤ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hC 2) (by decide)
    _ = 147*(N:ℤ)^2 := by ring
  have hdiff : 0 ≤ (c:ℤ)^3-(M:ℤ) := sub_nonneg.mpr hpos.le
  have hbd : (c:ℤ)^3-(M:ℤ) ≤ 147*(N:ℤ)^2 := by
    linarith only [hnear,hquad]
  by_cases hsign : 0 ≤ d
  · refine ⟨(c:ℤ),?_⟩
    have heq : (M:ℤ) = d := Int.natAbs_of_nonneg hsign
    rw [← heq, abs_of_nonneg hdiff]
    exact hbd
  · refine ⟨-(c:ℤ),?_⟩
    have heq : (M:ℤ) = -d := by
      dsimp [M]
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hsign)]
    have hvalue : (-(c:ℤ))^3-d = -((c:ℤ)^3-(M:ℤ)) := by rw [heq]; ring
    rw [hvalue,abs_neg,abs_of_nonneg hdiff]
    exact hbd

end CubeWalkCoverage

end CubeFlatUnit94

/- local dependency: CubeAnchor -/
section CubeFlatUnit95

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

/-- At a fixed bounded record crossing, the already visited values are
quadratically dense in the stated inner integer band. -/
theorem bounded_anchor_net (N : ℕ) (hN : 150 ≤ N) :
    ∃ K : ℕ, radius K ≤ 9*N^3 ∧
      ∀ a : ℤ, 3*(N:ℤ)^3 ≤ a → a ≤ 7*(N:ℤ)^3 →
        ∃ y ∈ visitSet K, |y-a| ≤ 147*(N:ℤ)^2 := by
  let M := 8*N^3
  obtain ⟨n,c,hn,hout,hover,hc⟩ := controlled_first_crossing M
  have hNp : 0 < N := by omega
  have hNp3 : 0 < N^3 := pow_pos hNp _
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hc3 : c^3 ≤ (6*N)^3 := calc
    c^3 ≤ 16 * max M 1 := hc
    _ = 128*N^3 := by rw [max_eq_left hM]; dsimp [M]; ring
    _ ≤ (6*N)^3 := by rw [mul_pow]; norm_num; omega
  have hc6 : c ≤ 6*N := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hc3
  have hC : 3*c^2 ≤ N^3 := calc
    3*c^2 ≤ 3*(6*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc6 _)
    _ = 108*N^2 := by ring
    _ ≤ N^3 := by
      have h := Nat.mul_le_mul_right (N^2) (show 108 ≤ N by omega)
      calc
        108*N^2 ≤ N*(N^2) := h
        _ = N^3 := by ring
  have hR : radius (n+1) ≤ 9*N^3 := by
    rw [radius_succ]
    change max (prev (n+1)).natAbs (radius n) ≤ 9*N^3
    dsimp [M] at hover hn
    exact max_le (by omega) (by omega)
  refine ⟨n+1,hR,?_⟩
  intro a ha hb
  let x := prev n
  have hx : x.natAbs ≤ 8*N^3 := (abs_le_radius (prev_mem n)).trans hn
  have hx' : (x.natAbs : ℤ) ≤ 8*(N:ℤ)^3 := by exact_mod_cast hx
  have hN' : 147 < (N:ℤ) := by omega
  have hGap : 147*(N:ℤ)^2 < (N:ℤ)^3 := calc
    147*(N:ℤ)^2 < (N:ℤ)*(N:ℤ)^2 := mul_lt_mul_of_pos_right hN' (by positivity)
    _ = (N:ℤ)^3 := by ring
  have hp : 0 ≤ (N:ℤ)^3 := by positivity
  have hd' : ((a-x).natAbs:ℤ) ≤ 16*(N:ℤ)^3 := by omega
  have hd : (a-x).natAbs ≤ 16*N^3 := by exact_mod_cast hd'
  obtain ⟨u,hu⟩ := signed_cube_close N (a-x) hNp hd
  let y := x+u^3
  have hy : |y-a| ≤ 147*(N:ℤ)^2 := by
    simpa [y, show x+u^3-a=u^3-(a-x) by ring] using hu
  have hy0' : (y.natAbs:ℤ) ≤ 8*(N:ℤ)^3 := by
    rw [Int.natCast_natAbs, abs_le]
    obtain ⟨hl,hr⟩ := abs_le.mp hy
    constructor <;> omega
  have hy0 : y.natAbs ≤ M := by
    dsimp [M]
    exact_mod_cast hy0'
  have hyv : y ∈ terms n := by
    by_cases h0 : u=0
    · simpa [y,h0,x] using prev_mem n
    · apply preload_cube_neighbour n y (hy0.trans_lt hout)
      refine ⟨u.natAbs,Int.natAbs_pos.mpr h0,?_⟩
      change |x-(x+u^3)|=(u.natAbs:ℤ)^3
      rw [show x-(x+u^3)=-(u^3) by ring,abs_neg,abs_pow,Int.natCast_natAbs]
  exact ⟨y,mem_visitSet_of_mem_terms (mem_mono (Nat.le_succ _) hyv),hy⟩

end CubeWalkCoverage

end CubeFlatUnit95

/- local dependency: CubeBin -/
section CubeFlatUnit96

namespace CubeWalkCoverage

/-- Pigeonhole with exact cardinality, no rounding in the loss. -/
theorem exists_card_large_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (ht : t.Nonempty)
    (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun x => f x = b).card := by
  classical
  let g : β → ℕ := fun b => (s.filter fun x => f x = b).card
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image t g ht
  refine ⟨b,hb,?_⟩
  calc
    s.card = ∑ b ∈ t, g b := Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ t, g b := Finset.sum_le_sum hm
    _ = t.card * g b := by simp

/-- Subdivide the signed working interval by integer division, revealing a
bin with full proportional cardinality (with no floor in the conclusion). -/
theorem exists_dense_integer_bin (s : Finset ℤ) (R W : ℤ)
    (hR : 0 ≤ R) (hW : 0 < W) (hs : ∀ x ∈ s, |x| ≤ R) :
    ∃ b : ℤ, 0 ≤ b ∧ b ≤ 2*R/W ∧
      let a := W*b-R
      let X := s.filter (fun x => (x+R)/W=b)
      X.card * (2*R/W+1).toNat ≥ s.card ∧
        ∀ x ∈ X, a ≤ x ∧ x < a+W := by
  let t : Finset ℤ := Finset.Icc 0 (2*R/W)
  let f : ℤ → ℤ := fun x => (x+R)/W
  have hdiv : 0 ≤ 2*R/W := Int.ediv_nonneg (by omega) hW.le
  have ht : t.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,hdiv⟩⟩
  have hf : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hs x hx)
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ediv_nonneg (by omega) hW.le, Int.ediv_le_ediv hW (by omega)⟩
  obtain ⟨b,hb,hcard⟩ := exists_card_large_fiber s t ht f hf
  obtain ⟨hb0,hb1⟩ := Finset.mem_Icc.mp hb
  have htcard : t.card = (2*R/W+1).toNat := by simp [t,Int.card_Icc]
  refine ⟨b,hb0,hb1,?_⟩
  dsimp
  constructor
  · rw [mul_comm, ← htcard]
    exact hcard
  · intro x hx
    have he : (x+R)/W=b := (Finset.mem_filter.mp hx).2
    have hde := Int.mul_ediv_add_emod (x+R) W
    rw [he] at hde
    have hm := Int.emod_nonneg (x+R) (Int.ne_of_gt hW)
    have hm' := Int.emod_lt_of_pos (x+R) hW
    constructor <;> omega

end CubeWalkCoverage

end CubeFlatUnit96

/- local dependency: CubeWindow -/
section CubeFlatUnit97

open scoped Pointwise
namespace CubeWalkCoverage

set_option maxHeartbeats 300000 in
/-- A difference-of-cubes bound for signed integers. -/
theorem cube_lipschitz_aux (u v T : ℤ) (hu : |u| ≤ T) (hv : |v| ≤ T) :
    |v^3-u^3| ≤ (3*T^2)*|v-u| := by
  have hT : 0 ≤ T := (abs_nonneg u).trans hu
  have hs₁ : |v^2| ≤ T^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hs₂ : |v*u| ≤ T^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hv hu (abs_nonneg u) hT
  have hs₃ : |u^2| ≤ T^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hs : |v^2+v*u+u^2| ≤ 3*T^2 := calc
    |v^2+v*u+u^2| ≤ (|v^2|+|v*u|)+|u^2| := by
      have h := add_le_add (abs_add_le (v^2) (v*u)) (le_refl (|u^2|))
      exact (abs_add_le (v^2+v*u) (u^2)).trans h
    _ ≤ (T^2+T^2)+T^2 := add_le_add (add_le_add hs₁ hs₂) hs₃
    _ = 3*T^2 := by ring
  have he : v^3-u^3=(v^2+v*u+u^2)*(v-u) := by ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg (v-u))

set_option maxHeartbeats 300000 in
/-- A cube window perturbs each cube by at most quadratic scale times input length. -/
theorem cube_window_lipschitz (N u h : ℤ) (hu : |u| ≤ 4*N)
    (hh : 0 ≤ h) (hhN : h ≤ N) :
    |(u+h)^3-u^3| ≤ 75*N^2*h := by
  have hN := hh.trans hhN
  have hu' : |u| ≤ 5*N := hu.trans (by omega)
  have hv : |u+h| ≤ 5*N := calc
    |u+h| ≤ |u|+|h| := abs_add_le u h
    _ ≤ 4*N+N := add_le_add hu (by rwa [abs_of_nonneg hh])
    _ = 5*N := by ring
  have hbound := cube_lipschitz_aux u (u+h) (5*N) hu' hv
  rw [show u+h-u=h by ring, abs_of_nonneg hh,
    show 3*(5*N)^2=75*N^2 by ring] at hbound
  exact hbound

set_option maxHeartbeats 300000 in
/-- Uniform cube window aligned to any bounded signed displacement. -/
theorem exists_cube_window (N L : ℕ) (d : ℤ) (hN : 147 ≤ N)
    (hL : L ≤ N) (hd : d.natAbs ≤ 16*N^3) :
    ∃ m : ℤ, ∀ c ∈ cubeInterval m L,
      |c-d| ≤ (147+75*(L:ℤ))*(N:ℤ)^2 := by
  have hNp : 0 < N := by omega
  obtain ⟨u,hu⟩ := signed_cube_close N d hNp hd
  have hD : |d| ≤ 16*(N:ℤ)^3 := by rw [← Int.natCast_natAbs]; exact_mod_cast hd
  have h147 : (147:ℤ) ≤ (N:ℤ) := by exact_mod_cast hN
  have hquad : 147*(N:ℤ)^2 ≤ (N:ℤ)^3 := calc
    _ ≤ (N:ℤ)*(N:ℤ)^2 := mul_le_mul_of_nonneg_right h147 (sq_nonneg _)
    _ = _ := by ring
  have hu3 : |u|^3 ≤ (4*(N:ℤ))^3 := calc
    |u|^3 = |u^3| := (abs_pow _ _).symm
    _ = |u^3-d+d| := by ring_nf
    _ ≤ |u^3-d|+|d| := abs_add_le _ _
    _ ≤ (N:ℤ)^3 + 16*(N:ℤ)^3 := add_le_add (hu.trans hquad) hD
    _ = 17*(N:ℤ)^3 := by ring
    _ ≤ 64*(N:ℤ)^3 := mul_le_mul_of_nonneg_right (by decide) (pow_nonneg (by positivity) _)
    _ = (4*(N:ℤ))^3 := by ring
  have hu4 : |u| ≤ 4*(N:ℤ) := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hu3
  refine ⟨u,?_⟩
  intro c hc
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hta,htb⟩ := Finset.mem_Icc.mp ht
  let h := t-u
  have hh : 0 ≤ h := by dsimp [h]; omega
  have hhL : h ≤ (L:ℤ) := by dsimp [h]; omega
  have hLN : (L:ℤ) ≤ (N:ℤ) := by exact_mod_cast hL
  have ht' : t = u+h := by dsimp [h]; ring
  have hs := cube_window_lipschitz (N:ℤ) u h hu4 hh (hhL.trans hLN)
  rw [← ht'] at hs
  calc
    |t^3-d| = |t^3-u^3+(u^3-d)| := by ring_nf
    _ ≤ |t^3-u^3|+|u^3-d| := abs_add_le _ _
    _ ≤ 75*(N:ℤ)^2*h+147*(N:ℤ)^2 := add_le_add hs hu
    _ ≤ 75*(N:ℤ)^2*(L:ℤ)+147*(N:ℤ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hhL
        (mul_nonneg (by decide : (0:ℤ) ≤ 75) (sq_nonneg (N:ℤ)))) le_rfl
    _ = _ := by ring

end CubeWalkCoverage

end CubeFlatUnit97

/- local dependency: CubePredecessors -/
section CubeFlatUnit98

namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

noncomputable def predecessor_indices (N : ℕ) (V : Finset ℤ) : Finset ℕ :=
  (Finset.range N).filter (fun j => prev (j+1) ∈ V)

noncomputable def predecessor_values (N : ℕ) (V : Finset ℤ) : Finset ℤ :=
  (predecessor_indices N V).image prev

theorem predecessor_index_image (N : ℕ) (V : Finset ℤ)
    (hV : V ⊆ visitSet N) (hz : 0 ∉ V) :
    (predecessor_indices N V).image (fun j => prev (j+1)) = V := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hj).2
  · intro hy
    obtain ⟨j,hj,hval⟩ := Finset.mem_image.mp (hV hy)
    have h0 : j ≠ 0 := by
      intro heq
      subst j
      have he : y = 0 := by simpa [prev,terms] using hval.symm
      exact hz (he ▸ hy)
    have heq : j-1+1=j := by omega
    have hb := Finset.mem_range.mp hj
    refine Finset.mem_image.mpr ⟨j-1,Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · rwa [heq,hval]
    · rwa [heq]

theorem card_predecessor_values (N : ℕ) (V : Finset ℤ)
    (hV : V ⊆ visitSet N) (hz : 0 ∉ V) :
    (predecessor_values N V).card = V.card := by
  have hinj : Function.Injective (fun j : ℕ => prev (j+1)) := by
    intro i j h
    have heq := prev_injective h
    omega
  calc
    (predecessor_values N V).card = (predecessor_indices N V).card := by
      unfold predecessor_values
      rw [Finset.card_image_of_injective _ prev_injective]
    _ = ((predecessor_indices N V).image (fun j => prev (j+1))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ = V.card := congrArg Finset.card (predecessor_index_image N V hV hz)

/-- Every selected predecessor satisfies the greedy-preload time condition. -/
theorem predecessor_values_spec (N : ℕ) (V : Finset ℤ) (M : ℕ)
    (h : ∀ y ∈ V, M < y.natAbs) :
    ∀ x ∈ predecessor_values N V, ∃ j ≤ N, prev j=x ∧ M < (prev (j+1)).natAbs := by
  intro x hx
  obtain ⟨j,hj,hjx⟩ := Finset.mem_image.mp hx
  obtain ⟨hjr,hjV⟩ := Finset.mem_filter.mp hj
  exact ⟨j,(Finset.mem_range.mp hjr).le,hjx,h _ hjV⟩

end CubeWalkCoverage

end CubeFlatUnit98

/- local dependency: CubeExpansion -/
section CubeFlatUnit99

open scoped Pointwise

namespace CubeWalkCoverage

/-- Exact integer-power expansion: no real roots are required. -/
theorem cube_add_expansion (X : Finset ℤ) (hX : X.Nonempty)
    (m : ℤ) (L B : ℕ) (hB : 2 ≤ B) (hL : 4*B ≤ L) :
    B^3 * X.card^23 ≤ (X + cubeInterval m L).card^24 := by
  let C := cubeInterval m L
  let x : ℚ≥0 := X.card
  let y : ℚ≥0 := (X+C).card
  have hx : x ≠ 0 := by
    dsimp [x]
    exact_mod_cast Finset.card_ne_zero.mpr hX
  have hP := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX C 12 12
  change ((((12:ℕ) • C) - ((12:ℕ) • C)).card : ℚ≥0) ≤ (y/x)^24 * x at hP
  have hC : (B:ℚ≥0)^3 ≤ ((((12:ℕ) • C) - ((12:ℕ) • C)).card : ℚ≥0) := by
    exact_mod_cast card_cube_difference_ge m L B hB hL
  have hmul := mul_le_mul_of_nonneg_right (hC.trans hP) (by positivity : 0 ≤ x^23)
  have heq : (y/x)^24 * x * x^23 = y^24 := by
    rw [mul_assoc, ← pow_succ', div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hx)
  rw [heq] at hmul
  dsimp [x,y,C] at hmul
  exact_mod_cast hmul

end CubeWalkCoverage

end CubeFlatUnit99

/- local dependency: CubeAmplify -/
section CubeFlatUnit100

open scoped Pointwise
namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

noncomputable def localVisits (K : ℕ) (a d : ℤ) : Finset ℤ :=
  (visitSet K).filter (fun z => |z-a| ≤ d)

/-- One step of density amplification for the actual walk, away from the
end of a bounded record prefix. The parameters are explicit integers. -/
theorem visited_density_amplification (N K L B M : ℕ) (A D W : ℤ)
    (hN : 147 ≤ N) (hR : radius K ≤ 9*N^3) (hA : |A| ≤ 7*(N:ℤ)^3)
    (hW : 0 < W) (hD : W+(147+75*(L:ℤ))*(N:ℤ)^2 ≤ D)
    (hM : |A|+D ≤ (M:ℤ)) (hL : L ≤ N) (hB : 2 ≤ B) (hBL : 4*B ≤ L)
    (V : Finset ℤ) (hV : V ⊆ visitSet K) (hV0 : V.Nonempty)
    (hVM : ∀ y ∈ V, M < y.natAbs) :
    B^3 * V.card^23 ≤
      (2*(9*(N:ℤ)^3)/W+1).toNat^23 * (localVisits K A D).card^24 := by
  let s := predecessor_values K V
  have hz : 0 ∉ V := by
    intro hh
    simpa using hVM 0 hh
  have hsCard : s.card=V.card := card_predecessor_values K V hV hz
  have hs : ∀ x ∈ s, |x| ≤ 9*(N:ℤ)^3 := by
    intro x hx
    obtain ⟨j,hj,rfl,_⟩ := predecessor_values_spec K V M hVM x hx
    have hmem : prev j ∈ terms K := mem_mono hj (prev_mem j)
    rw [← Int.natCast_natAbs]
    have h := (abs_le_radius hmem).trans hR
    exact_mod_cast h
  obtain ⟨b,_,_,hCard,hBin⟩ :=
    exists_dense_integer_bin s (9*(N:ℤ)^3) W (by positivity) hW hs
  let X := s.filter (fun x => (x+9*(N:ℤ)^3)/W=b)
  let Q := (2*(9*(N:ℤ)^3)/W+1).toNat
  change s.card ≤ X.card*Q at hCard
  have hX : X.Nonempty := by
    rw [← Finset.card_pos]
    by_contra! hh
    have he : X.card = 0 := by omega
    rw [he,zero_mul,hsCard] at hCard
    exact (not_lt_of_ge hCard) (Finset.card_pos.mpr hV0)
  have hXcopy := hX
  obtain ⟨x₀,hx₀⟩ := hXcopy
  have hx₀' := (Finset.mem_filter.mp hx₀).1
  have hd₀ : |A-x₀| ≤ 16*(N:ℤ)^3 := calc
    |A-x₀| ≤ |A|+|x₀| := by simpa [sub_eq_add_neg] using abs_add_le A (-x₀)
    _ ≤ 7*(N:ℤ)^3+9*(N:ℤ)^3 := add_le_add hA (hs x₀ hx₀')
    _ = _ := by ring
  have hd : (A-x₀).natAbs ≤ 16*N^3 := by
    rw [← Int.natCast_natAbs] at hd₀
    exact_mod_cast hd₀
  obtain ⟨m,hm⟩ := exists_cube_window N L (A-x₀) hN hL hd
  have hFit : ∀ z ∈ X+cubeInterval m L, |z-A| ≤ D := by
    intro z hz
    obtain ⟨x,hx,c,hc,rfl⟩ := Finset.mem_add.mp hz
    have hxW := hBin x hx
    have hx₀W := hBin x₀ hx₀
    have hdiff : |x-x₀| ≤ W := by
      rw [abs_le]
      constructor <;> omega
    calc
      |x+c-A|=|(x-x₀)+(c-(A-x₀))| := by ring_nf
      _ ≤ |x-x₀|+|c-(A-x₀)| := abs_add_le _ _
      _ ≤ W+(147+75*(L:ℤ))*(N:ℤ)^2 := add_le_add hdiff (hm c hc)
      _ ≤ D := hD
  have hin := cube_add_subset_visited_before K M L m X
    (fun x hx => predecessor_values_spec K V M hVM x (Finset.mem_filter.mp hx).1)
    (fun z h => by
      have h1 : |z| ≤ |z-A|+|A| := by simpa using abs_add_le (z-A) A
      have h2 : |z| ≤ (M:ℤ) := h1.trans ((add_le_add (hFit z h) (le_refl (|A|))).trans (by rwa [add_comm]))
      rw [← Int.natCast_natAbs] at h2
      exact_mod_cast h2)
  have hsub : X+cubeInterval m L ⊆ localVisits K A D := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hin hz,hFit z hz⟩
  have hE := cube_add_expansion X hX m L B hB hBL
  rw [hsCard] at hCard
  change B^3 * V.card^23 ≤ Q^23 * (localVisits K A D).card^24
  calc
    B^3 * V.card^23 ≤ B^3*(X.card*Q)^23 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCard _)
    _ = Q^23*(B^3*X.card^23) := by rw [mul_pow]; ring
    _ ≤ Q^23*(X+cubeInterval m L).card^24 := Nat.mul_le_mul_left _ hE
    _ ≤ Q^23*(localVisits K A D).card^24 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.card_le_card hsub) _)

end CubeWalkCoverage

end CubeFlatUnit100

/- local dependency: CubeDensityBarrier -/
section CubeFlatUnit101

namespace CubeWalkCoverage

/-- A finite affine potential telescopes a shrinking-density inequality without a
series formula. f is the logarithm of a normalized visit count. -/
theorem affine_barrier_iteration (rho P Q : ℝ) (hρ : 0 ≤ rho) (f : ℕ → ℝ)
    (k : ℕ)
    (h : ∀ j < k,
      rho * (f (j+1) + (P+Q*(j+1 : ℕ))) ≤ f j + (P+Q*j)) :
    rho^k * (f k + (P+Q*k)) ≤ f 0 + P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hlast := mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_self k))
      (pow_nonneg hρ k)
    calc
      rho^(k+1) * (f (k+1) + (P+Q*(k+1 : ℕ))) =
          rho^k * (rho * (f (k+1) + (P+Q*(k+1 : ℕ)))) := by rw [pow_succ, mul_assoc]
      _ ≤ rho^k * (f k + (P+Q*k)) := hlast
      _ ≤ f 0 + P := hprev

/-- The exact affine loss needed by the 12−12 cube sumset lower bound. -/
theorem density_barrier_23_24 (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (f : ℕ → ℝ)
    (k : ℕ)
    (h : ∀ j < k, (23/24:ℝ) * f (j+1) - (A+B*j) ≤ f j) :
    (23/24:ℝ)^k * f k - (24*A+552*B) ≤ f 0 := by
  let rho : ℝ := 23/24
  let P : ℝ := 24*A+552*B
  let Q : ℝ := 24*B
  have hr : 0 ≤ rho := by dsimp [rho]; positivity
  have hlocal (j : ℕ) (hj : j < k) :
      rho * (f (j+1) + (P+Q*(j+1 : ℕ))) ≤ f j + (P+Q*j) := by
    have he : P+Q*j - rho*(P+Q*(j+1 : ℕ)) = A+B*j := by
      dsimp [rho,P,Q]
      push_cast
      ring
    have hj' := h j hj
    change rho * f (j+1) - (A+B*j) ≤ f j at hj'
    linarith only [he, hj']
  have hg := affine_barrier_iteration rho P Q hr f k hlocal
  have hp : 0 ≤ P + Q*k := by dsimp [P,Q]; positivity
  have hmul := mul_le_mul_of_nonneg_left
    (show f k ≤ f k + (P+Q*k) by linarith only [hp]) (pow_nonneg hr k)
  change rho^k * f k - P ≤ f 0
  linarith only [hg, hmul]

end CubeWalkCoverage

end CubeFlatUnit101

/- local dependency: CubeDensityLog -/
section CubeFlatUnit102

namespace CubeWalkCoverage

/-- Logarithmic conversion of the integer-power form of the visit expansion
inequality, and recovery of a constant positive lower bound. -/
theorem visitsDensity_of_power_chain (u : ℕ → ℝ) (A B R : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (k : ℕ)
    (hpos : ∀ j ≤ k, 0 < u j)
    (hbase : 1/R ≤ u k)
    (hsmall : (23/24:ℝ)^k * Real.log R ≤ 1)
    (hstep : ∀ j < k, (u (j+1))^23 * Real.exp (-24*(A+B*j)) ≤ (u j)^24) :
    Real.exp (-(24*A+552*B)-1) ≤ u 0 := by
  let f : ℕ → ℝ := fun j => Real.log (u j)
  have hr (j : ℕ) (hj : j < k) :
      (23/24:ℝ)*f (j+1) - (A+B*j) ≤ f j := by
    have hj0 := hpos j (Nat.le_of_lt hj)
    have hj1 := hpos (j+1) (Nat.succ_le_of_lt hj)
    have hmul : 0 < (u (j+1))^23 * Real.exp (-24*(A+B*j)) :=
      mul_pos (pow_pos hj1 _) (Real.exp_pos _)
    have ht := Real.log_le_log hmul (hstep j hj)
    rw [Real.log_mul (ne_of_gt (pow_pos hj1 _)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp, Real.log_pow] at ht
    change (23/24:ℝ)*Real.log (u (j+1)) - (A+B*j) ≤ Real.log (u j)
    norm_num at ht
    linarith only [ht]
  have hlogbase := Real.log_le_log (one_div_pos.mpr hR) hbase
  rw [one_div, Real.log_inv] at hlogbase
  have hlogbase' : -Real.log R ≤ f k := hlogbase
  have hlast := mul_le_mul_of_nonneg_left hlogbase' (pow_nonneg (by positivity : 0 ≤ (23/24:ℝ)) k)
  have htel := density_barrier_23_24 A B hA hB f k hr
  have hnorm : (23/24:ℝ)^k * (-Real.log R) = -((23/24:ℝ)^k * Real.log R) := by ring
  rw [hnorm] at hlast
  have hf : -(24*A+552*B)-1 ≤ f 0 := by linarith only [hlast, hsmall, htel]
  have he := Real.exp_le_exp.mpr hf
  change Real.exp (-(24*A+552*B)-1) ≤ Real.exp (Real.log (u 0)) at he
  rwa [Real.exp_log (hpos 0 (Nat.zero_le _))] at he

end CubeWalkCoverage

end CubeFlatUnit102

/- local dependency: CubeDensityDepth -/
section CubeFlatUnit103

open Filter Topology

namespace CubeWalkCoverage

/-- At all sufficiently large integral scales choose a depth logarithmic in R.
This is stronger than just having one depth and leaves the smallest dyadic
target interval at least a constant times R to the power 11/12. -/
theorem exists_safe_depth :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ k : ℕ,
        2^(12*k) ≤ R ∧ R < 2^(12*(k+1)) ∧
        (23/24:ℝ)^k * Real.log (R : ℝ) ≤ 1 := by
  let rho : ℝ := 23/24
  have hp : 0 ≤ rho := by norm_num [rho]
  have hq : rho < 1 := by norm_num [rho]
  have h₁ := tendsto_self_mul_const_pow_of_lt_one hp hq
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hp hq
  have hsum : Tendsto (fun k : ℕ => rho^k * ((k:ℝ)+1) * Real.log 4096)
      atTop (𝓝 0) := by
    have h := (h₁.add h₂).mul_const (Real.log 4096)
    rw [add_zero, zero_mul] at h
    apply h.congr
    intro k
    ring
  have hEv : ∀ᶠ k : ℕ in atTop, rho^k * ((k:ℝ)+1) * Real.log 4096 < 1 :=
    (tendsto_order.1 hsum).2 (1:ℝ) zero_lt_one
  obtain ⟨K,hK⟩ := eventually_atTop.1 hEv
  refine ⟨4096^K, ?_⟩
  intro R hR
  have hR0 : R ≠ 0 := Nat.ne_of_gt ((show 0 < (4096:ℕ)^K by positivity).trans_le hR)
  let k := Nat.log 4096 R
  have hl : (4096:ℕ)^k ≤ R := Nat.pow_log_le_self _ hR0
  have hu : R < (4096:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hk : K ≤ k := (Nat.le_log_iff_pow_le (by decide) hR0).2 hR
  refine ⟨k, ?_, ?_, ?_⟩
  · rwa [pow_mul, show (2:ℕ)^12=4096 by decide]
  · rwa [pow_mul, show (2:ℕ)^12=4096 by decide]
  · have hRpos : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
    have hu' : (R : ℝ) ≤ (4096:ℝ)^(k+1) := by exact_mod_cast hu.le
    have hlog := Real.log_le_log hRpos hu'
    rw [Real.log_pow] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog (pow_nonneg hp k)
    change rho^k * Real.log (R : ℝ) ≤ 1
    refine hh.trans ?_
    simpa only [mul_assoc, Nat.cast_add, Nat.cast_one] using (hK k hk).le

end CubeWalkCoverage

end CubeFlatUnit103

/- local dependency: CubeDyadic -/
section CubeFlatUnit104

namespace CubeWalkCoverage

def dyN (k : ℕ) : ℕ := 2^(4*k+20)
def dyWidth (k j : ℕ) : ℕ := 2^(3*(4*k+20)-j-8)
def dyLength (k j : ℕ) : ℕ := 2^(4*k+20-j-15)
def dyBase (k j : ℕ) : ℕ := 2^(4*k+20-j-17)

theorem dy_width_mul (k j : ℕ) (hj : j ≤ k) :
    dyWidth k j * 2^(j+8) = dyN k ^3 := by
  unfold dyWidth dyN
  rw [← pow_add, ← pow_mul]
  congr 1
  omega

theorem dy_length_mul (k j : ℕ) (hj : j ≤ k) :
    dyLength k j * (dyN k)^2 * 128 = dyWidth k j := by
  unfold dyLength dyN dyWidth
  rw [show (128:ℕ)=2^7 by decide, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

theorem dy_base_mul (k j : ℕ) (hj : j ≤ k) :
    4 * dyBase k j = dyLength k j := by
  unfold dyBase dyLength
  rw [show (4:ℕ)=2^2 by decide, ← pow_add]
  congr 1
  omega

theorem dy_base_cubed_mul (k j : ℕ) (hj : j ≤ k) :
    dyBase k j ^3 * 2^(3*(j+17)) = dyN k ^3 := by
  unfold dyBase dyN
  rw [← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  omega

theorem dy_width_absorbs (k j : ℕ) (hj : j ≤ k) :
    147 * dyN k ^2 ≤ dyWidth k j := by
  have hp : 256 * dyN k ^2 ≤ dyWidth k j := by
    unfold dyWidth dyN
    rw [show (256:ℕ) = 2^8 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_right _ (by decide : 147 ≤ 256)).trans hp

theorem dy_width_double (k j : ℕ) (hj : j<k) :
    2 * dyWidth k (j+1) = dyWidth k j := by
  unfold dyWidth
  conv_lhs => lhs; rw [← pow_one (2:ℕ)]
  rw [← pow_add]
  congr 1
  omega

theorem dy_bd (k j : ℕ) (hj : j ≤ k) :
    2 ≤ dyBase k j ∧ dyLength k j ≤ dyN k ∧ 147 ≤ dyN k := by
  unfold dyBase dyLength dyN
  constructor
  · exact Nat.one_lt_pow (by omega) (by decide)
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact (by decide : 147 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem dy_count (k j : ℕ) (hj : j ≤ k) :
    (2*(9*(dyN k:ℤ)^3)/(dyWidth k j:ℤ)+1).toNat ≤ 2^(j+13) := by
  have hW : 0 < (dyWidth k j:ℤ) := by unfold dyWidth; positivity
  have hm := dy_width_mul k j hj
  have he : (dyWidth k j:ℤ) * 2^(j+8) = (dyN k:ℤ)^3 := by exact_mod_cast hm
  have he' : 2*(9*(dyN k:ℤ)^3) = (18*2^(j+8))*(dyWidth k j:ℤ) := by rw [← he]; ring
  rw [he', Int.mul_ediv_cancel _ hW.ne']
  have hp : 0 < (2:ℤ)^(j+8) := by positivity
  have hle : 18*(2:ℤ)^(j+8)+1 ≤ (2:ℤ)^(j+13) := by
    have he : (2:ℤ)^(j+13) = (2:ℤ)^(j+8)*32 := by
      rw [show j+13=j+8+5 by omega,pow_add]; norm_num
    rw [he]
    omega
  exact_mod_cast Int.toNat_le_toNat hle

open Filter Topology in
theorem dy_initial_log_eventually :
    ∀ᶠ k : ℕ in atTop, (23/24:ℝ)^k * Real.log ((dyN k:ℝ)^3) ≤ 1 := by
  let r : ℝ := 23/24
  have h0 : 0 ≤ r := by norm_num [r]
  have h1 : r<1 := by norm_num [r]
  have ha := tendsto_self_mul_const_pow_of_lt_one h0 h1
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have ht : Tendsto (fun k:ℕ => (r^k*(k:ℝ)*12+r^k*60)*Real.log 2) atTop (𝓝 0) := by
    have hx : Tendsto (fun k : ℕ => ((k:ℝ)*r^k*12+r^k*60)*Real.log 2) atTop (𝓝 0) := by
      simpa using ((ha.mul_const 12).add (hb.mul_const 60)).mul_const (Real.log 2)
    exact hx.congr (fun k => by ring)
  filter_upwards [(tendsto_order.1 ht).2 (1:ℝ) zero_lt_one] with k hk
  rw [Real.log_pow]
  change r^k * (3*Real.log (dyN k:ℝ)) ≤ 1
  unfold dyN
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  simpa only [show r^k*(3*((4*(k:ℝ)+20)*Real.log 2)) =
    (r^k*(k:ℝ)*12+r^k*60)*Real.log 2 by ring] using hk.le

end CubeWalkCoverage

end CubeFlatUnit104

/- local dependency: CubeDyadicGeometry -/
section CubeFlatUnit105

namespace CubeWalkCoverage

def dyCenter (k j : ℕ) : ℤ := 6*(dyN k:ℤ)^3-16*(dyWidth k j:ℤ)
def dyMargin (k j : ℕ) : ℤ := 4*(dyWidth k j:ℤ)

theorem dy_interval_inside (k j : ℕ) (hj : j ≤ k) :
    5*(dyN k:ℤ)^3 ≤ dyCenter k j-dyMargin k j ∧
      dyCenter k j+dyMargin k j ≤ 6*(dyN k:ℤ)^3 := by
  have hw : 0 < (dyWidth k j:ℤ) := by unfold dyWidth; positivity
  have hp : (20:ℤ) ≤ 2^(j+8) := by
    have h : 20 ≤ (2:ℕ)^(j+8) :=
      (by decide : 20 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast h
  have hEq : (dyWidth k j:ℤ)*2^(j+8)=(dyN k:ℤ)^3 := by exact_mod_cast dy_width_mul k j hj
  have hL := mul_le_mul_of_nonneg_left hp hw.le
  rw [hEq] at hL
  unfold dyCenter dyMargin
  constructor <;> linarith only [hL,hw]

theorem dy_interval_order (k j : ℕ) (hj : j<k) :
    dyCenter k j+dyMargin k j < dyCenter k (j+1)-dyMargin k (j+1) := by
  have h : (2:ℤ)*(dyWidth k (j+1):ℤ) = (dyWidth k j:ℤ) := by
    exact_mod_cast dy_width_double k j hj
  have hw : 0<(dyWidth k (j+1):ℤ) := by unfold dyWidth; positivity
  unfold dyCenter dyMargin
  linarith only [h,hw]

theorem dy_interval_fits_window (k j : ℕ) (hj : j ≤ k) :
    (dyWidth k j:ℤ)+(147+75*(dyLength k j:ℤ))*(dyN k:ℤ)^2 ≤ dyMargin k j := by
  have h : (147:ℤ)*(dyN k:ℤ)^2 ≤ (dyWidth k j:ℤ) := by
    exact_mod_cast dy_width_absorbs k j hj
  have hEq : (dyLength k j:ℤ)*(dyN k:ℤ)^2*128=(dyWidth k j:ℤ) := by
    exact_mod_cast dy_length_mul k j hj
  let u : ℤ := (dyLength k j:ℤ)*(dyN k:ℤ)^2
  have hp : 0 ≤ u := mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
  change u*128=(dyWidth k j:ℤ) at hEq
  have h75 : 75*u ≤ (dyWidth k j:ℤ) := by linarith only [hEq,hp]
  calc
    (dyWidth k j:ℤ)+(147+75*(dyLength k j:ℤ))*(dyN k:ℤ)^2 =
      (dyWidth k j:ℤ)+147*(dyN k:ℤ)^2+75*u := by dsimp [u]; ring
    _ ≤ dyMargin k j := by unfold dyMargin; linarith only [h,h75,hEq,hp]

end CubeWalkCoverage

end CubeFlatUnit105

/- local dependency: CubeDyadicNormalize -/
section CubeFlatUnit106

namespace CubeWalkCoverage

theorem dy_real_amplification (k j U V : ℕ) (hj : j ≤ k)
    (hstep : dyBase k j ^3 * V^23 ≤ (2^(j+13):ℕ)^23 * U^24) :
    let R := (dyN k:ℝ)^3
    (V/R)^23 * Real.exp (-(350+26*(j:ℝ))*Real.log 2) ≤ (U/R)^24 := by
  let R : ℝ := (dyN k:ℝ)^3
  let F : ℝ := 2^(350+26*j)
  let C : ℝ := 2^(j+13)
  let b : ℝ := (dyBase k j:ℝ)^3
  have hR : 0<R := by unfold R dyN; positivity
  have hF : 0<F := by unfold F; positivity
  have hC : 0<C^23 := by unfold C; positivity
  have hf : F*b = C^23*R := by
    have h := dy_base_cubed_mul k j hj
    have h' : b * 2^(3*(j+17))=R := by dsimp [b,R]; exact_mod_cast h
    have hexp : 350+26*j = (j+13)*23 + 3*(j+17) := by omega
    calc
      F*b = ((2:ℝ)^((j+13)*23)*2^(3*(j+17)))*b := by unfold F; rw [hexp,pow_add]
      _ = C^23*(b*2^(3*(j+17))) := by unfold C; rw [pow_mul]; ring
      _ = C^23*R := by rw [h']
  have hs : b*(V:ℝ)^23 ≤ C^23*(U:ℝ)^24 := by
    dsimp [b,C]
    exact_mod_cast hstep
  have hw := mul_le_mul_of_nonneg_left hs hF.le
  rw [← mul_assoc, hf, mul_left_comm F] at hw
  have he : (R*(V:ℝ)^23) ≤ F*(U:ℝ)^24 := by
    apply le_of_mul_le_mul_left ?_ hC
    simpa only [mul_assoc] using hw
  have hExp : Real.exp (-(350+26*(j:ℝ))*Real.log 2)=F⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    have he' : Real.exp (((350+26*j:ℕ):ℝ)*Real.log 2)=F := by
      unfold F
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    push_cast at he'
    rw [he']
  change ((V:ℝ)/R)^23 * _ ≤ ((U:ℝ)/R)^24
  rw [hExp, div_pow, div_pow, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hR _) hF) (pow_pos hR _)).2
  rw [show R^24=R^23*R by ring]
  calc
    (V:ℝ)^23*(R^23*R) = R^23*(R*(V:ℝ)^23) := by ring
    _ ≤ R^23*(F*(U:ℝ)^24) := mul_le_mul_of_nonneg_left he (pow_nonneg hR.le 23)
    _ = (U:ℝ)^24*(R^23*F) := by ring

end CubeWalkCoverage

end CubeFlatUnit106

/- local dependency: CubePositive -/
section CubeFlatUnit107

open Filter
namespace CubeWalkCoverage
open CubeWalkBudget OMA.S_oeis_a379854

set_option maxHeartbeats 650000 in
private noncomputable def u (k K j : ℕ) : ℝ :=
  ((localVisits K (dyCenter k j) (dyMargin k j)).card:ℝ)/(dyN k:ℝ)^3

set_option maxHeartbeats 650000 in
/-- A positive proportion of integers of the fixed interior band are
visited along a cofinal family of record scales. -/
theorem positive_visits_on_dyadic_scales :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ k : ℕ in atTop, ∃ K : ℕ,
      radius K ≤ 9*(dyN k)^3 ∧
      d*(dyN k:ℝ)^3 ≤
        (((visitSet K).filter fun z : ℤ =>
          5*(dyN k:ℤ)^3 ≤ z ∧ z ≤ 6*(dyN k:ℤ)^3).card:ℝ) := by
  let A : ℝ := (350/24)*Real.log 2
  let B : ℝ := (26/24)*Real.log 2
  let d : ℝ := Real.exp (-(24*A+552*B)-1)
  refine ⟨d,Real.exp_pos _,?_⟩
  filter_upwards [dy_initial_log_eventually] with k hk
  let N := dyN k
  have hN : 150 ≤ N := by
    unfold N dyN
    exact (by decide : 150 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hNp : 0<N := by omega
  have hR : 0 < (N:ℝ)^3 := pow_pos (by exact_mod_cast hNp) _
  have hRz : 0 ≤ (N:ℤ)^3 := pow_nonneg (Int.natCast_nonneg _) _
  obtain ⟨K,hK,hnet⟩ := bounded_anchor_net N hN
  let V := fun j => localVisits K (dyCenter k j) (dyMargin k j)
  have hnon (j : ℕ) (hj:j ≤ k) : (V j).Nonempty := by
    obtain ⟨hli,hui⟩ := dy_interval_inside k j hj
    have hW : 0 ≤ dyMargin k j := mul_nonneg (by decide : (0:ℤ) ≤ 4) (Int.natCast_nonneg _)
    obtain ⟨y,hy,hya⟩ := hnet (dyCenter k j)
      (by change 3*(N:ℤ)^3 ≤ _; change 5*(N:ℤ)^3 ≤ _ at hli; linarith only [hli,hW,hRz])
      (by change _ ≤ 7*(N:ℤ)^3; change _ ≤ 6*(N:ℤ)^3 at hui; linarith only [hui,hW,hRz])
    have h := dy_width_absorbs k j hj
    have h' : (147:ℤ)*(N:ℤ)^2 ≤ (dyWidth k j:ℤ) := by
      change 147*(dyN k:ℤ)^2 ≤ _
      exact_mod_cast h
    exact ⟨y, Finset.mem_filter.mpr ⟨hy,hya.trans (by unfold dyMargin; linarith only [h'])⟩⟩
  have hpos : ∀ j ≤ k, 0<u k K j := by
    intro j hj
    change 0 < ((V j).card:ℝ)/(N:ℝ)^3
    have hp : 0 < (V j).card := Finset.card_pos.mpr (hnon j hj)
    exact div_pos (by exact_mod_cast hp) hR
  have hbase : 1/((N:ℝ)^3) ≤ u k K k := by
    change 1/(N:ℝ)^3 ≤ ((V k).card:ℝ)/(N:ℝ)^3
    have hp : 1 ≤ (V k).card := Finset.card_pos.mpr (hnon k le_rfl)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp) hR.le
  have hstep (j : ℕ) (hj : j<k) :
      (u k K (j+1))^23*Real.exp (-24*(A+B*j)) ≤ (u k K j)^24 := by
    have hj' := hj.le
    obtain ⟨hB,hL,_⟩ := dy_bd k j hj'
    obtain ⟨hl,hh⟩ := dy_interval_inside k j hj'
    let M := (dyCenter k j+dyMargin k j).toNat
    have hD : 0 ≤ dyMargin k j := mul_nonneg (by decide : (0:ℤ) ≤ 4) (Int.natCast_nonneg _)
    have hcenter : 0 ≤ dyCenter k j := by change 5*(N:ℤ)^3 ≤ _ at hl; linarith only [hl,hD,hRz]
    have hMc : (M:ℤ)=dyCenter k j+dyMargin k j :=
      Int.toNat_of_nonneg (add_nonneg hcenter hD)
    have hVm : ∀ y ∈ V (j+1), M<y.natAbs := by
      intro y hy
      obtain ⟨hlo,hhi⟩ := abs_le.mp (Finset.mem_filter.mp hy).2
      have ho := dy_interval_order k j hj
      have hy0 : 0 ≤ y := by rw [← hMc] at ho; omega
      rw [← Int.ofNat_lt, Int.natCast_natAbs, abs_of_nonneg hy0,hMc]
      omega
    have hAmpl := visited_density_amplification N K (dyLength k j) (dyBase k j) M
      (dyCenter k j) (dyMargin k j) (dyWidth k j:ℤ) (by omega) hK
      (by rw [abs_of_nonneg hcenter]; change _ ≤ 7*(N:ℤ)^3; change _ ≤ 6*(N:ℤ)^3 at hh; linarith only [hh,hD,hRz])
      (by exact_mod_cast (show 0<dyWidth k j from pow_pos (by decide : 0<(2:ℕ)) _))
      (dy_interval_fits_window k j hj')
      (by rw [abs_of_nonneg hcenter,hMc]) hL hB (dy_base_mul k j hj').le
      (V (j+1)) (Finset.filter_subset _ _) (hnon _ hj) hVm
    have hCnt := dy_count k j hj'
    have hm := hAmpl.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left hCnt 23))
    have hr := dy_real_amplification k j (V j).card (V (j+1)).card hj' hm
    have he : -24*(A+B*j)=-(350+26*(j:ℝ))*Real.log 2 := by dsimp [A,B]; ring
    simpa only [he,u,V] using hr
  have hd := visitsDensity_of_power_chain (u k K) A B ((N:ℝ)^3)
    (by dsimp [A]; positivity) (by dsimp [B]; positivity) hR k hpos hbase hk hstep
  have hmul : d*(N:ℝ)^3 ≤ ((V 0).card:ℝ) := (le_div_iff₀ hR).mp hd
  refine ⟨K,hK,hmul.trans ?_⟩
  exact_mod_cast Finset.card_le_card (show V 0 ⊆ _ from by
    intro y hy
    obtain ⟨hm,hdist⟩ := Finset.mem_filter.mp hy
    obtain ⟨ha,hb⟩ := abs_le.mp hdist
    obtain ⟨hl,hu⟩ := dy_interval_inside k 0 (Nat.zero_le k)
    have hlo : 5*(dyN k:ℤ)^3 ≤ y := by omega
    have hhi : y ≤ 6*(dyN k:ℤ)^3 := by omega
    exact Finset.mem_filter.mpr ⟨hm, by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using And.intro hlo hhi⟩)

end CubeWalkCoverage

end CubeFlatUnit107

/- local dependency: CubeCofinalBridge -/
section CubeFlatUnit108

namespace CubeWalkCoverage
open OMA.S_oeis_a379854 Filter

noncomputable def dyBand (k : ℕ) : Finset ℤ :=
  (Finset.Icc (5*(dyN k:ℤ)^3) (6*(dyN k:ℤ)^3))

/-- The analytic interface may lie on the cofinal dyadic scales rather than
be proved redundantly on all positive integers. -/
def SmallGapDyadic : Prop :=
  ∀ z : ℤ, omitted z → ∀ d : ℕ, 0<d → ∀ k₀ : ℕ,
    ∃ k M e : ℕ, k₀ ≤ k ∧ (2*d)*(2*M+1) ≤ dyN k ^3 ∧
      (2*d)*e < dyN k ^3 ∧
      ((dyBand k) \ neighborCover M (dyBand k)).card ≤ e

theorem cofinal_main_of_small_gap (hgap : SmallGapDyadic) :
    ∀ z : ℤ, ∃ n : ℕ, z ∈ terms n := by
  intro z
  by_contra h
  have hz : omitted z := fun n h' => h ⟨n,h'⟩
  obtain ⟨δ,hδ,hev⟩ := positive_visits_on_dyadic_scales
  obtain ⟨d,hd⟩ := exists_nat_ge (1/δ)
  have hrd : 1 ≤ (d:ℝ)*δ := (div_le_iff₀ hδ).mp hd
  have hdp : 0 < d := by
    by_contra! h0
    have hd0 : d=0 := Nat.eq_zero_of_le_zero h0
    norm_num [hd0] at hrd
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 hev
  obtain ⟨k,M,e,hkk,hM,he,hu⟩ := hgap z hz d hdp k₀
  obtain ⟨n,_,hv⟩ := hk₀ k hkk
  let V := (visitSet n).filter (fun y:ℤ => 5*(dyN k:ℤ)^3 ≤ y ∧ y ≤ 6*(dyN k:ℤ)^3)
  have hcast : (dyN k:ℝ)^3 ≤ (d:ℝ)*(V.card:ℝ) := calc
    _ = 1*(dyN k:ℝ)^3 := (one_mul _).symm
    _ ≤ ((d:ℝ)*δ)*(dyN k:ℝ)^3 :=
      mul_le_mul_of_nonneg_right hrd (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (d:ℝ)*(δ*(dyN k:ℝ)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  have hN : dyN k ^3 ≤ d*V.card := by exact_mod_cast hcast
  have hbig : 2*M+1+e < V.card := by
    by_contra! hn
    have hx := Nat.mul_le_mul_left (2*d) hn
    have hs := Nat.mul_le_mul_left 2 hN
    rw [Nat.mul_add] at hx
    rw [← Nat.mul_assoc] at hs
    omega
  have hi : V=(visitSet n)∩dyBand k := by
    ext y
    change y ∈ (visitSet n).filter _ ↔ y ∈ (visitSet n) ∩ Finset.Icc _ _
    rw [Finset.mem_filter,Finset.mem_inter,Finset.mem_Icc]
  rw [hi] at hbig
  exact finite_contradiction M n e (dyBand k) hu hbig

end CubeWalkCoverage

end CubeFlatUnit108

/- local dependency: CubeFourierDyadicBridge -/
section CubeFlatUnit109

/-! Actual Fourier-coverage conclusion on a cofinal dyadic subsequence.
    The only outside mathematical input is explicitly H2. -/

namespace CubeFourierDyadicBridge

open Finset CubeWalkCoverage CubeFourierCoverage CubeFourierUniformModel

set_option maxHeartbeats 1000000 in
noncomputable def omissionSource (H : ℕ) : Finset ℤ := by
  classical
  exact (Icc (-(H : ℤ)) (H : ℤ)).filter omitted

set_option maxHeartbeats 1000000 in
/-- The H2 input. The density lower constant is independent of the fixed modulus;
    the scale threshold is allowed to depend on it. -/
def UniformResidueOmissions : Prop :=
  ∀ z : ℤ, omitted z → ∃ δ : ℝ, 0 < δ ∧
    ∀ Q : ℕ, 0 < Q → ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ r : ZMod Q,
      δ*(H : ℝ)/(Q : ℝ) ≤
        (((omissionSource H).filter fun x : ℤ => (x : ZMod Q)=r).card : ℝ)

set_option maxHeartbeats 1000000 in
theorem aligned_scale (j : ℕ) : dyN (10*j+5) = (2^(j+1) : ℕ)^40 := by
  unfold dyN
  rw [← pow_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem source_card_bound (H : ℕ) : (omissionSource H).card ≤ 2*H+1 := by
  classical
  unfold omissionSource
  apply (card_filter_le _ _).trans
  have hc := @Int.card_Icc (-(H : ℤ)) (H : ℤ)
  have h : (Icc (-(H : ℤ)) (H : ℤ)).card = 2*H+1 := by
    rw [hc]
    omega
  rw [h]

set_option maxHeartbeats 1000000 in
theorem source_member (H : ℕ) {x : ℤ} (hx : x ∈ omissionSource H) :
    (-(H : ℤ) ≤ x ∧ x ≤ (H : ℤ)) ∧ omitted x := by
  classical
  simpa only [omissionSource,mem_filter,mem_Icc] using hx

set_option maxHeartbeats 1000000 in
theorem source_cover_subset (H k : ℕ) :
    cubeCover (omissionSource H) (dyBand k) (dyN k) ⊆ neighborCover H (dyBand k) := by
  classical
  intro y hy
  obtain ⟨hyJ,⟨x,hx,j,hj,hEq⟩⟩ := mem_filter.mp hy
  obtain ⟨⟨hx₁,hx₂⟩,hxO⟩ := source_member H hx
  have hN : 0 < dyN k := by unfold dyN; exact pow_pos (by decide) _
  have hc : 0 < dyN k+j := Nat.add_pos_left hN _
  have hpos : (0:ℤ) ≤ ((dyN k+j : ℕ):ℤ)^3 := pow_nonneg (Int.natCast_nonneg _) _
  have ha : x.natAbs ≤ H := by omega
  apply mem_filter.mpr
  refine ⟨hyJ,x,ha,hxO,dyN k+j,hc,?_⟩
  rw [← hEq,abs_of_nonneg hpos]

set_option maxHeartbeats 1000000 in
theorem source_scale (d H₀ M : ℕ) (hd : 0 < d) (hM : (32*d)*(H₀+1) ≤ M) :
    ∃ H : ℕ, H₀ ≤ H ∧ H ≤ M ∧ (2*d)*(2*H+1) ≤ M ∧
      (M : ℝ) ≤ 64*(d : ℝ)*(H : ℝ) := by
  let C : ℕ := 32*d
  let H : ℕ := M/C
  have hC : 0 < C := Nat.mul_pos (by decide) hd
  have hH0 : H₀+1 ≤ H := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    simpa only [C,mul_comm] using hM
  have hHp : 1 ≤ H := by omega
  have hupper : H*C ≤ M := Nat.div_mul_le_self _ _
  have hlower : M < (H+1)*C := (Nat.div_lt_iff_lt_mul hC).mp (by change H < H+1; omega)
  have hC1 : 1 ≤ C := hC
  have hHC : H ≤ H*C := by simpa only [mul_one] using Nat.mul_le_mul_left H hC1
  have hH : H ≤ M := hHC.trans hupper
  have hsmall : (2*d)*(2*H+1) ≤ H*C := by
    have hp : (d : ℝ) ≤ (d : ℝ)*(H : ℝ) := by
      have hh : (1:ℝ) ≤ H := by exact_mod_cast hHp
      nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)]
    have he : (2*(d : ℝ))*(2*(H : ℝ)+1) ≤ (H : ℝ)*(32*(d : ℝ)) := by nlinarith
    dsimp [C]
    exact_mod_cast he
  refine ⟨H,by omega,hH,hsmall.trans hupper,?_⟩
  have hlow' : (M : ℝ) < ((H : ℝ)+1)*(32*(d : ℝ)) := by exact_mod_cast hlower
  have hHp' : (1:ℝ) ≤ H := by exact_mod_cast hHp
  have hright := mul_le_mul_of_nonneg_right hHp' (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (Nat.cast_nonneg d))
  nlinarith

set_option maxHeartbeats 1000000 in
theorem smallGapDyadic_of_H2 (h₂ : UniformResidueOmissions) : SmallGapDyadic := by
  classical
  intro z hz d hd k₀
  obtain ⟨δ,hδ,h₂⟩ := h₂ z hz
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let c₀ : ℝ := δ/(768*(d : ℝ))
  let ε : ℝ := c₀/(4*(d : ℝ))
  have hc₀ : 0 < c₀ := div_pos hδ (mul_pos (by norm_num) hd')
  have hε : 0 < ε := div_pos hc₀ (mul_pos (by norm_num) hd')
  obtain ⟨Q,hQi,T₀,hT₀,hFourier⟩ := uniform_positive_model ε hε
  letI : NeZero Q := hQi
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨H₀,hcount⟩ := h₂ Q hQ
  let j := k₀+T₀+(32*d)*(H₀+1)
  let T : ℕ := 2^(j+1)
  let k := 10*j+5
  let N := dyN k
  let M := N^3
  have hN : 0 < N := by unfold N dyN; exact pow_pos (by decide) _
  have hM' : 0 < M := pow_pos hN _
  have hTN : N=T^40 := aligned_scale j
  have hMT : M=T^120 := calc
    M = N^3 := rfl
    _ = (T^40)^3 := congrArg (fun t : ℕ => t^3) hTN
    _ = T^120 := (pow_mul T 40 3).symm
  have hjT : j ≤ T :=
    (Nat.le_succ j).trans (Nat.lt_two_pow_self (n := j+1)).le
  have hTM : T ≤ M := by
    rw [hMT]
    have hT1 : 1 ≤ T := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _)
    simpa only [pow_one] using Nat.pow_le_pow_right hT1 (show 1 ≤ 120 by decide)
  have hT : T₀ ≤ T := (by dsimp [j]; omega : T₀ ≤ j).trans hjT
  have hs : (32*d)*(H₀+1) ≤ M := (by dsimp [j]; omega :
    (32*d)*(H₀+1) ≤ j).trans (hjT.trans hTM)
  obtain ⟨H,hH₀,hHM,hsize,hHM'⟩ := source_scale d H₀ M hd hs
  let U := omissionSource H
  let J := dyBand k
  let e := (J \ cubeCover U J N).card
  have hMr : (0:ℝ) < M := by exact_mod_cast hM'
  have hM_r : (M : ℝ) = (N : ℝ)^3 := by simp only [M,Nat.cast_pow]
  have hLambda : 0 ≤ δ*(H : ℝ)/(Q : ℝ) :=
    div_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg _)) hQr.le
  have hF (α : ℝ) :
      ‖CubeFourierMinorArcDecay.intervalAmplitude N α -
        CubeFourierModelArcs.modelAmplitude Q M α‖ ≤ ε := by
    rw [hTN,hMT]
    exact (hFourier T hT α).le
  have hJ (y : ℤ) (hy : y ∈ J) : 5*(N : ℤ)^3 ≤ y ∧ y ≤ 6*(N : ℤ)^3 := by
    exact mem_Icc.mp hy
  have hCov := finite_cube_coverage N Q hN U J H hHM
    (fun x hx => (source_member H hx).1) hJ
    (δ*(H : ℝ)/(Q : ℝ)) ε hLambda hε.le (hcount H hH₀) hF
  have hUH : U.card ≤ M := by
    refine (source_card_bound H).trans ?_
    have hs' : 2*H+1 ≤ (2*d)*(2*H+1) := by
      have hh : 1 ≤ 2*d := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right (2*H+1) hh
    exact hs'.trans hsize
  have hD₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hUH' : (U.card : ℝ) ≤ M := by exact_mod_cast hUH
  have hCov₂ : (e : ℝ)*(((δ*(H : ℝ)/(Q : ℝ))*(Q : ℝ))/(12*(M : ℝ)))^2 ≤
      ε^2*(U.card : ℝ) := by rw [hM_r]; exact hCov
  have hgap := CubeFourierGapArithmetic.small_real_gap
    δ (d : ℝ) (Q : ℝ) (H : ℝ) (M : ℝ) (e : ℝ) (U.card : ℝ)
    hδ hD₁ hQr hMr (Nat.cast_nonneg e) hHM' hUH' hCov₂
  have hE'' : (2*d)*e < M := by exact_mod_cast hgap
  refine ⟨k,H,e,by dsimp [k,j]; omega,hsize,hE'',?_⟩
  exact card_le_card (sdiff_subset_sdiff (subset_rfl) (source_cover_subset H k))

set_option maxHeartbeats 1000000 in
theorem exact_cubic_walk_of_H2 (h₂ : UniformResidueOmissions) :
    ∀ z : ℤ, ∃ n : ℕ, z ∈ OMA.S_oeis_a379854.terms n :=
  cofinal_main_of_small_gap (smallGapDyadic_of_H2 h₂)

end CubeFourierDyadicBridge

end CubeFlatUnit109

/- local dependency: CubeOmissionMarkovNormalized -/
section CubeFlatUnit110

/-! Translate the two remaining geometric H2 inputs into the exact
uniform residue-density hypothesis used by the verified H3 endpoint. -/
namespace CubeOmissionMarkovNormalized

open Finset CubeOmissionMarkovTransfer CubeOmissionMarkovKernel
  CubeOmissionMarkovMixing CubeFourierDyadicBridge CubeWalkCoverage
open scoped BigOperators

noncomputable def density (Q H : ℕ) (r : ZMod Q) : ℝ :=
  (Q : ℝ)*(((omissionSource H).filter fun x : ℤ => (x : ZMod Q)=r).card : ℝ)/(2*(H : ℝ)+1)

theorem density_nonneg (Q H : ℕ) (r : ZMod Q) : 0 ≤ density Q H r := by
  unfold density
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

theorem density_sum (Q H : ℕ) [NeZero Q] :
    (∑ r : ZMod Q, density Q H r) =
      (Q : ℝ)*((omissionSource H).card : ℝ)/(2*(H : ℝ)+1) := by
  have hc : ((omissionSource H).card : ℝ) =
      ∑ r : ZMod Q, (((omissionSource H).filter fun x : ℤ => (x : ZMod Q)=r).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise
      (s := omissionSource H) (t := (univ : Finset (ZMod Q)))
      (f := fun x : ℤ => (x : ZMod Q)) (fun _ _ => mem_univ _))
  simp_rw [density, ← sum_div, ←mul_sum, ← hc]

/-- Global positive omitted fraction, normalized by the whole interval
length. Formally unrelated to the residue block recurrence below. -/
def PositiveGlobalOmissions : Prop :=
  ∀ z : ℤ, omitted z → ∃ δ : ℝ, 0 < δ ∧ ∃ H₀ : ℕ, ∀ H ≥ H₀,
    δ*(2*(H : ℝ)+1) ≤ ((omissionSource H).card : ℝ)

/-- Geometry: a single finite list of common block weights works
simultaneously for every residue target at each large parent scale. -/
def OmissionWeightedRecurrence : Prop :=
  ∀ z : ℤ, omitted z → ∀ Q : ℕ, ∀ hQ : NeZero Q,
      WeightedRecurrence (@average Q hQ) (density Q)

theorem uniform_residues_of_global_and_recurrence
    (hglobal : PositiveGlobalOmissions) (hrec : OmissionWeightedRecurrence) :
    UniformResidueOmissions := by
  intro z hz
  obtain ⟨δ,hδ,H₀,hH₀⟩ := hglobal z hz
  refine ⟨δ/4,by positivity,?_⟩
  intro Q hQ
  let hQi : NeZero Q := ⟨hQ.ne'⟩
  letI := hQi
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hm (H : ℕ) (hH : H₀ ≤ H) : δ*(Q : ℝ) ≤ ∑ r : ZMod Q,density Q H r := by
    rw [density_sum Q H]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*(H : ℝ)+1)).mpr
    exact (show δ*(Q : ℝ)*(2*(H : ℝ)+1) ≤ (Q : ℝ)*((omissionSource H).card : ℝ) from
      calc
        _ = (Q : ℝ)*(δ*(2*(H : ℝ)+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hH₀ H hH) hQr.le)
  obtain ⟨H₁,hH₁⟩ := eventual_uniform_residue_floor Q (density Q) δ hδ
    (density_nonneg Q) ⟨H₀,hm⟩ (hrec z hz Q hQi)
  refine ⟨H₁,?_⟩
  intro H hH r
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(H : ℝ)+1)).mp
    (show δ/4 ≤ (Q : ℝ)*(((omissionSource H).filter fun x : ℤ => (x : ZMod Q)=r).card : ℝ)/
      (2*(H : ℝ)+1) from hH₁ H hH r)
  apply (div_le_iff₀ hQr).mpr
  have hmul := mul_le_mul_of_nonneg_left
    (show (H : ℝ) ≤ 2*(H : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) H])
    (div_nonneg hδ.le (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_comm (Q : ℝ)] at h
  exact hmul.trans h

theorem cubic_walk_of_geometry
    (hglobal : PositiveGlobalOmissions) (hrec : OmissionWeightedRecurrence) :
    ∀ z : ℤ, ∃ n : ℕ, z ∈ OMA.S_oeis_a379854.terms n :=
  exact_cubic_walk_of_H2 (uniform_residues_of_global_and_recurrence hglobal hrec)

end CubeOmissionMarkovNormalized

end CubeFlatUnit110

/- local dependency: CubeResidueAdapter -/
section CubeFlatUnit111

namespace CubeResidueGeometry
open CubeWalkCoverage CubeOmissionMarkovNormalized CubeOmissionMarkovTransfer
  CubeOmissionMarkovKernel CubeFourierDyadicBridge

private theorem densities_equal (q n : ℕ) [NeZero q] :
    D q n = density q n := by
  funext z
  rfl

private theorem averages_equal (q : ℕ) [NeZero q] (v : ZMod q → ℝ) :
    Mix q v = average q v := by
  rfl

theorem actual_omission_weighted_recurrence : OmissionWeightedRecurrence := by
  intro z hz Q qh
  letI : NeZero Q := qh
  exact weightedRecurrence_interface Q (average Q) (density Q)
    (fun f => (averages_equal Q f).symm) (fun n => (densities_equal Q n).symm)

end CubeResidueGeometry

end CubeFlatUnit111

/- local dependency: CubeWalkCombined -/
section CubeFlatUnit112

namespace CubeWalkCoverage
open Filter CubeOmissionMarkovNormalized CubeResidueGeometry CubeFourierDyadicBridge

theorem positive_global_omissions : PositiveGlobalOmissions := by
  intro z hz
  obtain ⟨δ,hδ,hev⟩ := omissions_total_density_positive hz
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.1 hev
  exact ⟨δ,hδ,H₀,fun H hH => hH₀ H hH⟩

/-- The exact registered integer cubic-walk assertion, through independently
checked visit, total-omission, residue, and Fourier components. -/
theorem actual_cubic_walk_covers_every_integer :
    ∀ z : ℤ, ∃ n : ℕ, z ∈ OMA.S_oeis_a379854.terms n :=
  cubic_walk_of_geometry positive_global_omissions actual_omission_weighted_recurrence

end CubeWalkCoverage

end CubeFlatUnit112

/-- Exact registered theorem, bound to the official statement type. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a379854.main := by
  exact CubeWalkCoverage.actual_cubic_walk_covers_every_integer
