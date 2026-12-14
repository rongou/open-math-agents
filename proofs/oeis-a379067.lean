import OMAStatements.S_oeis_a379067

/-
The compressed square-jump walk and finite certificates come from the
formalization of A379059. The band transitions track the sharper index
error needed for the smallest missing positive integer.
-/


namespace A379059.FrontierEstimate

open Filter OMA.S_oeis_a379067

private theorem tab_mono {i j : ℕ} (h : i ≤ j) : tab i ⊆ tab j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih =>
    intro z hz
    rw [tab]
    exact List.mem_append_left _ (ih hz)

private theorem list_bound (l : List ℤ) : ∃ M : ℕ, ∀ z ∈ l, z.natAbs ≤ M := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons z l ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨max z.natAbs M, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_max_left _ _
    · exact (hM _ hw).trans (le_max_right _ _)

private theorem mex_spec (n : ℕ) :
    0 < a n ∧ (a n : ℤ) ∉ tab n ∧ ∀ x, 0 < x → x < a n → (x : ℤ) ∈ tab n := by
  let S := {m : ℕ | 0 < m ∧ (m : ℤ) ∉ tab n}
  obtain ⟨M,hM⟩ := list_bound (tab n)
  have he : M+1 ∈ S := by
    refine ⟨by omega, ?_⟩
    intro hm
    have hb := hM _ hm
    rw [Int.natAbs_natCast] at hb
    omega
  have h := Nat.sInf_mem ⟨_,he⟩
  change 0 < a n ∧ (a n : ℤ) ∉ tab n at h
  refine ⟨h.1,h.2,?_⟩
  intro x hx hlt
  by_contra hn
  exact (not_le_of_gt hlt) (Nat.sInf_le (show x ∈ S from ⟨hx,hn⟩))

private theorem filled (hh : ∀ x : ℕ, 0 < x → ∃ k, ((x : ℤ) ∈ tab k ∧ ∀ j < k, (x : ℤ) ∉ tab j)) (X : ℕ) :
    ∃ N : ℕ, ∀ x, 0 < x → x ≤ X → (x : ℤ) ∈ tab N := by
  induction X with
  | zero => exact ⟨0, fun x hp hx => (by omega : False).elim⟩
  | succ X ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨k,hk⟩ := hh (X+1) (by omega)
    refine ⟨max N k, ?_⟩
    intro x hp hx
    by_cases h : x ≤ X
    · exact tab_mono (le_max_left _ _) (hN x hp h)
    · have he : x = X+1 := by omega
      subst x
      exact tab_mono (le_max_right _ _) hk.1

private theorem upper_from_indices
    (hh : ∀ x : ℕ, 0 < x → ∃ k, ((x : ℤ) ∈ tab k ∧ ∀ j < k, (x : ℤ) ∉ tab j))
    (hb : ∀ c : ℝ, 1 < c → ∃ X : ℕ, ∀ x ≥ X, ∀ k, ((x : ℤ) ∈ tab k ∧ ∀ j < k, (x : ℤ) ∉ tab j) →
      |(k : ℝ) - 2 * x| ≤ c * Real.sqrt (2 * x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |(a n : ℝ) - (n : ℝ)/2| / Real.sqrt n ≤ 1/2 + ε := by
  let c : ℝ := 1 + ε
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨X,hX⟩ := hb c (by dsimp [c]; linarith)
  obtain ⟨N,hN⟩ := filled hh (max 1 X)
  obtain ⟨M,hM⟩ := exists_nat_gt ((c*(c+2)+2)/ε)
  filter_upwards [eventually_ge_atTop (max N (max 1 (M^2)))] with n hn
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hMn : M^2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let f := a n
  obtain ⟨hf,hfree,hsmall⟩ := mex_spec n
  have hfilled : max 1 X < f := by
    by_contra! hle
    exact hfree (tab_mono hNn (hN f hf hle))
  have hf' : 0 < f-1 := by omega
  obtain ⟨k,hk⟩ := hh f hf
  obtain ⟨j,hj⟩ := hh (f-1) hf'
  have hnk : n < k := by
    by_contra! hle
    exact hfree (tab_mono hle hk.1)
  have hjn : j ≤ n := by
    by_contra! hlt
    exact hj.2 n hlt (hsmall (f-1) hf' (by omega))
  have hkB := hX f (by omega) k hk
  have hjB := hX (f-1) (by omega) j hj
  have hfcast : ((f-1 : ℕ) : ℝ) = (f : ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ f)]; norm_num
  rw [hfcast] at hjB
  have hcastJ : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hcastK : (n : ℝ) ≤ k := by exact_mod_cast hnk.le
  let t := Real.sqrt (2*(f : ℝ))
  let s := Real.sqrt (n : ℝ)
  have hts : t^2 = 2*(f : ℝ) := Real.sq_sqrt (by positivity)
  have hss : s^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by
    have hh := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
    simpa [s] using hh
  have hsM : (M : ℝ) ≤ s := by
    have hh := Real.sqrt_le_sqrt (show (M : ℝ)^2 ≤ n by exact_mod_cast hMn)
    simpa [s, Real.sqrt_sq (Nat.cast_nonneg M : (0 : ℝ) ≤ M)] using hh
  have hroots : Real.sqrt (2*((f : ℝ)-1)) ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hl := (abs_le.mp hkB).2
  have hu := (abs_le.mp hjB).1
  have hprod := mul_le_mul_of_nonneg_left hroots hc.le
  have hD : |2*(f : ℝ)-(n : ℝ)| ≤ c*t+2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hts' : t ≤ s+c+2 := by
    by_contra! ht
    have hupper := (abs_le.mp hD).2
    have hmul := mul_pos (show 0 < t-s-c-2 by linarith) (show 0 < t+s by linarith)
    nlinarith only [hupper, hmul, hts, hss, hs1, ht0, mul_nonneg hc.le hs0]
  have hct := mul_le_mul_of_nonneg_left hts' hc.le
  have hMs : (c*(c+2)+2)/ε < s := hM.trans_le hsM
  have hεs := (div_lt_iff₀ hε).mp hMs
  have hlast : |2*(f : ℝ)-(n : ℝ)| ≤ (1+2*ε)*s := by
    dsimp [c] at hct hD hεs
    nlinarith only [hct,hD,hεs]
  have heq : |2*(f : ℝ)-(n : ℝ)| = 2*|(f : ℝ)-(n : ℝ)/2| := by
    rw [show 2*(f : ℝ)-(n : ℝ) = 2*((f : ℝ)-(n : ℝ)/2) by ring, abs_mul]; norm_num
  rw [heq] at hlast
  change |(f : ℝ)-(n : ℝ)/2| / s ≤ 1/2+ε
  rw [div_le_iff₀ (by linarith : 0 < s)]
  linarith

private theorem lower_from_crossing (h : ∀ R : ℕ, ∃ r n : ℕ, R ≤ r ∧ |(n : ℤ) - ((r : ℤ)^2 + r)| ≤ 40 ∧
    (|2 * (a n : ℤ) - (r : ℤ)^2| ≤ 44 ∨
     |2 * (a n : ℤ) - ((r : ℤ) + 1)^2| ≤ 44)) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, 1/2 - ε ≤ |(a n : ℝ) - (n : ℝ)/2| / Real.sqrt n := by
  apply frequently_atTop.2
  intro N
  by_cases he : (1/2 : ℝ) ≤ ε
  · exact ⟨N,le_rfl, (by linarith : 1/2-ε ≤ 0).trans (by positivity)⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (161 / (2*ε))
  obtain ⟨r,n,hr,hn,hf⟩ := h (M+N+100)
  have hrM : (M : ℝ) ≤ r := by exact_mod_cast (show M ≤ r by omega)
  have hrN : (N : ℤ)+100 ≤ r := by exact_mod_cast (show N+100 ≤ r by omega)
  have hnB := abs_le.mp hn
  have hr0 : (100 : ℤ) ≤ r := by omega
  have hrSq : (r : ℤ) ≤ (r : ℤ)^2 := by nlinarith only [hr0, sq_nonneg ((r : ℤ)-1)]
  have hnN : N ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : (r : ℤ)-84 ≤ |2*(a n : ℤ)-(n : ℤ)| := by
    have hlow := neg_abs_le (2*(a n : ℤ)-(n : ℤ))
    have hhigh := le_abs_self (2*(a n : ℤ)-(n : ℤ))
    rcases hf with hf | hf
    · have hh := abs_le.mp hf
      omega
    · rw [show ((r : ℤ)+1)^2 = (r : ℤ)^2+2*r+1 by ring] at hf
      have hh := abs_le.mp hf
      omega
  have hnHi : (n : ℝ) ≤ (r : ℝ)^2+(r : ℝ)+40 := by
    have hh : (n : ℤ) ≤ (r : ℤ)^2+r+40 := by omega
    exact_mod_cast hh
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hroot : Real.sqrt n ≤ (r : ℝ)+41 := by
    have hh := Real.sqrt_le_sqrt (show (n : ℝ) ≤ ((r : ℝ)+41)^2 by nlinarith only [hnHi,hrR])
    simpa only [Real.sqrt_sq (show (0 : ℝ) ≤ (r : ℝ)+41 by positivity)] using hh
  have hD' : (r : ℝ)-84 ≤ |2*(a n : ℝ)-(n : ℝ)| := by exact_mod_cast hD
  have hcoef : 0 ≤ 1-2*ε := by linarith
  have hroot' := mul_le_mul_of_nonneg_left hroot hcoef
  have hbig := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp (hM.trans_le hrM)
  have hh : (1-2*ε)*Real.sqrt n ≤ |2*(a n : ℝ)-(n : ℝ)| := by
    nlinarith only [hD', hroot', hbig, hε]
  rw [show 2*(a n : ℝ)-(n : ℝ) = 2*((a n : ℝ)-(n : ℝ)/2) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  refine ⟨n,hnN,?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn0)]
  linarith

/-- Existence of all positive indices, with the asymptotically sharp upper bound. -/
def H1 : Prop :=
  (∀ x : ℕ, 0 < x → ∃ k, ((x : ℤ) ∈ tab k ∧ ∀ j < k, (x : ℤ) ∉ tab j)) ∧
  (∀ c : ℝ, 1 < c → ∃ X : ℕ, ∀ x ≥ X, ∀ k, ((x : ℤ) ∈ tab k ∧ ∀ j < k, (x : ℤ) ∉ tab j) →
    |(k : ℝ) - 2 * x| ≤ c * Real.sqrt (2 * x))

/-- Moments just after the first crossing of a new square root. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ r n : ℕ, R ≤ r ∧ |(n : ℤ) - ((r : ℤ)^2 + r)| ≤ 40 ∧
    (|2 * (a n : ℤ) - (r : ℤ)^2| ≤ 44 ∨
     |2 * (a n : ℤ) - ((r : ℤ) + 1)^2| ≤ 44)

theorem combine : H1 → H2 → type_of% @OMA.S_oeis_a379067.main := by
  intro h1 h2 ε hε
  exact ⟨upper_from_indices h1.1 h1.2 ε hε, lower_from_crossing h2 ε hε⟩

end A379059.FrontierEstimate

/- Distanza.lean -/

namespace A379059

/-- The nonzero square distances used by both the official rule and the checker. -/
def Jump (x y : ℤ) : Prop := x ≠ y ∧ IsSquare (y - x).natAbs

instance (x y : ℤ) : Decidable (Jump x y) := by
  unfold Jump
  infer_instance

theorem jump_iff_sq (x y : ℤ) :
    Jump x y ↔ ∃ t : ℕ, 0 < t ∧ (y = x + (t : ℤ)^2 ∨ y = x - (t : ℤ)^2) := by
  constructor
  · rintro ⟨hne, t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · by_contra! h
      have : t = 0 := by omega
      subst t
      simp at ht
      omega
    · have hcast : ((y - x).natAbs : ℤ) = (t : ℤ)^2 := by
        exact_mod_cast (show (y - x).natAbs = t^2 by simpa [pow_two] using ht)
      omega
  · rintro ⟨t, ht, h | h⟩
    all_goals
      have ht' : (0 : ℤ) < (t : ℤ) := by omega
      have hpos : (0 : ℤ) < (t : ℤ)^2 := by
        simpa [pow_two] using Int.mul_pos ht' ht'
      have hdiff : (y - x).natAbs = t^2 := by
        have hcast : ((t^2 : ℕ) : ℤ) = (t : ℤ)^2 := by simp
        omega
      exact ⟨by omega, t, by simpa [pow_two] using hdiff⟩

@[simp] theorem jump_neg (x y : ℤ) : Jump (-x) (-y) ↔ Jump x y := by
  rw [jump_iff_sq, jump_iff_sq]
  constructor <;> rintro ⟨t, ht, h | h⟩
  · exact ⟨t, ht, Or.inr (by omega)⟩
  · exact ⟨t, ht, Or.inl (by omega)⟩
  · exact ⟨t, ht, Or.inr (by omega)⟩
  · exact ⟨t, ht, Or.inl (by omega)⟩

theorem isSquare_nat_iff (d : ℕ) : IsSquare d ↔ d.sqrt * d.sqrt = d := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro h
    exact ⟨d.sqrt, h.symm⟩

def jumpCheck (x y : ℤ) : Bool :=
  x != y && let d := (y - x).natAbs; d.sqrt * d.sqrt == d

@[simp] theorem jumpCheck_eq_true (x y : ℤ) : jumpCheck x y = true ↔ Jump x y := by
  simp [jumpCheck, Jump, isSquare_nat_iff]

end A379059

/- Stato.lean -/

namespace A379059

/-- All moduli below `p` and the explicitly listed moduli are occupied.
    Centered coordinates may be negative. -/
structure Side where
  p : ℤ
  extra : List ℤ
  deriving DecidableEq, Repr

namespace Side

def occupied (s : Side) (z : ℤ) : Prop := z < s.p ∨ z ∈ s.extra

instance (s : Side) (z : ℤ) : Decidable (s.occupied z) := by
  unfold occupied
  infer_instance

def Normal (s : Side) : Prop :=
  s.extra.Nodup ∧ ∀ z ∈ s.extra, s.p < z

def mass (s : Side) : ℤ := s.p + s.extra.length

def shift (c : ℤ) (s : Side) : Side := ⟨s.p+c, s.extra.map (· + c)⟩

theorem occupied_shift (c z : ℤ) (s : Side) :
    (s.shift c).occupied (z+c) ↔ s.occupied z := by
  simp only [shift, occupied, List.mem_map]
  have hlt : z + c < s.p + c ↔ z < s.p := by omega
  have heq (w : ℤ) : w + c = z + c ↔ w = z := by omega
  simp [hlt, heq]

theorem normal_shift (c : ℤ) {s : Side} (hs : s.Normal) : (s.shift c).Normal := by
  refine ⟨hs.1.map (fun x y h => by omega), ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  have := hs.2 w hw
  change s.p + c < w + c
  omega

theorem mass_shift (c : ℤ) (s : Side) : (s.shift c).mass = s.mass + c := by
  simp [mass, shift]
  omega

theorem not_occupied_p {s : Side} (hs : s.Normal) : ¬ s.occupied s.p := by
  rintro (h | h)
  · omega
  · have := hs.2 _ h
    omega

private def insertSorted (z : ℤ) : List ℤ → List ℤ
  | [] => [z]
  | x :: xs => if z ≤ x then z :: x :: xs else x :: insertSorted z xs

private theorem insertSorted_perm (z : ℤ) (l : List ℤ) :
    (insertSorted z l).Perm (z :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    simp only [insertSorted]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap z x xs)

private theorem insertSorted_shift (c z : ℤ) (l : List ℤ) :
    insertSorted (z+c) (l.map (· + c)) = (insertSorted z l).map (· + c) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : z + c ≤ x + c ↔ z ≤ x := by omega
    by_cases hz : z ≤ x <;> simp [insertSorted, ih, h, hz]

private def fill : ℕ → ℤ → List ℤ → Side
  | 0, p, l => ⟨p, l⟩
  | n+1, p, l => if p ∈ l then fill n (p+1) (l.erase p) else ⟨p,l⟩

private theorem fill_spec (fuel : ℕ) (p : ℤ) (l : List ℤ)
    (hlen : l.length ≤ fuel) (hn : l.Nodup) (hp : ∀ z ∈ l, p ≤ z) :
    let s := fill fuel p l
    p ≤ s.p ∧ s.Normal ∧ s.mass = p + l.length ∧
      ∀ z, s.occupied z ↔ z < p ∨ z ∈ l := by
  induction fuel generalizing p l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [fill, Normal, mass, occupied]
  | succ n ih =>
    simp only [fill]
    split
    · rename_i h
      have hlen' := List.length_erase_add_one h
      have hp' (z : ℤ) (hz : z ∈ l.erase p) : p+1 ≤ z := by
        obtain ⟨hne, hz⟩ := hn.mem_erase_iff.mp hz
        have := hp z hz
        omega
      obtain ⟨hle, hnorm, hmass, hocc⟩ := ih (p+1) (l.erase p)
        (by omega) (hn.erase _) hp'
      refine ⟨by omega, hnorm, by omega, fun z => ?_⟩
      rw [hocc, hn.mem_erase_iff]
      by_cases hz : z = p
      · subst z
        simp [h] <;> omega
      · have : z < p+1 ↔ z < p := by omega
        simp [hz, this]
    · rename_i h
      refine ⟨by change p ≤ p; omega, ⟨hn, ?_⟩, rfl, fun _ => Iff.rfl⟩
      intro z hz
      have := hp z hz
      have hne : p ≠ z := fun e => h (e ▸ hz)
      change p < z
      omega

def add (s : Side) (z : ℤ) : Side :=
  fill (s.extra.length+1) s.p (insertSorted z s.extra)

private theorem insertSorted_pairwise (z : ℤ) {l : List ℤ} (h : l.Pairwise (· ≤ ·)) :
    (insertSorted z l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    by_cases hz : z ≤ x
    · rw [insertSorted, if_pos hz, List.pairwise_cons]
      exact ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hz)
        (fun hy' => by have := hx y hy'; omega), h⟩
    · rw [insertSorted, if_neg hz, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hxs⟩
      exact (List.mem_cons.mp ((insertSorted_perm z xs).mem_iff.mp hy)).elim
        (fun e => by omega) (hx y)

private theorem fill_pairwise (fuel : ℕ) (p : ℤ) {l : List ℤ} (h : l.Pairwise (· ≤ ·)) :
    (fill fuel p l).extra.Pairwise (· ≤ ·) := by
  induction fuel generalizing p l with
  | zero => exact h
  | succ fuel ih =>
    by_cases hp : p ∈ l
    · rw [fill, if_pos hp]
      exact ih (p+1) (h.sublist List.erase_sublist)
    · simpa [fill, hp] using h

theorem add_pairwise {s : Side} (hs : s.extra.Pairwise (· ≤ ·)) (z : ℤ) :
    (s.add z).extra.Pairwise (· ≤ ·) :=
  fill_pairwise _ _ (insertSorted_pairwise z hs)

private theorem fill_shift (c : ℤ) (fuel : ℕ) (p : ℤ) (l : List ℤ) :
    fill fuel (p+c) (l.map (· + c)) = (fill fuel p l).shift c := by
  induction fuel generalizing p l with
  | zero => rfl
  | succ n ih =>
    have hinj : Function.Injective (fun x : ℤ => x+c) := by
      intro x y h
      change x+c = y+c at h
      omega
    have hm : p+c ∈ l.map (· + c) ↔ p ∈ l := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨x, hx, he⟩
        rwa [hinj he] at hx
      · exact fun h => ⟨p,h,rfl⟩
    by_cases h : p ∈ l
    · simp [fill, hm, h, ← List.map_erase hinj]
      rw [show p + c + 1 = p + 1 + c by omega, ih]
    · simp [fill, hm, h, shift]

theorem add_shift (c z : ℤ) (s : Side) :
    (s.shift c).add (z+c) = (s.add z).shift c := by
  simp only [add, shift, List.length_map]
  rw [insertSorted_shift]
  exact fill_shift _ _ _ _

theorem add_spec {s : Side} {z : ℤ} (hs : s.Normal) (hz : ¬ s.occupied z) :
    s.p ≤ (s.add z).p ∧ (s.add z).Normal ∧ (s.add z).mass = s.mass+1 ∧
      ∀ w, (s.add z).occupied w ↔ w = z ∨ s.occupied w := by
  have perm := insertSorted_perm z s.extra
  have hlen := perm.length_eq
  have hnd := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => hz (.inr h), hs.1⟩)
  have hge (w : ℤ) (hw : w ∈ insertSorted z s.extra) : s.p ≤ w := by
    rcases List.mem_cons.mp (perm.mem_iff.mp hw) with rfl | hw
    · by_contra h
      exact hz (.inl (by omega))
    · have := hs.2 _ hw
      omega
  obtain ⟨hp, hn, hm, ho⟩ := fill_spec (s.extra.length+1) s.p
    (insertSorted z s.extra) (by simp at hlen; omega) hnd hge
  change s.p ≤ (s.add z).p at hp
  change (s.add z).Normal at hn
  change (s.add z).mass = _ at hm
  refine ⟨hp, hn, ?_, ?_⟩
  · simp [mass] at hlen hm ⊢
    omega
  · intro w
    rw [add, ho, perm.mem_iff, List.mem_cons]
    unfold occupied
    tauto

/-- Append occupied moduli above the modelled region. -/
def withExtras (s : Side) (l : List ℤ) : Side := ⟨s.p,s.extra ++ l⟩

theorem occupied_withExtras (s : Side) (l : List ℤ) (x : ℤ) :
    (s.withExtras l).occupied x ↔ s.occupied x ∨ x ∈ l := by
  simp [withExtras, occupied, or_assoc]

theorem normal_withExtras {s : Side} {l : List ℤ} (hs : s.Normal)
    (hl : l.Nodup) (hp : ∀ x ∈ l, s.p < x)
    (hd : ∀ x ∈ s.extra, x ∉ l) : (s.withExtras l).Normal := by
  refine ⟨List.nodup_append.mpr ⟨hs.1, hl, fun a ha b hb eq => hd a ha (eq ▸ hb)⟩, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs.2 x hx
  · exact hp x hx

theorem mass_withExtras (s : Side) (l : List ℤ) :
    (s.withExtras l).mass = s.mass + l.length := by
  simp [mass, withExtras]
  omega

private theorem insertSorted_append (z : ℤ) (l h : List ℤ)
    (hz : ∀ x ∈ h, z ≤ x) :
    insertSorted z (l ++ h) = insertSorted z l ++ h := by
  induction l with
  | nil =>
    cases h with
    | nil => rfl
    | cons x xs =>
      simp [insertSorted, hz x (by simp)]
  | cons x xs ih =>
    simp only [List.cons_append, insertSorted]
    split <;> simp [ih]

private theorem fill_append (fuel : ℕ) (p : ℤ) (l h : List ℤ)
    (hbound : ∀ x ∈ h, (fill fuel p l).p < x)
    (hlen : l.length ≤ fuel) :
    fill (fuel+h.length) p (l ++ h) = (fill fuel p l).withExtras h := by
  induction fuel generalizing p l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have hn : p ∉ h := fun hp => by have ht := hbound p hp; change p < p at ht; omega
    cases h with
    | nil => rfl
    | cons x xs => simp only [Nat.zero_add, List.length_cons, fill, List.nil_append, if_neg hn, withExtras]
  | succ fuel ih =>
    rw [show fuel+1+h.length = fuel+h.length+1 by omega]
    by_cases hm : p ∈ l
    · rw [fill, if_pos hm] at hbound
      have ha : p ∈ l ++ h := List.mem_append.mpr (Or.inl hm)
      simp only [fill, if_pos ha, if_pos hm, List.erase_append_left _ hm]
      have hlen' := List.length_erase_add_one hm
      exact ih _ _ hbound (by omega)
    · rw [fill, if_neg hm] at hbound
      have ha : p ∉ l ++ h := by
        intro hp
        rcases List.mem_append.mp hp with he | he
        · exact hm he
        · have ht := hbound _ he; change p < p at ht; omega
      simp only [fill, if_neg ha, if_neg hm, withExtras]

theorem add_withExtras {s : Side} {l : List ℤ} {z : ℤ}
    (hz : ∀ x ∈ l, z ≤ x) (hp : ∀ x ∈ l, (s.add z).p < x) :
    (s.withExtras l).add z = (s.add z).withExtras l := by
  have he := (insertSorted_perm z s.extra).length_eq
  simp only [add, withExtras, List.length_append, insertSorted_append _ _ _ hz]
  rw [show s.extra.length + l.length + 1 = s.extra.length + 1 + l.length by omega]
  exact fill_append _ _ _ _ hp (by simp at he; omega)

end Side
end A379059

/- Candidati.lean -/

namespace A379059

/-- Search increasing indices in the range [start, start+fuel). -/
def seek (test : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel+1, start =>
      if test start then some start else seek test fuel (start+1)

theorem seek_spec {test : ℕ → Bool} {fuel start i : ℕ}
    (h : seek test fuel start = some i) :
    start ≤ i ∧ i < start+fuel ∧ test i = true ∧
      ∀ j, start ≤ j → j < i → test j = false := by
  induction fuel generalizing start with
  | zero => simp [seek] at h
  | succ fuel ih =>
    cases ht : test start with
    | true =>
      simp [seek, ht] at h
      subst i
      exact ⟨by omega, by omega, ht, fun j hl hu => by omega⟩
    | false =>
      obtain ⟨hl, hu, hi, hmin⟩ := ih (by simpa [seek, ht] using h)
      refine ⟨by omega, by omega, hi, fun j hj hj' => ?_⟩
      by_cases he : j = start
      · simpa [he] using ht
      · exact hmin j (by omega) hj'

theorem seek_none {test : ℕ → Bool} {fuel start : ℕ}
    (h : seek test fuel start = none) :
    ∀ j, start ≤ j → j < start+fuel → test j = false := by
  induction fuel generalizing start with
  | zero => intro j hl hu; omega
  | succ fuel ih =>
    cases ht : test start with
    | true => simp [seek, ht] at h
    | false =>
      intro j hl hu
      by_cases he : j = start
      · simpa [he] using ht
      · exact ih (by simpa [seek, ht] using h) j (by omega) (by omega)

private def rootSmall (n : ℕ) : ℕ :=
  if n < 4 then
    if n < 1 then 0 else 1
  else if n < 64 then
    if n < 16 then (if n < 9 then 2 else 3)
    else if n < 36 then (if n < 25 then 4 else 5) else (if n < 49 then 6 else 7)
  else
    if n < 144 then
      if n < 100 then (if n < 81 then 8 else 9) else (if n < 121 then 10 else 11)
    else if n < 196 then (if n < 169 then 12 else 13) else (if n < 225 then 14 else 15)

private theorem roots_small : (List.range 256).all (fun n => decide (rootSmall n = n.sqrt)) = true := by
  decide +kernel

/-- A few structural Newton steps suffice for the sizes in the finite certificates. -/
private def rootNewton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, guess => guess
  | fuel + 1, guess =>
    let next := (guess + n / guess) / 2
    if next < guess then rootNewton n fuel next else guess

private def rootSeed (n : ℕ) : ℕ :=
  if n < 4096 then
    if n < 1024 then 32 else 64
  else if n < 65536 then
    if n < 16384 then 128 else 256
  else if n < 262144 then 512 else 1024

/-- Check the estimated root by its two neighboring squares. -/
private def rootFast (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n < 256 then rootSmall n
  else if n < 1048576 then
    let r := rootNewton n 5 (rootSeed n)
    if r * r ≤ n ∧ n < (r + 1) * (r + 1) then r else n.sqrt
  else n.sqrt

private theorem rootFast_eq (n : ℕ) : rootFast n = n.sqrt := by
  unfold rootFast
  split
  · rename_i h
    simp [Nat.sqrt, h]
  · split
    · rename_i h
      exact of_decide_eq_true (List.all_eq_true.mp roots_small n (List.mem_range.mpr h))
    · split
      · dsimp only
        split
        · rename_i h
          exact Nat.eq_sqrt.mpr h
        · rfl
      · rfl

namespace Side

def downStart (s : Side) (x : ℤ) := rootFast (x-s.p).toNat

def upStart (s : Side) (x : ℤ) := rootFast (s.p-x-1).toNat + 1

def lower (x : ℤ) (t : ℕ) : ℤ := x - (t : ℤ)^2

def upper (x : ℤ) (t : ℕ) : ℤ := x + (t : ℤ)^2

def down (s : Side) (x : ℤ) : Option ℕ :=
  let t := s.downStart x
  seek (fun i => !decide (s.occupied (lower x (t-i)))) t 0

def up (s : Side) (x : ℤ) : Option ℕ :=
  seek (fun t => !decide (s.occupied (upper x t))) (s.extra.length+1) (s.upStart x)

/-- Find the least free square-distance modulus, in either direction from the cursor. -/
def candidate (s : Side) (x : ℤ) : Option ℤ :=
  match s.down x with
  | some i => some (lower x (s.downStart x-i))
  | none => (s.up x).map (upper x)

theorem sq_le_sq {i j : ℕ} (h : i ≤ j) :
    (i : ℤ)^2 ≤ (j : ℤ)^2 := by
  simpa [pow_two] using Int.mul_self_le_mul_self
    (show (0 : ℤ) ≤ i by omega) (show (i : ℤ) ≤ j by omega)

theorem sq_pos {i : ℕ} (hi : 0 < i) : (0 : ℤ) < (i : ℤ)^2 := by
  have h := sq_le_sq (show 1 ≤ i by omega)
  have hh : (1 : ℤ) ≤ (i : ℤ)^2 := by exact h
  omega

theorem down_le_start {s : Side} {x : ℤ} {t : ℕ}
    (h : ¬ s.occupied (lower x t)) : t ≤ s.downStart x := by
  have hge : s.p ≤ lower x t := by
    by_contra hn
    exact h (.inl (by omega))
  have hc : ((t^2 : ℕ) : ℤ) = (t : ℤ)^2 := by simp
  unfold lower at hge
  rw [downStart, rootFast_eq]
  exact Nat.le_sqrt'.2 (by omega)

theorem up_start_le {s : Side} {x : ℤ} {t : ℕ}
    (ht : 0 < t) (h : ¬ s.occupied (upper x t)) : s.upStart x ≤ t := by
  have hge : s.p ≤ upper x t := by
    by_contra hn
    exact h (.inl (by omega))
  have hc : ((t^2 : ℕ) : ℤ) = (t : ℤ)^2 := by simp
  rw [upStart, rootFast_eq]
  have hlt : (s.p-x-1).toNat < t^2 := by
    have hpos := sq_pos ht
    unfold upper at hge
    omega
  have hh := Nat.sqrt_lt'.2 hlt
  omega

theorem candidate_shift (c : ℤ) (s : Side) (x : ℤ) :
    (s.shift c).candidate (x+c) = (s.candidate x).map (· + c) := by
  have hd : (s.shift c).downStart (x+c) = s.downStart x := by
    unfold downStart shift
    rw [show x + c - (s.p + c) = x - s.p by omega]
  have hu : (s.shift c).upStart (x+c) = s.upStart x := by
    unfold upStart shift
    rw [show s.p + c - (x + c) - 1 = s.p - x - 1 by omega]
  have hd' (t : ℕ) : lower (x+c) t = lower x t + c := by unfold lower; omega
  have hu' (t : ℕ) : upper (x+c) t = upper x t + c := by unfold upper; omega
  have ed : (s.shift c).down (x+c) = s.down x := by
    simp [down, hd, hd', occupied_shift]
  have eu : (s.shift c).up (x+c) = s.up x := by
    have hl : (s.shift c).extra.length = s.extra.length := by simp [shift]
    simp [up, hu, hu', hl, occupied_shift]
  simp only [candidate, ed, hd, eu]
  cases s.down x with
  | none => cases s.up x <;> simp [hu']
  | some i => simp [hd']

theorem candidate_spec {s : Side} {x z : ℤ} (hc : s.candidate x = some z) :
    ¬ s.occupied z ∧ Jump x z ∧
      ∀ y, ¬ s.occupied y → Jump x y → z ≤ y := by
  unfold candidate at hc
  generalize hs : s.downStart x = t at *
  cases hd : s.down x with
  | some i =>
    simp [hd] at hc
    subst z
    unfold down at hd
    rw [hs] at hd
    obtain ⟨_, hi, hfree, hmin⟩ := seek_spec hd
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfree
    refine ⟨hfree, (jump_iff_sq _ _).mpr ⟨t-i, by omega, .inr rfl⟩, ?_⟩
    intro y hy hj
    obtain ⟨u, hu, he | he⟩ := (jump_iff_sq x y).mp hj
    · have hpos := sq_pos hu
      have hpos' := sq_pos (i := t-i) (by omega)
      unfold lower
      omega
    · change y = lower x u at he
      subst y
      have hle := down_le_start hy
      rw [hs] at hle
      by_cases h : t-i < u
      · have hb := hmin (t-u) (by omega) (by omega)
        have he : t-(t-u) = u := by omega
        simp [he, hy] at hb
      · have hh := sq_le_sq (show u ≤ t-i by omega)
        unfold lower
        omega
  | none =>
    simp only [hd] at hc
    unfold up at hc
    cases hu : seek (fun t => !decide (s.occupied (upper x t))) (s.extra.length+1)
        (s.upStart x) with
    | none => simp [hu] at hc
    | some i =>
      simp [hu] at hc
      subst z
      obtain ⟨hi, _, hfree, hmin⟩ := seek_spec hu
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfree
      have hi' : 0 < i := by unfold upStart at hi; omega
      refine ⟨hfree, (jump_iff_sq _ _).mpr ⟨i, hi', .inl rfl⟩, ?_⟩
      intro y hy hj
      obtain ⟨u, hpos, he | he⟩ := (jump_iff_sq x y).mp hj
      · change y = upper x u at he
        subst y
        by_cases h : u < i
        · have hb := hmin u (up_start_le hpos hy) h
          simp [hy] at hb
        · have hh := sq_le_sq (show i ≤ u by omega)
          unfold upper
          omega
      · change y = lower x u at he
        subst y
        have hle := down_le_start hy
        rw [hs] at hle
        unfold down at hd
        rw [hs] at hd
        have hb := seek_none hd (t-u) (by omega) (by omega)
        have he : t-(t-u) = u := by omega
        simp [he, hy] at hb

end Side
end A379059

/- Modello.lean -/

namespace A379059

/-- The state in absolute coordinates. The occupied modulus zero is shared. -/
structure Walk where
  pos : Side
  neg : Side
  last : ℤ
  deriving DecidableEq, Repr

namespace Walk

def initial : Walk := ⟨⟨1, []⟩, ⟨1, []⟩, 0⟩

def Normal (s : Walk) : Prop :=
  s.pos.Normal ∧ s.neg.Normal ∧ 1 ≤ s.pos.p ∧ 1 ≤ s.neg.p

def used (s : Walk) (z : ℤ) : Prop :=
  if 0 < z then s.pos.occupied z
  else if z < 0 then s.neg.occupied (-z)
  else True

def insert (s : Walk) (z : ℤ) : Walk :=
  if 0 < z then ⟨s.pos.add z, s.neg, z⟩ else ⟨s.pos, s.neg.add (-z), z⟩

def size (s : Walk) : ℤ := s.pos.mass + s.neg.mass - 2

def Earlier (z y : ℤ) : Prop :=
  z.natAbs < y.natAbs ∨ z.natAbs = y.natAbs ∧ y ≤ z

def Next (s : Walk) (z : ℤ) : Prop :=
  ¬ s.used z ∧ Jump s.last z ∧ ∀ y, ¬ s.used y → Jump s.last y → Earlier z y

theorem initial_normal : initial.Normal := by
  simp [Normal, initial, Side.Normal]

@[simp] theorem initial_used (z : ℤ) : initial.used z ↔ z = 0 := by
  simp only [used, initial, Side.occupied, List.not_mem_nil, or_false]
  by_cases hp : 0 < z
  · simp [hp]; omega
  · by_cases hn : z < 0
    · simp [hp, hn]; omega
    · simp [hp, hn]; omega

theorem free_ne_zero {s : Walk} {z : ℤ} (h : ¬ s.used z) : z ≠ 0 := by
  rintro rfl
  simp [used] at h

theorem insert_normal {s : Walk} {z : ℤ} (hs : s.Normal) (hz : ¬ s.used z) :
    (s.insert z).Normal := by
  unfold insert
  split
  · rename_i h
    have hf : ¬ s.pos.occupied z := by simpa [used, h] using hz
    obtain ⟨hp, hn, _⟩ := Side.add_spec hs.1 hf
    exact ⟨hn, hs.2.1, by change 1 ≤ (s.pos.add z).p; have := hs.2.2.1; omega, hs.2.2.2⟩
  · rename_i h
    have hneg : z < 0 := by have := free_ne_zero hz; omega
    have hf : ¬ s.neg.occupied (-z) := by simpa [used, h, hneg] using hz
    obtain ⟨hp, hn, _⟩ := Side.add_spec hs.2.1 hf
    exact ⟨hs.1, hn, hs.2.2.1, by change 1 ≤ (s.neg.add (-z)).p; have := hs.2.2.2; omega⟩

theorem insert_used {s : Walk} {z : ℤ} (hs : s.Normal) (hz : ¬ s.used z) (w : ℤ) :
    (s.insert z).used w ↔ w = z ∨ s.used w := by
  unfold insert
  split
  · rename_i h
    have hf : ¬ s.pos.occupied z := by simpa [used, h] using hz
    have ho := (Side.add_spec hs.1 hf).2.2.2 w
    unfold used
    split
    · exact ho
    · have hne : w ≠ z := by omega
      simp [hne]
  · rename_i h
    have hneg : z < 0 := by have := free_ne_zero hz; omega
    have hf : ¬ s.neg.occupied (-z) := by simpa [used, h, hneg] using hz
    have ho := (Side.add_spec hs.2.1 hf).2.2.2 (-w)
    unfold used
    split
    · have hne : w ≠ z := by omega
      simp [hne]
    · split
      · simpa using ho
      · simp

theorem insert_size {s : Walk} {z : ℤ} (hs : s.Normal) (hz : ¬ s.used z) :
    (s.insert z).size = s.size + 1 := by
  unfold insert
  split
  · rename_i h
    have hf : ¬ s.pos.occupied z := by simpa [used, h] using hz
    have he := (Side.add_spec hs.1 hf).2.2.1
    simp [size, he]
    omega
  · rename_i h
    have hneg : z < 0 := by have := free_ne_zero hz; omega
    have hf : ¬ s.neg.occupied (-z) := by simpa [used, h, hneg] using hz
    have he := (Side.add_spec hs.2.1 hf).2.2.1
    simp [size, he]
    omega

@[simp] theorem insert_last (s : Walk) (z : ℤ) : (s.insert z).last = z := by
  simp only [insert]
  split <;> rfl

/-- Compare the least candidate on each side, favouring the positive side on a tie. -/
def choose (s : Walk) : Option ℤ := do
  let x ← s.pos.candidate s.last
  let y ← s.neg.candidate (-s.last)
  return if x ≤ y then x else -y

theorem candidate_ge_p {s : Side} {x z : ℤ} (hc : s.candidate x = some z) : s.p ≤ z := by
  have hf := (Side.candidate_spec hc).1
  by_contra h
  exact hf (.inl (by omega))

theorem choose_spec {s : Walk} {z : ℤ} (hs : s.Normal) (hc : s.choose = some z) :
    s.Next z := by
  unfold choose at hc
  cases hp : s.pos.candidate s.last with
  | none => simp [hp] at hc
  | some p =>
    cases hq : s.neg.candidate (-s.last) with
    | none => simp [hp, hq] at hc
    | some q =>
      simp only [hp, hq, Option.pure_def] at hc
      have hp0 : 0 < p := by have := candidate_ge_p hp; have := hs.2.2.1; omega
      have hq0 : 0 < q := by have := candidate_ge_p hq; have := hs.2.2.2; omega
      obtain ⟨hf, hj, hmin⟩ := Side.candidate_spec hp
      obtain ⟨gf, gj, gmin⟩ := Side.candidate_spec hq
      have gj' : Jump s.last (-q) := by simpa using (jump_neg (-s.last) q).2 gj
      have minpos (y : ℤ) (hy : 0 < y) (hu : ¬ s.used y) (js : Jump s.last y) :
          p ≤ y :=
        hmin y (by simpa [used, hy] using hu) js
      have minneg (y : ℤ) (hy : y < 0) (hu : ¬ s.used y) (js : Jump s.last y) :
          q ≤ -y :=
        gmin (-y) (by simpa [used, hy, show ¬ 0 < y by omega] using hu) ((jump_neg _ _).2 js)
      unfold Next
      by_cases hpq : p ≤ q
      · simp [hpq] at hc
        subst z
        refine ⟨by simpa [used, hp0] using hf, hj, fun w hw jw => ?_⟩
        by_cases h : 0 < w
        · have := minpos w h hw jw
          unfold Earlier
          omega
        · have hneg : w < 0 := by have := free_ne_zero hw; omega
          have := minneg w hneg hw jw
          unfold Earlier
          omega
      · simp [hpq] at hc
        subst z
        refine ⟨?_, gj', fun w hw jw => ?_⟩
        · simpa [used, not_lt.mpr hq0.le, hq0] using gf
        · by_cases h : 0 < w
          · have := minpos w h hw jw
            unfold Earlier
            omega
          · have hneg : w < 0 := by have := free_ne_zero hw; omega
            have := minneg w hneg hw jw
            unfold Earlier
            omega

/-- If the active candidate precedes even the other side's first free value,
checking the active side suffices. -/
def chooseFast (s : Walk) : Option ℤ :=
  if s.last < 0 then do
    let q ← s.neg.candidate (-s.last)
    if q < s.pos.p then return -q
    else
      let p ← s.pos.candidate s.last
      return if p ≤ q then p else -q
  else do
    let p ← s.pos.candidate s.last
    if p ≤ s.neg.p then return p
    else
      let q ← s.neg.candidate (-s.last)
      return if p ≤ q then p else -q

theorem choose_pos_shortcut {s : Walk} {p : ℤ} (hs : s.Normal)
    (hc : s.pos.candidate s.last = some p) (hcut : p ≤ s.neg.p) :
    s.Next p := by
  obtain ⟨hf,hj,hm⟩ := Side.candidate_spec hc
  have hp : 0 < p := by have := candidate_ge_p hc; have := hs.2.2.1; omega
  refine ⟨by simpa [used,hp] using hf,hj,fun y hy jy => ?_⟩
  have hno := free_ne_zero hy
  by_cases h : 0 < y
  · have := hm y (by simpa [used,h] using hy) jy
    unfold Earlier
    omega
  · have hneg : y < 0 := by omega
    have hu : ¬ s.neg.occupied (-y) := by simpa [used,h,hneg] using hy
    have hh : s.neg.p ≤ -y := by
      by_contra hn
      exact hu (.inl (by omega))
    unfold Earlier
    omega

theorem choose_neg_shortcut {s : Walk} {q : ℤ} (hs : s.Normal)
    (hc : s.neg.candidate (-s.last) = some q) (hcut : q < s.pos.p) :
    s.Next (-q) := by
  obtain ⟨hf,hj,hm⟩ := Side.candidate_spec hc
  have hq : 0 < q := by have := candidate_ge_p hc; have := hs.2.2.2; omega
  refine ⟨?_,by simpa using (jump_neg (-s.last) q).2 hj,fun y hy jy => ?_⟩
  · simpa [used, not_lt.mpr hq.le, hq] using hf
  · have hyne := free_ne_zero hy
    by_cases h : 0 < y
    · have hf : ¬ s.pos.occupied y := by simpa [used,h] using hy
      have hh : s.pos.p ≤ y := by
        by_contra hn
        exact hf (.inl (by omega))
      unfold Earlier
      omega
    · have hn : y < 0 := by omega
      have hh := hm (-y) (by simpa [used,h,hn] using hy) ((jump_neg _ _).mpr jy)
      unfold Earlier
      omega

theorem chooseFast_spec {s : Walk} {z : ℤ} (hs : s.Normal)
    (hc : s.chooseFast = some z) : s.Next z := by
  unfold chooseFast at hc
  split at hc
  · cases h : s.neg.candidate (-s.last) with
    | none => simp [h] at hc
    | some q =>
      by_cases hh : q < s.pos.p
      · have he : -q = z := by simpa [h,hh] using hc
        exact he ▸ choose_neg_shortcut hs h hh
      · apply choose_spec hs
        cases hp : s.pos.candidate s.last <;> simpa [choose, h, hh, hp] using hc
  · cases h : s.pos.candidate s.last with
    | none => simp [h] at hc
    | some p =>
      by_cases hh : p ≤ s.neg.p
      · have he : p = z := by simpa [h,hh] using hc
        exact he ▸ choose_pos_shortcut hs h hh
      · exact choose_spec hs (by simpa [choose, h, hh] using hc)

end Walk
end A379059

/- Sequenza.lean -/

namespace A379059.Sequence

/-- The candidate order `0, 1, -1, 2, -2, 3, -3, ...`. -/
def dec (m : ℕ) : ℤ :=
  if m = 0 then 0 else if m % 2 = 1 then ((m + 1) / 2 : ℕ) else -((m / 2 : ℕ) : ℤ)

/-- The term of A377091 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℤ) : ℤ :=
  dec (sInf {m : ℕ | dec m ∉ l ∧ IsSquare (Int.natAbs (dec m - l.headD 0))})

/-- `terms k = [a(k), ..., a(1), a(0)]` for A377091. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A377091(n). -/
noncomputable def a (n : ℕ) : ℤ := (terms n).headD 0


/-- Position in the tie-breaking enumeration. -/
def rank (z : ℤ) : ℕ :=
  if 0 < z then 2 * z.toNat - 1 else 2 * (-z).toNat

@[simp] theorem dec_rank (z : ℤ) : dec (rank z) = z := by
  unfold rank dec
  split_ifs <;> omega

@[simp] theorem rank_dec (m : ℕ) : rank (dec m) = m := by
  unfold dec rank
  split_ifs <;> omega

theorem rank_pos_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 0 < rank z := by
  unfold rank
  split <;> omega

theorem rank_le_of_natAbs_lt {x y : ℤ} (h : x.natAbs < y.natAbs) :
    rank x < rank y := by
  unfold rank
  split_ifs <;> omega

theorem rank_pos_neg {m : ℤ} (hm : 0 < m) : rank m < rank (-m) := by
  unfold rank
  split_ifs <;> omega

theorem next_eq_of_rank_min (l : List ℤ) (z : ℤ)
    (hz : z ∉ l ∧ IsSquare (z - l.headD 0).natAbs)
    (hmin : ∀ y, y ∉ l → IsSquare (y - l.headD 0).natAbs → rank z ≤ rank y) :
    next l = z := by
  let c := {m : ℕ | dec m ∉ l ∧ IsSquare (dec m - l.headD 0).natAbs}
  have hr : rank z ∈ c := by simpa [c] using hz
  have hc : sInf c ∈ c := Nat.sInf_mem ⟨_, hr⟩
  have hl := Nat.sInf_le hr
  have hu : rank z ≤ sInf c := by
    change dec (sInf c) ∉ l ∧ IsSquare (dec (sInf c) - l.headD 0).natAbs at hc
    simpa using hmin _ hc.1 hc.2
  change dec (sInf c) = z
  rw [le_antisymm hl hu, dec_rank]

theorem head_mem_terms (k : ℕ) : a k ∈ terms k := by
  cases k <;> simp [a, terms]

theorem zero_mem_terms (k : ℕ) : 0 ∈ terms k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem a_succ_eq_of_min (k : ℕ) (z : ℤ)
    (hz : z ∉ terms k) (hj : Jump (a k) z)
    (hmin : ∀ y, y ∉ terms k → Jump (a k) y → rank z ≤ rank y) :
    a (k+1) = z := by
  change next (terms k) = z
  apply next_eq_of_rank_min _ _ ⟨hz, hj.2⟩
  intro y hy hs
  exact hmin y hy ⟨fun h => hy (h ▸ head_mem_terms k), hs⟩

theorem mem_terms_iff (z : ℤ) (k : ℕ) :
    z ∈ terms k ↔ ∃ j ≤ k, a j = z := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    change z ∈ a (k+1) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, hz⟩)
      · exact ⟨k+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, hz⟩
    · rintro ⟨j, hj, hz⟩
      by_cases h : j = k+1
      · exact Or.inl (h ▸ hz.symm)
      · exact Or.inr ⟨j, by omega, hz⟩

end A379059.Sequence

/- Prefisso.lean -/

namespace A379059

/-- The two inequalities in integer arithmetic, with the original strict thresholds. -/
def SquareBounds (k : ℕ) (z : ℤ) : Prop :=
  (10 ≤ z → ((k : ℤ) - 2*z)^2 < 4*z) ∧
  (1000 ≤ z → 10000 * ((k : ℤ) - 2*z)^2 < 25281*z)

instance (k : ℕ) (z : ℤ) : Decidable (SquareBounds k z) := by
  unfold SquareBounds
  infer_instance

/-- Change the representation of the same official prefix. -/
structure Walk.Equivalent (s t : Walk) : Prop where
  normal : t.Normal
  last : t.last = s.last
  used : ∀ z, t.used z ↔ s.used z
  size : t.size = s.size

def centre (r : ℕ) : ℤ := (r : ℤ)^2 / 2

def parity (r : ℕ) : ℤ := (r : ℤ)^2 % 2

theorem centre_parity (r : ℕ) : (r : ℤ)^2 = 2*centre r + parity r := by
  unfold centre parity
  omega

theorem parity_cases (r : ℕ) : parity r = 0 ∨ parity r = 1 := by
  unfold parity
  omega

theorem centre_gap (r : ℕ) :
    (r : ℤ) ≤ centre (r+1) - centre r ∧ centre (r+1) - centre r ≤ (r : ℤ)+1 := by
  have ha := centre_parity r
  have hb := centre_parity (r+1)
  have he : (((r+1 : ℕ) : ℤ))^2 = (r : ℤ)^2 + 2*(r : ℤ) + 1 := by push_cast; ring
  rcases parity_cases r with h₀ | h₀ <;>
    rcases parity_cases (r+1) with h₁ | h₁ <;> omega

theorem centre_large {r : ℕ} (hr : 1000 ≤ r) : 500000 ≤ centre r := by
  have h := Side.sq_le_sq hr
  norm_num at h
  unfold centre
  omega

/-- At a positive visit the index error is bounded by the band width and a
quota whose square is at most four times the width of the descent interval. -/
def IndexBound (k : ℕ) (z : ℤ) : Prop :=
  0 < z → ∃ (r : ℕ) (q : ℤ), centre r - 2 ≤ z ∧ 0 ≤ q ∧
    q^2 ≤ 4*((r : ℤ)+5) ∧ |(k : ℤ)-2*z| ≤ (r : ℤ)+60+q

/-- A verified segment begins at index `k` and contains `n` new terms. -/
inductive Segment (bounds : ℕ → ℤ → Prop) : ℕ → Walk → ℕ → Walk → Prop
  | nil (k : ℕ) (s : Walk) : Segment bounds k s 0 s
  | cons {k n : ℕ} {s t : Walk} {z : ℤ} :
      s.Next z → bounds (k+1) z →
      Segment bounds (k+1) (s.insert z) n t → Segment bounds k s (n+1) t
  | reframe {k n : ℕ} {s t u : Walk} :
      s.Equivalent t → Segment bounds k t n u → Segment bounds k s n u

variable {bounds : ℕ → ℤ → Prop}

theorem Segment.append {k n m : ℕ} {s t u : Walk}
    (h : Segment bounds k s n t) (h' : Segment bounds (k+n) t m u) :
    Segment bounds k s (n+m) u := by
  induction h with
  | nil => simpa using h'
  | @cons k n s t z hn hb _ ih =>
    rw [show n+1+m = n+m+1 by omega]
    exact .cons hn hb (ih (by rwa [show k+1+n = k+(n+1) by omega]))
  | reframe he _ ih => exact .reframe he (ih h')

theorem Segment.reframeEnd {k n : ℕ} {s t u : Walk}
    (h : Segment bounds k s n t) (he : t.Equivalent u) : Segment bounds k s n u :=
  h.append (.reframe he (.nil _ _))

/-- Evaluate a block, rejecting any failed search or strict inequality. -/
def runBlock : ℕ → ℕ → Walk → Option Walk
  | 0, _, s => some s
  | n+1, k, s => do
      let z ← s.chooseFast
      if SquareBounds (k+1) z then runBlock n (k+1) (s.insert z) else none

theorem runBlock_correct {n k : ℕ} {s t : Walk} (hs : s.Normal)
    (h : runBlock n k s = some t) : Segment SquareBounds k s n t := by
  induction n generalizing k s with
  | zero =>
    simp [runBlock] at h
    subst t
    exact .nil _ _
  | succ n ih =>
    cases hc : s.chooseFast with
    | none => simp [runBlock, hc] at h
    | some z =>
      have hn := s.chooseFast_spec hs hc
      by_cases hb : SquareBounds (k+1) z
      · have hr : runBlock n (k+1) (s.insert z) = some t := by
          simpa [runBlock, hc, hb] using h
        exact .cons hn hb (ih (s.insert_normal hs hn.1) hr)
      · simp [runBlock, hc, hb] at h

theorem Segment.normal {k n : ℕ} {s t : Walk} (h : Segment bounds k s n t) (hs : s.Normal) :
    t.Normal := by
  induction h with
  | nil => exact hs
  | cons hn _ _ ih => exact ih (Walk.insert_normal hs hn.1)
  | reframe he _ ih => exact ih he.normal

theorem Segment.size_end {k n : ℕ} {s t : Walk} (h : Segment bounds k s n t)
    (hn : s.Normal) (hk : s.size = k) : t.size = ((k+n : ℕ) : ℤ) := by
  induction h with
  | nil => simpa using hk
  | @cons k n s t z hn' _ _ ih =>
    have hs := Walk.insert_size hn hn'.1
    have hk' : (s.insert z).size = ((k+1 : ℕ) : ℤ) := by omega
    rw [show k+(n+1) = k+1+n by omega]
    exact ih (Walk.insert_normal hn hn'.1) hk'
  | reframe h _ ih => exact ih h.normal (h.size.trans hk)

end A379059

/- Collegamento.lean -/

namespace A379059

open A379059.Sequence

theorem earlier_rank {z y : ℤ} (h : Walk.Earlier z y) : rank z ≤ rank y := by
  rcases h with h | ⟨h, he⟩
  · exact (rank_le_of_natAbs_lt h).le
  · unfold rank
    split_ifs <;> omega

/-- A compressed state describes the official list at this index. -/
structure Represents (s : Walk) (k : ℕ) : Prop where
  normal : s.Normal
  last : s.last = a k
  used : ∀ z, s.used z ↔ z ∈ terms k
  size : s.size = k

theorem initial_represents : Represents Walk.initial 0 := by
  refine ⟨Walk.initial_normal, rfl, ?_, rfl⟩
  intro z
  simp [terms]

theorem Represents.step {s : Walk} {k : ℕ} {z : ℤ}
    (hs : Represents s k) (hn : s.Next z) :
    a (k+1) = z ∧ Represents (s.insert z) (k+1) := by
  have ha := a_succ_eq_of_min k z
    (fun h => hn.1 ((hs.used z).2 h))
    (hs.last ▸ hn.2.1)
    (fun y hy hj => earlier_rank (hn.2.2 y (fun h => hy ((hs.used y).1 h))
      (hs.last.symm ▸ hj)))
  refine ⟨ha, s.insert_normal hs.normal hn.1, by simp [ha], ?_, ?_⟩
  · intro w
    rw [s.insert_used hs.normal hn.1, hs.used]
    change _ ↔ w ∈ a (k+1) :: terms k
    simp [ha]
  · rw [s.insert_size hs.normal hn.1, hs.size]
    push_cast
    rfl

variable {bounds : ℕ → ℤ → Prop}

theorem Segment.represents {k n : ℕ} {s t : Walk} (h : Segment bounds k s n t)
    (hs : Represents s k) :
    Represents t (k+n) ∧ ∀ j, k < j → j ≤ k+n → bounds j (a j) := by
  induction h with
  | nil => exact ⟨hs, fun j hj hj' => (by omega : False).elim⟩
  | @cons k n s t z hn hb _ ih =>
    obtain ⟨ha, hs'⟩ := hs.step hn
    obtain ⟨ht, ht'⟩ := ih hs'
    rw [show k+(n+1) = k+1+n by omega]
    refine ⟨ht, fun j hj hj' => ?_⟩
    by_cases h : j = k+1
    · simpa [h, ha] using hb
    · exact ht' _ (by omega) hj'
  | reframe he _ ih =>
    exact ih ⟨he.normal, he.last.trans hs.last, fun z => (he.used z).trans (hs.used z),
      he.size.trans hs.size⟩

end A379059

/- Coordinate.lean -/

namespace A379059

/-- Assign signs to the active and passive sides. -/
def signed (b : Bool) (x : ℤ) : ℤ := if b then x else -x

@[simp] theorem signed_not (b : Bool) (x : ℤ) : signed (!b) x = -signed b x := by
  cases b <;> simp [signed]

@[simp] theorem signed_natAbs (b : Bool) (x : ℤ) : (signed b x).natAbs = x.natAbs := by
  cases b <;> simp [signed]

def oriented (b : Bool) (s t : Side) (x : ℤ) : Walk :=
  if b then ⟨s,t,x⟩ else ⟨t,s,-x⟩

theorem oriented_normal {b : Bool} {s t : Side} {x : ℤ}
    (hs : s.Normal) (ht : t.Normal) (hp : 1 ≤ s.p) (hq : 1 ≤ t.p) :
    (oriented b s t x).Normal := by
  cases b <;> simp [oriented, Walk.Normal, hs, ht, hp, hq]

theorem oriented_last (b : Bool) (s t : Side) (x : ℤ) :
    (oriented b s t x).last = signed b x := by
  cases b <;> rfl

theorem oriented_size (b : Bool) (s t : Side) (x : ℤ) :
    (oriented b s t x).size = s.mass + t.mass - 2 := by
  cases b <;> simp [oriented, Walk.size] <;> omega

theorem oriented_used {b : Bool} {s t : Side} {x y : ℤ} (hy : 0 < y) :
    ((oriented b s t x).used (signed b y) ↔ s.occupied y) ∧
    ((oriented b s t x).used (signed (!b) y) ↔ t.occupied y) := by
  have hn : ¬ y < 0 := by omega
  cases b <;> simp [oriented, signed, Walk.used, hy, hn]

theorem oriented_insert_same {b : Bool} {s t : Side} {x y : ℤ} (hy : 0 < y) :
    (oriented b s t x).insert (signed b y) = oriented b (s.add y) t y := by
  have hn : ¬ y < 0 := by omega
  cases b <;> simp [oriented, signed, Walk.insert, hy, hn]

theorem oriented_insert_cross {b : Bool} {s t : Side} {x y : ℤ} (hy : 0 < y) :
    (oriented b s t x).insert (signed (!b) y) = oriented (!b) (t.add y) s y := by
  have hn : ¬ y < 0 := by omega
  cases b <;> simp [oriented, signed, Walk.insert, hy, hn]

theorem earlier_same {b : Bool} {x y : ℤ} (hx : 0 < x) (h : x ≤ y) :
    Walk.Earlier (signed b x) (signed b y) := by
  cases b <;> simp [signed, Walk.Earlier] <;> omega

theorem earlier_cross {b : Bool} {x y : ℤ} (hx : 0 < x) (h : x < y ∨ x = y ∧ b = true) :
    Walk.Earlier (signed b x) (signed (!b) y) := by
  cases b <;> simp [signed, Walk.Earlier] at * <;> omega

theorem jump_same (b : Bool) (x y : ℤ) :
    Jump (signed b x) (signed b y) ↔ Jump x y := by
  cases b <;> simp [signed]

theorem jump_cross {b : Bool} {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    Jump (signed b x) (signed (!b) y) ↔ ∃ r : ℕ, 0 < r ∧ x+y = (r : ℤ)^2 := by
  have h : Jump x (-y) ↔ ∃ r : ℕ, 0 < r ∧ x+y = (r : ℤ)^2 := by
    rw [jump_iff_sq]
    constructor
    · rintro ⟨r, hr, h | h⟩
      · have := Side.sq_pos hr
        omega
      · exact ⟨r, hr, by omega⟩
    · rintro ⟨r, hr, he⟩
      exact ⟨r, hr, Or.inr (by omega)⟩
  cases b <;> simpa [signed, ← jump_neg x (-y)] using h

/-- Combine a certified one-side minimum with a lower bound for all available crossings. -/
theorem oriented_next_same_min {b : Bool} {s t : Side} {x z : ℤ}
    (hx : 0 < x) (hz : 0 < z) (hf : ¬ s.occupied z) (hj : Jump x z)
    (hm : ∀ y, ¬ s.occupied y → Jump x y → z ≤ y)
    (hcross : ∀ y, 0 < y → ¬ t.occupied y →
      (∃ r : ℕ, 0 < r ∧ x+y = (r : ℤ)^2) → z < y ∨ z = y ∧ b = true) :
    (oriented b s t x).Next (signed b z) := by
  refine ⟨fun h => hf ((oriented_used hz).1.mp h), ?_, fun w hw jw => ?_⟩
  · rw [oriented_last, jump_same]
    exact hj
  · have hn := Walk.free_ne_zero hw
    by_cases h : 0 < signed b w
    · let y := signed b w
      have hy : 0 < y := h
      have he : signed b y = w := by cases b <;> simp [y, signed]
      rw [← he] at hw jw ⊢
      rw [oriented_last, jump_same] at jw
      exact earlier_same hz (hm y (fun h => hw ((oriented_used hy).1.mpr h)) jw)
    · let y := signed (!b) w
      have hy : 0 < y := by cases b <;> simp [y, signed] at * <;> omega
      have he : signed (!b) y = w := by cases b <;> simp [y, signed]
      rw [← he] at hw jw ⊢
      rw [oriented_last, jump_cross hx hy] at jw
      exact earlier_cross hz (hcross y hy (fun h => hw ((oriented_used hy).2.mpr h)) jw)

theorem oriented_next_same {b : Bool} {s t : Side} {x z : ℤ}
    (hx : 0 < x) (hz : 0 < z) (hc : s.candidate x = some z)
    (hcross : ∀ y, 0 < y → ¬ t.occupied y →
      (∃ r : ℕ, 0 < r ∧ x+y = (r : ℤ)^2) → z < y ∨ z = y ∧ b = true) :
    (oriented b s t x).Next (signed b z) := by
  obtain ⟨hf,hj,hm⟩ := Side.candidate_spec hc
  exact oriented_next_same_min hx hz hf hj hm hcross

/-- Combine a crossing of minimum modulus with the one-side minimum. -/
theorem oriented_next_cross {b : Bool} {s t : Side} {x z y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hc : s.candidate x = some z) (hf : ¬ t.occupied y)
    (hj : ∃ r : ℕ, 0 < r ∧ x+y = (r : ℤ)^2)
    (hs : y < z ∨ y = z ∧ b = false)
    (hm : ∀ w, 0 < w → ¬ t.occupied w →
      (∃ r : ℕ, 0 < r ∧ x+w = (r : ℤ)^2) → y ≤ w) :
    (oriented b s t x).Next (signed (!b) y) := by
  refine ⟨fun h => hf ((oriented_used hy).2.mp h), ?_, fun w hw jw => ?_⟩
  · rw [oriented_last, jump_cross hx hy]
    exact hj
  · have hn := Walk.free_ne_zero hw
    by_cases h : 0 < signed b w
    · let v := signed b w
      have hv : 0 < v := h
      have he : signed b v = w := by cases b <;> simp [v, signed]
      rw [← he] at hw jw ⊢
      rw [oriented_last, jump_same] at jw
      have hle := (Side.candidate_spec hc).2.2 v
        (fun h => hw ((oriented_used hv).1.mpr h)) jw
      have hr : y < v ∨ y = v ∧ (!b) = true := by cases b <;> simp at * <;> omega
      simpa using earlier_cross (b := !b) hy hr
    · let v := signed (!b) w
      have hv : 0 < v := by cases b <;> simp [v, signed] at * <;> omega
      have he : signed (!b) v = w := by cases b <;> simp [v, signed]
      rw [← he] at hw jw ⊢
      rw [oriented_last, jump_cross hx hv] at jw
      exact earlier_same hy (hm v hv (fun h => hw ((oriented_used hv).2.mpr h)) jw)

end A379059

/- Simulazione.lean -/

namespace A379059

namespace Side

/-- Occupancy and count when a model sets aside some already visited moduli. -/
structure WithIgnored (actual model : Side) (ignored : List ℤ) : Prop where
  normal : actual.Normal
  occupied : ∀ x, actual.occupied x ↔ model.occupied x ∨ x ∈ ignored
  mass : actual.mass = model.mass + ignored.length

theorem WithIgnored.step {s m : Side} {l : List ℤ} {z : ℤ}
    (h : WithIgnored s m l) (hm : m.Normal)
    (hf : ¬ m.occupied z) (hl : z ∉ l) :
    WithIgnored (s.add z) (m.add z) l := by
  have ha : ¬ s.occupied z := fun h' => (h.occupied z).mp h' |>.elim hf hl
  obtain ⟨_,hs,hsz,hsocc⟩ := add_spec h.normal ha
  obtain ⟨_,_,hmz,hmocc⟩ := add_spec hm hf
  refine ⟨hs, fun x => ?_, ?_⟩
  · rw [hsocc, hmocc, h.occupied]
    tauto
  · have := h.mass
    omega

theorem WithIgnored.absorb {s m : Side} {l : List ℤ} {z : ℤ}
    (h : WithIgnored s m (z::l)) (hm : m.Normal)
    (hf : ¬ m.occupied z) :
    WithIgnored s (m.add z) l := by
  obtain ⟨_,_,hz,ho⟩ := add_spec hm hf
  refine ⟨h.normal, fun x => ?_, ?_⟩
  · rw [h.occupied, ho, List.mem_cons]
    tauto
  · have he := h.mass
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at he
    omega

theorem WithIgnored.descend {s m : Side} {l : List ℤ} {z : ℤ}
    (h : WithIgnored s m l) (hf : ¬ s.occupied z) :
    WithIgnored (s.add z) m (z::l) := by
  obtain ⟨_,hs,hz,ho⟩ := add_spec h.normal hf
  refine ⟨hs, fun x => ?_, ?_⟩
  · rw [ho, h.occupied, List.mem_cons]
    tauto
  · have he := h.mass
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem WithIgnored.same_minimum {s m : Side} {l : List ℤ} {x z : ℤ}
    (h : WithIgnored s m l) (hc : m.candidate x = some z) (hl : z ∉ l) :
    ¬ s.occupied z ∧ Jump x z ∧ ∀ y, ¬ s.occupied y → Jump x y → z ≤ y := by
  obtain ⟨hf,hj,hm⟩ := candidate_spec hc
  refine ⟨fun hz => (h.occupied z).mp hz |>.elim hf hl, hj, fun y hy => ?_⟩
  exact hm y (fun hy' => hy ((h.occupied y).mpr (.inl hy')))

theorem WithIgnored.withExtras {s m : Side} {l : List ℤ}
    (h : WithIgnored s m l) :
    (∀ x, s.occupied x ↔ (m.withExtras l).occupied x) ∧
    s.mass = (m.withExtras l).mass := by
  refine ⟨fun x => (h.occupied x).trans (occupied_withExtras _ _ _).symm, ?_⟩
  rw [mass_withExtras]
  exact h.mass

end Side

/-- Check the true next choice while ignoring visits strictly above the selected modulus. -/
theorem ignored_next {b : Bool} {s m t : Side} {l : List ℤ} {x z : ℤ}
    (h : Side.WithIgnored s m l) (hc : m.candidate x = some z)
    (hx : 0 < x) (hz : 0 < z) (hl : z ∉ l) (hq : z < t.p) :
    (oriented b s t x).Next (signed b z) := by
  obtain ⟨hf,hj,hm⟩ := h.same_minimum hc hl
  apply oriented_next_same_min hx hz hf hj hm
  intro y _ hy _
  have : t.p ≤ y := by
    by_contra hn
    exact hy (.inl (by omega))
  omega

theorem oriented_equiv_active {b : Bool} {s m t : Side} {x : ℤ}
    (hm : m.Normal) (ht : t.Normal) (hp : 1 ≤ m.p) (hq : 1 ≤ t.p)
    (hu : ∀ w, m.occupied w ↔ s.occupied w) (hz : m.mass = s.mass) :
    (oriented b s t x).Equivalent (oriented b m t x) := by
  refine ⟨oriented_normal hm ht hp hq, by rw [oriented_last, oriented_last], ?_, ?_⟩
  · intro w
    by_cases hp : 0 < w
    · cases b <;> simp [oriented, Walk.used, hp, hu]
    · by_cases hn : w < 0 <;> cases b <;> simp [oriented, Walk.used, hp, hn, hu]
  · rw [oriented_size, oriented_size, hz]

end A379059

/- Discesa.lean -/

namespace A379059

namespace Side

/-- Above the low profiles, subtract the greatest square that stays above the free minimum.
If it hits a low obstacle, the preceding square leaves a residual beyond all those obstacles. -/
theorem descent_minimum {s m : Side} {l : List ℤ} {x : ℤ}
    (h : WithIgnored s m l)
    (hx : m.p + 256 ≤ x)
    (hlo : ∀ w ∈ m.extra, w ≤ m.p + 12)
    (hhi : ∀ w ∈ l, x ≤ w) :
    ∃ z, m.p ≤ z ∧ z ≤ x-225 ∧ ¬ s.occupied z ∧ Jump x z ∧
      2*(z-m.p) ≤ x-m.p ∧ (z-m.p).toNat.sqrt < (x-m.p).toNat.sqrt ∧
      ∀ y, ¬ s.occupied y → Jump x y → z ≤ y := by
  let d := (x-m.p).toNat
  let r := d.sqrt
  have hd : (d : ℤ) = x-m.p := by dsimp [d]; omega
  have hs : (r : ℤ)^2 ≤ x-m.p := by
    have hh := Nat.sqrt_le' d
    rw [← hd]
    exact_mod_cast (show r^2 ≤ d from hh)
  have hr : 16 ≤ r := by
    apply Nat.le_sqrt'.2
    have hd' : 256 ≤ d := by omega
    exact hd'
  let j := if x-(r : ℤ)^2 ∈ m.extra then r-1 else r
  let z := x-(j : ℤ)^2
  have hjr : j ≤ r := by
    simp only [j]
    split <;> omega
  have hj : 15 ≤ j := by
    simp only [j]
    split <;> omega
  have hsq := sq_le_sq hjr
  have hj' := sq_le_sq hj
  change (15 : ℤ)^2 ≤ (j : ℤ)^2 at hj'
  have hzlo : m.p ≤ z := by dsimp [z]; omega
  have hzhi : z ≤ x-225 := by dsimp [z]; omega
  have hf : ¬ s.occupied z := by
    rw [h.occupied]
    rintro (hf | hf)
    · rcases hf with hf | hf
      · omega
      · have hb := hlo _ hf
        by_cases hit : x-(r : ℤ)^2 ∈ m.extra
        · have e : (j : ℤ) = (r : ℤ)-1 := by simp [j, hit]; omega
          have hdiff : (r : ℤ)^2 - (j : ℤ)^2 = 2*(r : ℤ)-1 := by rw [e]; ring
          dsimp [z] at hb
          omega
        · exact hit (by simpa [z,j,hit] using hf)
    · have hh := hhi z hf
      omega
  have hnext : x-m.p < ((r : ℤ)+1)^2 := by
    have hh := Nat.lt_succ_sqrt' d
    rw [← hd]
    exact_mod_cast hh
  have hjlo : r-1 ≤ j := by simp only [j]; split <;> omega
  have hjlo' := sq_le_sq hjlo
  have hcast : ((r-1 : ℕ) : ℤ) = (r : ℤ)-1 := by omega
  rw [hcast] at hjlo'
  have hr' : (16 : ℤ) ≤ r := by omega
  have hlin : 16*(r : ℤ) ≤ (r : ℤ)^2 := by
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ r by omega)
      (show 0 ≤ (r : ℤ)-16 by omega)]
  have hres : z-m.p < 4*(r : ℤ) := by
    dsimp [z]
    nlinarith only [hnext,hjlo']
  have hhalf : 2*(z-m.p) ≤ x-m.p := by omega
  have hroot : (z-m.p).toNat.sqrt < r := by
    apply lt_of_not_ge
    intro h
    have hh := Nat.le_sqrt'.1 h
    have hh' : (r : ℤ)^2 ≤ z-m.p := by
      have hh'' : ((z-m.p).toNat : ℤ) = z-m.p := by omega
      rw [← hh'']
      exact_mod_cast hh
    omega
  refine ⟨z,hzlo,hzhi,hf,(jump_iff_sq _ _).mpr ⟨j,by omega,.inr rfl⟩,hhalf,hroot,?_⟩
  intro y hy jy
  obtain ⟨u, hu, he | he⟩ := (jump_iff_sq _ _).mp jy
  · have := sq_pos hu
    omega
  · have hym : m.p ≤ y := by
      by_contra hn
      exact hy ((h.occupied y).mpr (.inl (.inl (by omega))))
    have hu₂ : (u : ℤ)^2 ≤ d := by omega
    have hur : u ≤ r := Nat.le_sqrt'.mpr (by exact_mod_cast hu₂)
    have huj : u ≤ j := by
      simp only [j]
      split
      · rename_i hit
        have hne : u ≠ r := by
          intro hEq
          subst u
          exact hy ((h.occupied y).mpr (.inl (.inr (by simpa [he] using hit))))
        omega
      · exact hur
    have := sq_le_sq huj
    dsimp [z]
    omega

end Side
end A379059

/- Periodi.lean -/

namespace A379059

/-- Cursor and extra visits relative to the least free modulus. -/
structure Mode where
  v : ℤ
  extra : List ℤ
  deriving DecidableEq, Repr

namespace Mode

def atBase (u : Mode) (p : ℤ) : Side := (⟨0, u.extra⟩ : Side).shift p

def read (s : Side) (x : ℤ) : Mode := ⟨x - s.p, s.extra.map (· - s.p)⟩

def update (s : Side) (x : ℤ) : Side × ℤ := (s.add x, x)

def modes : List Mode :=
  [⟨-5, [1,2,3,4,6]⟩, ⟨-3, []⟩, ⟨-2, []⟩, ⟨-1, []⟩,
   ⟨1, [1]⟩, ⟨1, [1,2]⟩, ⟨2, [2]⟩,
   ⟨7, [1,2,3,4,6,7,11]⟩, ⟨8, [1,2,3,4,6,7,8,11]⟩,
   ⟨9, [1,2,3,4,6,7,8,9,11]⟩, ⟨11, [1,2,3,4,6,11]⟩]

def profiles : List (List ℤ) :=
  [[], [1], [1,2], [1,2,3], [1,2,3,4], [1,2,3,4,5,6], [1,2,3,4,5,6,7],
   [1,2,3,4,6], [1,2,3,6], [1,2,3,6,7], [1,2,3,6,7,8,11], [1,2,4],
   [1,2,4,5,6], [1,2,4,11], [1,2,6], [1,3,7], [1,4,5], [1,4,6], [1,5],
   [1,6], [1,6,10], [2], [2,3,4,7], [2,3,4,7,8,12], [2,4], [2,4,8], [3]]

def mu (u : Mode) : ℤ := min u.v 0

def Periodic (s : Side) (x : ℤ) : Prop := read s x ∈ modes

@[simp] theorem atBase_p (u : Mode) (p : ℤ) : (u.atBase p).p = p := by
  simp [atBase, Side.shift]

@[simp] theorem atBase_read (s : Side) (x : ℤ) : (read s x).atBase s.p = s := by
  cases s with
  | mk p e =>
    simp [read, atBase, Side.shift, List.map_map, Function.comp_def]

@[simp] theorem read_shift (s : Side) (x c : ℤ) :
    read (s.shift c) (x+c) = read s x := by
  simp only [read, Side.shift, List.map_map]
  congr 1
  · omega
  · apply List.map_congr_left
    intro w _
    change w + c - (s.p + c) = w - s.p
    omega

@[simp] theorem read_atBase (u : Mode) (p : ℤ) :
    read (u.atBase p) (u.v+p) = u := by
  rw [atBase, read_shift]
  cases u
  simp [read]

/-- Every member of a finite list satisfies a decidable predicate when its Boolean check passes. -/
theorem all_mem {α : Type} {P : α → Prop} [∀ x, Decidable (P x)] {l : List α}
    (h : l.all (fun a => decide (P a)) = true) {x : α} (hx : x ∈ l) : P x := by
  have he := List.all_eq_true.mp h x hx
  simpa using he

def periodCheck (u : Mode) : Prop :=
  (-5 ≤ u.v ∧ u.v ≤ 11) ∧ u.extra.length ≤ 11 ∧
  match (u.atBase 0).candidate u.v with
  | none => False
  | some z =>
    let t := (u.atBase 0).add z
    0 ≤ z ∧ z ≤ 11 ∧ t.p ≤ 5 ∧ Periodic t z ∧ u.mu ≤ t.p + (read t z).mu

instance (u : Mode) : Decidable (periodCheck u) := by
  unfold periodCheck
  split
  · infer_instance
  · unfold Periodic
    infer_instance

theorem period_catalogue : modes.all (fun a => decide (periodCheck a)) = true := by decide +kernel

theorem profile_catalogue :
    profiles.all (fun e => e.all (fun z => decide (1 ≤ z ∧ z ≤ (12 : ℤ)))) = true := by
  decide

theorem profile_range {e : List ℤ} (he : e ∈ profiles) {z : ℤ} (hz : z ∈ e) :
    1 ≤ z ∧ z ≤ 12 := by
  have hr := List.all_eq_true.mp profile_catalogue e he
  simpa using List.all_eq_true.mp hr z hz

theorem Periodic.step {s : Side} {x : ℤ} (hs : Periodic s x) :
    s.p - 5 ≤ x ∧ x ≤ s.p + 11 ∧ s.extra.length ≤ 11 ∧
    ∃ z, s.candidate x = some z ∧ s.p ≤ z ∧ z ≤ s.p + 11 ∧
      (s.add z).p ≤ s.p + 5 ∧ Periodic (s.add z) z ∧
      s.p + (read s x).mu ≤ (s.add z).p + (read (s.add z) z).mu := by
  let u := read s x
  have hu : u ∈ modes := hs
  have hc := all_mem period_catalogue hu
  unfold periodCheck at hc
  have h₁ : u.v = x - s.p := rfl
  have h₂ : u.extra.length = s.extra.length := by simp [u,read]
  have hnorm : (u.atBase 0).shift s.p = s := by
    have h : (u.atBase 0).shift s.p = u.atBase s.p := by
      simp [atBase, Side.shift, List.map_map, Function.comp_def]
    exact h.trans (atBase_read s x)
  have hcursor : u.v + s.p = x := by omega
  have hcs := Side.candidate_shift s.p (u.atBase 0) u.v
  rw [hnorm, hcursor] at hcs
  cases h : (u.atBase 0).candidate u.v with
  | none => simp [h] at hc
  | some z =>
    rw [h] at hc hcs
    obtain ⟨⟨hx₁, hx₂⟩, hlen, hz₁, hz₂, hp, hn, hm⟩ := hc
    let t := (u.atBase 0).add z
    have ht : s.add (z+s.p) = t.shift s.p := by
      have h := Side.add_shift s.p z (u.atBase 0)
      rw [hnorm] at h
      exact h
    change t.p ≤ 5 at hp
    change u.mu ≤ t.p + (read t z).mu at hm
    refine ⟨by omega, by omega, by omega, z+s.p, hcs,
      by omega, by omega, ?_, ?_, ?_⟩
    · rw [ht]
      change t.p + s.p ≤ s.p + 5
      omega
    · simpa only [Periodic, ht, read_shift] using hn
    · rw [ht, read_shift]
      change s.p + u.mu ≤ t.p + s.p + (read t z).mu
      omega

end Mode
end A379059

/- FasiFinite.lean -/

namespace A379059

namespace Mode

/-- The state just before the first crossing of a half-square. -/
structure Departure where
  eta : ℤ
  positive : Bool
  p : ℤ
  u : Mode
  y : ℤ
  deriving DecidableEq, Repr

def prefersCross (positive : Bool) (y z : ℤ) : Bool :=
  decide (y < z) || (!positive && y == z)

def cut : List (ℤ × Mode) :=
  [-64, -63, -62, -61, -60].flatMap (fun p => modes.map (fun u => (p,u)))

/-- The first crossing assumes magnitudes at distance from the new centre. -/
def firstCross (eta : ℤ) (positive : Bool) : ℕ → Side → ℤ → Option Departure
  | 0, _, _ => none
  | fuel+1, s, x => do
    let z ← s.candidate x
    let y := eta-x
    if y < -20 then none
    else if prefersCross positive y z then
      if -9 ≤ s.p ∧ -7 ≤ y ∧ y ≤ 2 ∧ x ≤ 20 then
        some ⟨eta, positive, s.p, read s x, y⟩
      else none
    else if z ≤ 20 then firstCross eta positive fuel (s.add z) z else none

def departures : List Departure :=
  [⟨0, false, -9, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -2⟩,
   ⟨0, false, -8, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -3⟩,
   ⟨0, false, -7, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -4⟩,
   ⟨0, false, -6, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -5⟩,
   ⟨0, false, -5, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -6⟩,
   ⟨0, false, -1, ⟨2, [2]⟩, -1⟩,
   ⟨0, false, 0, ⟨-2, []⟩, 2⟩,
   ⟨0, false, 0, ⟨1, [1]⟩, -1⟩,
   ⟨0, false, 1, ⟨-3, []⟩, 2⟩,
   ⟨0, false, 1, ⟨-2, []⟩, 1⟩,
   ⟨0, false, 1, ⟨-1, []⟩, 0⟩,
   ⟨0, true, -8, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -3⟩,
   ⟨0, true, -7, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -4⟩,
   ⟨0, true, -6, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -5⟩,
   ⟨0, true, -5, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -6⟩,
   ⟨0, true, -4, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -7⟩,
   ⟨0, true, -1, ⟨2, [2]⟩, -1⟩,
   ⟨0, true, 0, ⟨1, [1]⟩, -1⟩,
   ⟨0, true, 0, ⟨2, [2]⟩, -2⟩,
   ⟨0, true, 1, ⟨-2, []⟩, 1⟩,
   ⟨0, true, 1, ⟨-1, []⟩, 0⟩,
   ⟨0, true, 1, ⟨1, [1]⟩, -2⟩,
   ⟨1, false, -8, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -2⟩,
   ⟨1, false, -7, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -3⟩,
   ⟨1, false, -6, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -4⟩,
   ⟨1, false, -5, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -5⟩,
   ⟨1, false, -4, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -6⟩,
   ⟨1, false, -1, ⟨2, [2]⟩, 0⟩,
   ⟨1, false, 0, ⟨1, [1]⟩, 0⟩,
   ⟨1, false, 0, ⟨2, [2]⟩, -1⟩,
   ⟨1, false, 1, ⟨-2, []⟩, 2⟩,
   ⟨1, false, 1, ⟨-1, []⟩, 1⟩,
   ⟨1, false, 1, ⟨1, [1]⟩, -1⟩,
   ⟨1, true, -8, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -2⟩,
   ⟨1, true, -7, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -3⟩,
   ⟨1, true, -6, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -4⟩,
   ⟨1, true, -5, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -5⟩,
   ⟨1, true, -4, ⟨11, [1, 2, 3, 4, 6, 11]⟩, -6⟩,
   ⟨1, true, 0, ⟨2, [2]⟩, -1⟩,
   ⟨1, true, 1, ⟨-2, []⟩, 2⟩,
   ⟨1, true, 1, ⟨1, [1]⟩, -1⟩,
   ⟨1, true, 2, ⟨-3, []⟩, 2⟩,
   ⟨1, true, 2, ⟨-2, []⟩, 1⟩,
   ⟨1, true, 2, ⟨-1, []⟩, 0⟩]

def firstCrossCheck (eta : ℤ) (positive : Bool) (i : ℤ × Mode) : Bool :=
  match firstCross eta positive 120 (i.2.atBase i.1) (i.2.v+i.1) with
  | none => false
  | some d => decide (d ∈ departures)

/-- Bounded return on one side, with a ceiling on visits and on the count error. -/
instance (s : Side) (x : ℤ) : Decidable (Periodic s x) :=
  inferInstanceAs (Decidable (read s x ∈ modes))

def oneSide (ceiling discrepancy : ℤ) : ℕ → Side → ℤ → Option (Side × ℤ)
  | 0, _, _ => none
  | fuel+1, s, x =>
    if decide (Periodic s x) then some (s,x)
    else do
      let z ← s.candidate x
      if z ≤ ceiling ∧ |s.mass-z| ≤ discrepancy then
        oneSide ceiling discrepancy fuel (s.add z) z
      else none

def lowCheck (e : List ℤ) (z : ℕ) : Bool :=
  let w : ℤ := z
  if w ∈ e then true
  else
    let s : Side := ⟨0,e⟩
    if z < 64 then (oneSide (w+40) 35 300 (s.add w) w).isSome
    else
      match s.candidate w with
      | none => false
      | some v => decide (0 ≤ v ∧ v < 64 ∧ v+40 < w ∧ |s.mass-v| ≤ 36)

def obstacleCheck (u : Mode) : Bool :=
  let s := u.atBase 0
  match s.candidate u.v with
  | none => false
  | some z => (oneSide (z+29) 16 160 (s.add z) u.v).isSome

/-- Both sides in coordinates measured from the new half-square. -/
structure Local where
  positive : Bool
  active : Side
  passive : Side
  x : ℤ
  deriving DecidableEq, Repr

def localStart (d : Departure) (i : ℤ × Mode) : Local :=
  let s := i.2.atBase i.1
  ⟨!d.positive, ⟨s.p, s.extra ++ [d.y]⟩, d.u.atBase d.p, i.2.v+i.1⟩

def SideBelow (s : Side) (b : ℤ) : Prop := s.p ≤ b+1 ∧ ∀ z ∈ s.extra, z ≤ b

instance (s : Side) (b : ℤ) : Decidable (SideBelow s b) :=
  inferInstanceAs (Decidable (s.p ≤ b+1 ∧ ∀ z ∈ s.extra, z ≤ b))

def localFinish (eta : ℤ) (s : Local) : Prop :=
  Periodic s.active s.x ∧ eta - s.passive.p < s.active.p + (read s.active s.x).mu

instance (eta : ℤ) (s : Local) : Decidable (localFinish eta s) :=
  inferInstanceAs (Decidable (read s.active s.x ∈ modes ∧
    eta - s.passive.p < s.active.p + (read s.active s.x).mu))

def localGood (s : Local) : Prop :=
  0 ≤ s.active.p ∧ SideBelow s.active 36 ∧ -2 ≤ s.passive.p ∧
  SideBelow s.passive 15 ∧ (s.passive.extra.map (· - s.passive.p)) ∈ profiles

instance (s : Local) : Decidable (localGood s) := by
  unfold localGood
  infer_instance

def Local.cross (s : Local) (eta z : ℤ) : Bool :=
  !decide (s.passive.occupied (eta-s.x)) && prefersCross s.positive (eta-s.x) z

def Local.choice (s : Local) (eta z : ℤ) : ℤ :=
  if s.cross eta z then eta-s.x else z

def Local.step (s : Local) (eta z : ℤ) : Local :=
  let y := eta-s.x
  if s.cross eta z then ⟨!s.positive,s.passive.add y,s.active,y⟩
  else ⟨s.positive,s.active.add z,s.passive,z⟩

def localRun (eta : ℤ) : ℕ → Local → Option Local
  | 0, _ => none
  | fuel+1, s =>
    if localFinish eta s then
      if localGood s then some s else none
    else do
      let z ← s.active.candidate s.x
      let w := s.choice eta z
      if -69 ≤ s.x ∧ s.x ≤ 36 ∧ -64 ≤ w ∧ w ≤ 36 then
        localRun eta fuel (s.step eta z)
      else none

def localCheck (d : Departure) (i : ℤ × Mode) : Bool :=
  (localRun d.eta 120 (localStart d i)).isSome

/-- The finite assertions checked independently by kernel evaluation. -/
structure Certificates : Prop where
  all_firstCross :
    ([0,1] : List ℤ).all (fun eta =>
      [false,true].all (fun sign => cut.all (firstCrossCheck eta sign))) = true
  all_obstacles : modes.all obstacleCheck = true
  all_low : profiles.all (fun e => (List.range 256).all (lowCheck e)) = true
  all_local : departures.all (fun d => cut.all (localCheck d)) = true

end Mode
end A379059

/- Traiettorie.lean -/

namespace A379059

namespace Mode

theorem below_of_occupied {s : Side} {b : ℤ} (h : ∀ z, s.occupied z → z ≤ b) :
    SideBelow s b := by
  refine ⟨?_, fun z hz => h z (.inr hz)⟩
  have hd := h (s.p-1) (.inl (by omega))
  omega

theorem SideBelow.occupied_le {s : Side} {b z : ℤ} (h : SideBelow s b)
    (hz : s.occupied z) : z ≤ b := by
  rcases hz with hz | hz
  · have := h.1
    omega
  · exact h.2 _ hz

theorem SideBelow.add {s : Side} {z b : ℤ} (h : SideBelow s b)
    (hs : s.Normal) (hf : ¬ s.occupied z) (hz : z ≤ b) :
    SideBelow (s.add z) b := by
  apply below_of_occupied
  intro w hw
  rcases ((Side.add_spec hs hf).2.2.2 w).mp hw with rfl | hw
  · exact hz
  · exact h.occupied_le hw

theorem SideBelow.mass_le {s : Side} {b : ℤ} (h : SideBelow s b) (hs : s.Normal) :
    s.mass ≤ b+1 := by
  have hsub : s.extra.toFinset ⊆ Finset.Ioc s.p b := by
    intro x hx
    have hm := List.mem_toFinset.mp hx
    exact Finset.mem_Ioc.mpr ⟨hs.2 x hm, h.2 x hm⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hs.1, Int.card_Ioc] at hcard
  have hp := h.1
  unfold Side.mass
  omega

theorem SideBelow.shift {s : Side} {b : ℤ} (h : SideBelow s b) (c : ℤ) :
    SideBelow (s.shift c) (b+c) := by
  apply below_of_occupied
  intro z hz
  have hh := (Side.occupied_shift c (z-c) s).mp (by simpa using hz)
  have := h.occupied_le hh
  omega

/-- Single-side trace with the bounds needed for every intermediate term. -/
inductive SingleTrace (bound error : ℤ) : Side → ℤ → ℕ → Side → ℤ → Prop
  | nil (s : Side) (x : ℤ) : SingleTrace bound error s x 0 s x
  | cons {s t : Side} {x z y : ℤ} {n : ℕ} :
      s.candidate x = some z → z ≤ bound → |s.mass-z| ≤ error →
      SingleTrace bound error (s.add z) z n t y →
      SingleTrace bound error s x (n+1) t y

theorem oneSide_sound {b e : ℤ} {fuel : ℕ} {s t : Side} {x y : ℤ}
    (h : oneSide b e fuel s x = some (t,y)) :
    Periodic t y ∧ ∃ n, SingleTrace b e s x n t y := by
  induction fuel generalizing s x with
  | zero => simp [oneSide] at h
  | succ fuel ih =>
    by_cases hp : Periodic s x
    · simp [oneSide, hp] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨hp,0,.nil _ _⟩
    · cases hc : s.candidate x with
      | none => simp [oneSide, hp, hc] at h
      | some z =>
        by_cases hz : z ≤ b ∧ |s.mass-z| ≤ e
        · have hh : oneSide b e fuel (s.add z) z = some (t,y) := by
            simpa [oneSide, hp, hc, hz] using h
          obtain ⟨ht,n,hn⟩ := ih hh
          exact ⟨ht,n+1,.cons hc hz.1 hz.2 hn⟩
        · simp [oneSide, hp, hc, hz] at h

theorem SingleTrace.shift {b e : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace b e s x n t y) (c : ℤ) :
    SingleTrace (b+c) e (s.shift c) (x+c) n (t.shift c) (y+c) := by
  induction h with
  | nil => exact .nil _ _
  | @cons s t x z y n hc hb he _ ih =>
    have hh := Side.candidate_shift c s x
    rw [hc] at hh
    refine .cons (z := z+c) (by exact hh) (by omega) ?_ ?_
    · rwa [Side.mass_shift, show s.mass+c-(z+c) = s.mass-z by omega]
    · rwa [Side.add_shift]

theorem low_case (cert : Certificates) {l : List ℤ} (hl : l ∈ profiles) {z : ℕ} (h₁ : z < 64)
    (h₂ : (z : ℤ) ∉ l) :
    ∃ n t y, Periodic t y ∧
      SingleTrace ((z : ℤ)+40) 35 ((⟨0,l⟩ : Side).add z) z n t y := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp cert.all_low l hl) z
    (List.mem_range.mpr (by omega : z < 256))
  simp only [lowCheck, if_neg h₂, if_pos h₁] at hh
  obtain ⟨⟨t,y⟩,ht⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨hp,n,hn⟩ := oneSide_sound ht
  exact ⟨n,t,y,hp,hn⟩

theorem low_jump_normal (cert : Certificates) {l : List ℤ} (hl : l ∈ profiles)
    {z : ℕ} (hlo : 64 ≤ z) (hhi : z < 256) (hf : (z : ℤ) ∉ l) :
    let s : Side := ⟨0,l⟩
    ∃ w, s.candidate z = some w ∧ 0 ≤ w ∧ w < 64 ∧
      w+40 < (z : ℤ) ∧ |s.mass-w| ≤ 36 := by
  let s : Side := ⟨0,l⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp cert.all_low l hl) z
    (List.mem_range.mpr hhi)
  have hlo' : ¬z < 64 := by omega
  simp only [lowCheck, if_neg hf, if_neg hlo'] at hh
  change (match s.candidate (z : ℤ) with
    | none => false
    | some w => decide (0 ≤ w ∧ w < 64 ∧ w+40 < (z : ℤ) ∧ |s.mass-w| ≤ 36)) = true at hh
  cases hc : s.candidate (z : ℤ) with
  | none => simp [hc] at hh
  | some w =>
    rw [hc] at hh
    exact ⟨w,hc,of_decide_eq_true hh⟩

theorem obstacle_case (cert : Certificates) {s : Side} {x z : ℤ} (hs : Periodic s x)
    (hc : s.candidate x = some z) :
    ∃ n t y, Periodic t y ∧ SingleTrace (z+29) 16 (s.add z) x n t y := by
  let u := read s x
  let m := u.atBase 0
  have hu : u ∈ modes := hs
  have hh := List.all_eq_true.mp cert.all_obstacles u hu
  have he : m.shift s.p = s := by
    change (u.atBase 0).shift s.p = s
    rw [show (u.atBase 0).shift s.p = u.atBase s.p by simp [atBase, Side.shift]]
    exact atBase_read s x
  have hx : u.v+s.p = x := by dsimp [u,read]; omega
  have htrans := Side.candidate_shift s.p m u.v
  rw [he,hx,hc] at htrans
  cases hd : m.candidate u.v with
  | none => simp [hd] at htrans
  | some w =>
    have hz : w+s.p = z := by simpa [hd,eq_comm] using htrans
    change (match m.candidate u.v with
      | none => false
      | some z => (oneSide (z+29) 16 160 (m.add z) u.v).isSome) = true at hh
    rw [hd] at hh
    obtain ⟨⟨t,y⟩,ht⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨hp,n,hn⟩ := oneSide_sound ht
    have ha := hn.shift s.p
    rw [← Side.add_shift, he, hx, hz, show w+29+s.p = z+29 by omega] at ha
    refine ⟨n,t.shift s.p,y+s.p,?_,ha⟩
    simpa [Periodic] using hp

end Mode
end A379059

/- CorsaPeriodica.lean -/

namespace A379059.Mode

/-- Advance the periodic model to the first free-minimum cut. -/
theorem periodic_to_cut (cutoff : ℤ) {s : Side} {x : ℤ}
    (hn : s.Normal) (hp : Periodic s x) (hb : s.p ≤ cutoff+4) :
    ∃ n t y, SingleTrace (cutoff+10) 11 s x n t y ∧
      t.Normal ∧ Periodic t y ∧ cutoff ≤ t.p ∧ t.p ≤ cutoff+4 ∧
      s.p + (read s x).mu ≤ t.p + (read t y).mu := by
  let remaining := fun v : Side => (cutoff+12-v.mass).toNat
  suffices h : ∀ (j : ℕ) (s : Side) (x : ℤ), remaining s = j →
      s.Normal → Periodic s x → s.p ≤ cutoff+4 →
      ∃ n t y, SingleTrace (cutoff+10) 11 s x n t y ∧
        t.Normal ∧ Periodic t y ∧ cutoff ≤ t.p ∧ t.p ≤ cutoff+4 ∧
        s.p + (read s x).mu ≤ t.p + (read t y).mu by
    exact h _ _ _ rfl hn hp hb
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s x hj hn hp hb
    by_cases h : cutoff ≤ s.p
    · exact ⟨0,s,x,.nil _ _,hn,hp,h,hb,le_rfl⟩
    · obtain ⟨_,_,hlen,z,hc,hz,hz',hp',hper,hmu⟩ := hp.step
      have hf := (Side.candidate_spec hc).1
      obtain ⟨_,hN,hm,_⟩ := Side.add_spec hn hf
      have hdec : remaining (s.add z) < j := by
        dsimp [remaining] at hj ⊢
        have hl : s.mass ≤ cutoff+10 := by unfold Side.mass; omega
        omega
      obtain ⟨n,t,y,ht,htn,htp,ht₁,ht₂,ht₃⟩ :=
        ih _ hdec (s.add z) z rfl hN hper (by omega)
      refine ⟨n+1,t,y,.cons hc (by omega) ?_ ht,htn,htp,ht₁,ht₂,?_⟩
      · rw [abs_le]
        unfold Side.mass
        omega
      · exact le_trans hmu ht₃

/-- If a modulus is still free, the periodic model eventually proposes it.
All previous choices stay within eleven of that modulus. -/
theorem periodic_to_obstacle {s : Side} {x b : ℤ}
    (hn : s.Normal) (hp : Periodic s x) (hf : ¬ s.occupied b) :
    ∃ n t y, SingleTrace (b+11) 11 s x n t y ∧
      t.Normal ∧ Periodic t y ∧ t.candidate y = some b := by
  let remaining := fun v : Side => (b+12-v.mass).toNat
  suffices h : ∀ (j : ℕ) (s : Side) (x : ℤ), remaining s = j →
      s.Normal → Periodic s x → ¬ s.occupied b →
      ∃ n t y, SingleTrace (b+11) 11 s x n t y ∧
        t.Normal ∧ Periodic t y ∧ t.candidate y = some b by
    exact h _ _ _ rfl hn hp hf
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s x hj hn hp hf
    obtain ⟨_,_,hlen,z,hc,hz,hz',_,hper,_⟩ := hp.step
    by_cases he : z = b
    · exact ⟨0,s,x,.nil _ _,hn,hp,he ▸ hc⟩
    · have hpb : s.p ≤ b := by
        by_contra hneg
        exact hf (.inl (by omega))
      obtain ⟨_,hN,hm,hocc⟩ := Side.add_spec hn (Side.candidate_spec hc).1
      have hfree : ¬ (s.add z).occupied b := fun h =>
        ((hocc b).mp h).elim (fun h => he h.symm) hf
      have hdec : remaining (s.add z) < j := by
        dsimp [remaining] at hj ⊢
        have hl : s.mass ≤ b+11 := by unfold Side.mass; omega
        omega
      obtain ⟨n,t,y,ht,htn,htp,htc⟩ := ih _ hdec (s.add z) z rfl hN hper hfree
      refine ⟨n+1,t,y,.cons hc (by omega) ?_ ht,htn,htp,htc⟩
      rw [abs_le]
      unfold Side.mass
      omega

end A379059.Mode

/- Centri.lean -/

namespace A379059

theorem indexBound_of_error {r k : ℕ} {x q : ℤ} {b : Bool}
    (hr : 1000 ≤ r) (hx : centre r-2 ≤ x) (hq : 0 ≤ q)
    (hq₂ : q^2 ≤ 4*((r : ℤ)+5))
    (hd : |(k : ℤ)-2*x| ≤ (r : ℤ)+60+q) :
    IndexBound k (signed b x) := by
  have hx0 : 0 < x := by have := centre_large hr; omega
  cases b
  · intro h
    change 0 < -x at h
    omega
  · exact fun _ => ⟨r,q,hx,hq,hq₂,hd⟩

theorem indexBound_of_small_error {r k : ℕ} {x : ℤ} {b : Bool}
    (hr : 1000 ≤ r) (hx : centre r-2 ≤ x)
    (hd : |(k : ℤ)-2*x| ≤ (r : ℤ)+60) :
    IndexBound k (signed b x) :=
  indexBound_of_error (q := 0) hr hx (by omega) (by simp; omega) (by simpa using hd)

end A379059

/- Induzione.lean -/

namespace A379059

open A379059.Sequence

/-- Conditions at the end of one half-square band. -/
def Band (r : ℕ) (w : Walk) : Prop :=
  ∃ (b : Bool) (s t : Side) (x : ℤ),
    w = oriented b s t x ∧ Mode.Periodic s x ∧
    centre r ≤ s.p ∧ Mode.SideBelow s (centre r + 36) ∧
    centre r - 2 ≤ t.p ∧ Mode.SideBelow t (centre r + 15) ∧
    (t.extra.map (· - t.p)) ∈ Mode.profiles ∧
    (r : ℤ)^2 - t.p < s.p + (Mode.read s x).mu

def baseEnd : Walk := ⟨⟨500001,[]⟩,⟨500002,[]⟩,-500001⟩

theorem base_band : Band 1000 baseEnd := by
  refine ⟨false, ⟨500002,[]⟩, ⟨500001,[]⟩, 500001, rfl, ?_⟩
  decide +kernel

end A379059

/- Solleva.lean -/

namespace A379059.Mode

theorem SingleTrace.occupied_mono {b e : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace b e s x n t y) (hn : s.Normal) {w : ℤ} (hw : s.occupied w) :
    t.occupied w := by
  induction h with
  | nil => exact hw
  | cons hc _ _ _ ih =>
    obtain ⟨_,hs,_,ho⟩ := Side.add_spec hn (Side.candidate_spec hc).1
    exact ih hs ((ho w).mpr (.inr hw))

theorem SingleTrace.end_below {ceiling error : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace ceiling error s x n t y) {b : ℤ} (hb : ceiling ≤ b)
    (hs : s.Normal) (hu : SideBelow s b) : t.Normal ∧ SideBelow t b := by
  induction h with
  | nil => exact ⟨hs,hu⟩
  | cons hc hz _ _ ih =>
    have hf := (Side.candidate_spec hc).1
    exact ih (Side.add_spec hs hf).2.1 (hu.add hs hf (by omega))

theorem SingleTrace.cursor_pos {ceiling error : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace ceiling error s x n t y) (hs : s.Normal)
    (hp : 1 ≤ s.p) (hx : 0 < x) : 0 < y := by
  induction h with
  | nil => exact hx
  | cons hc _ _ _ ih =>
    have hf := (Side.candidate_spec hc).1
    have ha := Side.add_spec hs hf
    have hz := Walk.candidate_ge_p hc
    exact ih ha.2.1 (by omega) (by omega)

/-- Lift a bounded one-side trace through obstacles and the other sign. -/
theorem SingleTrace.lift {ceiling error dist q : ℤ} {m f : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace ceiling error m x n f y) {s t : Side} {l : List ℤ}
    {r k : ℕ} {b : Bool} (hr : 1000 ≤ r) (ha : centre r-2 ≤ m.p) (hx : 0 < x)
    (hm : m.Normal) (hi : Side.WithIgnored s m l)
    (hsize : (oriented b s t x).size = k)
    (hq : ceiling < t.p) (havoid : ∀ w ∈ l, ceiling < w ∨ ¬ f.occupied w)
    (ht : ∀ z, centre r-2 ≤ z → z ≤ ceiling → |t.mass-1-z| ≤ dist)
    (hd : error+dist+(l.length : ℤ) ≤ (r : ℤ)+60+q)
    (hq₀ : 0 ≤ q) (hquota : q^2 ≤ 4*((r : ℤ)+5)) :
    ∃ u, Segment IndexBound k (oriented b s t x) n (oriented b u t y) ∧
      Side.WithIgnored u f l ∧ centre r-2 ≤ f.p ∧ 0 < y := by
  induction h generalizing k s with
  | nil => exact ⟨s,.nil _ _,hi,ha,hx⟩
  | @cons m f x z y n hc hz he htail ih =>
    obtain ⟨hp,hn,_,ho⟩ := Side.add_spec hm (Side.candidate_spec hc).1
    have hzge := Walk.candidate_ge_p hc
    have hz0 : 0 < z := by have := centre_large hr; omega
    have hno : z ∉ l := by
      intro hl
      rcases havoid _ hl with hlt | hfree
      · omega
      · exact hfree (htail.occupied_mono hn ((ho z).mpr (.inl rfl)))
    have hnext := ignored_next (b := b) hi hc hx hz0 hno (by omega : z < t.p)
    have hnextstate := oriented_insert_same (s := s) (t := t) (x := x) (b := b) hz0
    have hun := hi.step hm (Side.candidate_spec hc).1 hno
    have hmass := (Side.add_spec hi.normal
      (fun hh => (hi.occupied z).mp hh |>.elim (Side.candidate_spec hc).1 hno)).2.2.1
    rw [oriented_size] at hsize
    have hsize' : (oriented b (s.add z) t z).size = ((k+1 : ℕ) : ℤ) := by
      rw [oriented_size]
      omega
    have hcount := hi.mass
    have hdist := ht z (by omega) hz
    have hbound : |((k+1 : ℕ) : ℤ)-2*z| ≤ (r : ℤ)+60+q := by
      rw [abs_le] at he hdist ⊢
      constructor <;> omega
    have hbnd := indexBound_of_error (b := b) hr (by omega : centre r-2 ≤ z) hq₀ hquota hbound
    obtain ⟨u,hu,hu',hfp,hy⟩ :=
      ih (by omega) hz0 hn hun hsize' havoid
    exact ⟨u,.cons hnext hbnd (hnextstate.symm ▸ hu),hu',hfp,hy⟩

end A379059.Mode

/- DiscesaCompleta.lean -/

namespace A379059

theorem descend_until_low {r k : ℕ} {b : Bool} {s m t : Side} {x Y : ℤ} {l : List ℤ}
    (hr : 1000 ≤ r) (ha : centre r-2 ≤ m.p) (hx : m.p+256 ≤ x)
    (hm : m.Normal) (hlo : ∀ w ∈ m.extra, w ≤ m.p+12)
    (hi : Side.WithIgnored s m (x::l))
    (hsep : (x::l).Pairwise (fun a b : ℤ => a+225 ≤ b))
    (hy : ∀ w ∈ x::l, w ≤ Y) (hY : Y ≤ centre (r+1)+2)
    (hq : centre (r+1)-9 ≤ t.p)
    (hmt₁ : centre (r+1)-9 ≤ t.mass) (hmt₂ : t.mass ≤ centre (r+1)+21)
    (hmm : m.mass ≤ centre r+16)
    (hsize : (oriented b s t x).size = k)
    (hbudget : l.length + (x-m.p).toNat.sqrt + 2 ≤ (4*(r+5)).sqrt) :
    ∃ n u z high, Segment IndexBound k (oriented b s t x) n (oriented b u t z) ∧
      m.p ≤ z ∧ z < m.p+256 ∧ ¬m.occupied z ∧
      Side.WithIgnored u (m.add z) high ∧
      (z::high).Pairwise (fun a b : ℤ => a+225 ≤ b) ∧
      (∀ w ∈ z::high, w ≤ Y) ∧ (∀ w ∈ x::l, w ∈ z::high) ∧ high.length + (z-m.p).toNat.sqrt ≤ l.length + (x-m.p).toNat.sqrt ∧
      ((high.length : ℤ)+2)^2 ≤ 4*((r : ℤ)+5) := by
  -- The split at the last low modulus below saves that modulus in the model.
  suffices hh : ∀ (D : ℕ) (k : ℕ) (s : Side) (x : ℤ) (l : List ℤ),
      (x-m.p).toNat = D → m.p ≤ x → Side.WithIgnored s m (x::l) →
      (x::l).Pairwise (fun a b : ℤ => a+225 ≤ b) →
      (∀ w ∈ x::l, w ≤ Y) → (oriented b s t x).size = k →
      l.length + D.sqrt + 2 ≤ (4*(r+5)).sqrt →
      ((x < m.p+256) → ¬m.occupied x) →
      ∃ n u z high, Segment IndexBound k (oriented b s t x) n (oriented b u t z) ∧
        m.p ≤ z ∧ z < m.p+256 ∧ ¬m.occupied z ∧
        Side.WithIgnored u (m.add z) high ∧
        (z::high).Pairwise (fun a b : ℤ => a+225 ≤ b) ∧
        (∀ w ∈ z::high, w ≤ Y) ∧ (∀ w ∈ x::l, w ∈ z::high) ∧ high.length + (z-m.p).toNat.sqrt ≤ l.length + (x-m.p).toNat.sqrt ∧
      ((high.length : ℤ)+2)^2 ≤ 4*((r : ℤ)+5) by
    obtain ⟨n,u,z,high,hn,h₁,h₂,hf,hu,hs,hY',hkeep,hL,hQ⟩ :=
      hh _ k s x l rfl (by omega) hi hsep hy hsize hbudget (by
        intro h hxocc
        rcases hxocc with hxocc | hxocc
        · omega
        · have hlo' := hlo _ hxocc
          omega)
    exact ⟨n,u,z,high,hn,h₁,h₂,hf,hu,hs,hY',hkeep,hL,hQ⟩
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro k s x l hD hx hi hsep hy hsize hbudget hxlow
    have quota (u : ℕ) (hu : u ≤ (4*(r+5)).sqrt) : (u : ℤ)^2 ≤ 4*((r : ℤ)+5) := by
      exact_mod_cast (Nat.le_sqrt'.1 hu)
    by_cases h : x < m.p+256
    · have hq := quota (l.length+2) (by omega)
      push_cast at hq
      exact ⟨0,s,x,l,.nil _ _,hx,h,hxlow h,hi.absorb hm (hxlow h),hsep,hy,
        fun _ h => h,le_rfl,hq⟩
    · have hhi (w : ℤ) (hw : w ∈ x::l) : x ≤ w := by
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · have := (List.pairwise_cons.mp hsep).1 w hw
          omega
      obtain ⟨z,hlo',hup,hf,hj,hhalf,hroot,hmin⟩ :=
        Side.descent_minimum hi (by omega) hlo hhi
      have hyx := hy x (by simp)
      have hz0 : 0 < z := by have := centre_large hr; omega
      have hx0 : 0 < x := by omega
      have hn : (oriented b s t x).Next (signed b z) := by
        apply oriented_next_same_min hx0 hz0 hf hj hmin
        intro w _ hw _
        have hh : t.p ≤ w := by
          by_contra hn
          exact hw (.inl (by omega))
        omega
      have hnext := oriented_insert_same (s := s) (t := t) (x := x) (b := b) hz0
      have hm' := (Side.add_spec hi.normal hf).2.2.1
      rw [oriented_size] at hsize
      have hks : (oriented b (s.add z) t z).size = ((k+1 : ℕ) : ℤ) := by
        rw [oriented_size]
        omega
      have hgap := centre_gap r
      have hmass₁ : m.p ≤ m.mass := by unfold Side.mass; omega
      have hmc := hi.mass
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hmc
      have hbnd : |((k+1 : ℕ) : ℤ)-2*z| ≤ (r : ℤ)+60+(l.length : ℤ) := by
        rw [abs_le]
        constructor <;> omega
      have hbs := indexBound_of_error (b := b) hr (by omega : centre r-2 ≤ z)
        (by positivity) (quota l.length (by omega)) hbnd
      have hdz : (z-m.p).toNat < D := by omega
      have hys : ∀ w ∈ z::x::l, w ≤ Y := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · exact hy w hw
      have hzs : (z::x::l).Pairwise (fun a b : ℤ => a+225 ≤ b) :=
        List.pairwise_cons.mpr ⟨fun w hw => by have := hhi w hw; omega,hsep⟩
      have hzf : ¬m.occupied z := fun hz => hf ((hi.occupied z).mpr (.inl hz))
      have hb' : (x::l).length + (z-m.p).toNat.sqrt + 2 ≤ (4*(r+5)).sqrt := by
        rw [hD] at hroot
        simp only [List.length_cons]
        omega
      obtain ⟨n,u,w,high,hn',hw₁,hw₂,hwf,hu,hs,hy',hkeep,hlen',hq⟩ :=
        ih _ hdz (k+1) (s.add z) z (x::l) rfl hlo' (hi.descend hf) hzs hys hks hb' (fun _ => hzf)
      refine ⟨n+1,u,w,high,.cons hn hbs (hnext.symm ▸ hn'),hw₁,hw₂,hwf,hu,hs,hy',
        fun w hw => hkeep w (List.mem_cons_of_mem _ hw),?_,hq⟩
      simp only [List.length_cons] at hlen'
      omega

end A379059

/- FaseLocale.lean -/

namespace A379059.Mode

inductive LocalTrace (eta : ℤ) : Local → ℕ → Local → Prop
  | nil (s : Local) : LocalTrace eta s 0 s
  | cons {s t : Local} {n : ℕ} {z : ℤ} :
      s.active.candidate s.x = some z →
      -69 ≤ s.x → s.x ≤ 36 → -64 ≤ s.choice eta z → s.choice eta z ≤ 36 →
      LocalTrace eta (s.step eta z) n t → LocalTrace eta s (n+1) t

theorem localRun_sound {eta : ℤ} {fuel : ℕ} {s t : Local}
    (h : localRun eta fuel s = some t) :
    localFinish eta t ∧ localGood t ∧ ∃ n, LocalTrace eta s n t := by
  induction fuel generalizing s with
  | zero => simp [localRun] at h
  | succ fuel ih =>
    by_cases hf : localFinish eta s
    · by_cases hg : localGood s
      · have : s = t := by simpa [localRun, hf, hg] using h
        subst t
        exact ⟨hf,hg,0,.nil _⟩
      · simp [localRun, hf, hg] at h
    · cases hc : s.active.candidate s.x with
      | none => simp [localRun, hf, hc] at h
      | some z =>
        by_cases hw : -69 ≤ s.x ∧ s.x ≤ 36 ∧ -64 ≤ s.choice eta z ∧ s.choice eta z ≤ 36
        · have hh : localRun eta fuel (s.step eta z) = some t := by
            simpa [localRun, hf, hc, hw] using h
          obtain ⟨ht,hg,n,hn⟩ := ih hh
          exact ⟨ht,hg,n+1,.cons hc hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hn⟩
        · simp [localRun, hf, hc, hw] at h

theorem local_catalogue (cert : Certificates) {d : Departure} {i : ℤ × Mode}
    (hd : d ∈ departures) (hi : i ∈ cut) :
    ∃ n t, localFinish d.eta t ∧ localGood t ∧ LocalTrace d.eta (localStart d i) n t := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp cert.all_local d hd) i hi
  change (localRun d.eta 120 (localStart d i)).isSome = true at hh
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨hf,hg,n,hn⟩ := localRun_sound ht
  exact ⟨n,t,hf,hg,hn⟩

def Local.inBand (s : Local) : Prop :=
  s.active.Normal ∧ s.passive.Normal ∧
  -64 ≤ s.active.p ∧ -64 ≤ s.passive.p ∧
  SideBelow s.active 36 ∧ SideBelow s.passive 36

def Local.toWalk (s : Local) (B : ℤ) : Walk :=
  oriented s.positive (s.active.shift B) (s.passive.shift B) (s.x+B)

theorem prefer_iff (b : Bool) (y z : ℤ) :
    prefersCross b y z = true ↔ y < z ∨ y = z ∧ b = false := by
  cases b <;> simp [prefersCross] <;> omega

theorem Local.cross_iff (s : Local) (eta z : ℤ) :
    s.cross eta z = true ↔
      ¬s.passive.occupied (eta-s.x) ∧
      (eta-s.x < z ∨ eta-s.x = z ∧ s.positive = false) := by
  simp [Local.cross, prefer_iff]

theorem local_square_lt {r : ℕ} (hr : 1000 ≤ r) :
    (r : ℤ)^2 < 2*centre (r+1)-133 := by
  have h := centre_parity r
  have h' := centre_gap r
  rcases parity_cases r with h₀ | h₀ <;> omega

theorem local_square_gt {r : ℕ} (hr : 1000 ≤ r) :
    2*centre (r+1)+72 < (((r+2 : ℕ) : ℤ))^2 := by
  have h := centre_parity (r+1)
  have he : (((r+2 : ℕ) : ℤ))^2 = (((r+1 : ℕ) : ℤ))^2 + 2*(r : ℤ)+3 := by
    push_cast
    ring
  rcases parity_cases (r+1) with h₀ | h₀ <;> omega

theorem Local.real_step {r : ℕ} {s : Local} {z : ℤ}
    (hr : 1000 ≤ r) (hs : s.inBand) (hc : s.active.candidate s.x = some z)
    (hx : -69 ≤ s.x) (hx' : s.x ≤ 36)
    (hz : -64 ≤ s.choice (parity (r+1)) z) (hz' : s.choice (parity (r+1)) z ≤ 36) :
    let B := centre (r+1)
    let eta := parity (r+1)
    let sign := if s.cross eta z then !s.positive else s.positive
    let w := signed sign (s.choice eta z+B)
    (s.toWalk B).Next w ∧
      (s.toWalk B).insert w = (s.step eta z).toWalk B ∧ (s.step eta z).inBand := by
  let B := centre (r+1)
  let eta := parity (r+1)
  let u := s.active.shift B
  let v := s.passive.shift B
  let y := eta-s.x
  change
    let w := signed (if s.cross eta z then !s.positive else s.positive) (s.choice eta z+B)
    (s.toWalk B).Next w ∧ (s.toWalk B).insert w = (s.step eta z).toWalk B ∧
      (s.step eta z).inBand
  dsimp only
  have he := centre_parity (r+1)
  have hB := centre_large (r := r+1) (by omega)
  have hxc : 0 < s.x+B := by omega
  have hca : u.candidate (s.x+B) = some (z+B) := by
    simpa [u,hc] using Side.candidate_shift B s.active s.x
  have hv : ∀ w, ¬ v.occupied w → B-64 ≤ w := by
    intro w hw
    have hp := hs.2.2.2.1
    by_contra ht
    exact hw (.inl (by change w < s.passive.p+B; omega))
  have small := local_square_lt hr
  have large := local_square_gt hr
  have cases_root (w : ℤ) (hf : ¬ v.occupied w) (j : ℕ)
      (hj : s.x+B+w = (j : ℤ)^2) : w = y+B ∨ B+36 < w := by
    have hw := hv w hf
    rcases lt_trichotomy j (r+1) with h | h | h
    · have hle := Side.sq_le_sq (show j ≤ r by omega)
      omega
    · subst j
      left
      dsimp [y,eta]
      omega
    · have hle := Side.sq_le_sq (show r+2 ≤ j by omega)
      omega
  by_cases h : s.cross eta z = true
  · have hsel : s.choice eta z = y := by simp [Local.choice,h,y]
    have hf := (s.cross_iff eta z).mp h
    have hf' : ¬ v.occupied (y+B) := fun hh =>
      hf.1 ((Side.occupied_shift B y s.passive).mp hh)
    change -64 ≤ s.choice eta z at hz
    change s.choice eta z ≤ 36 at hz'
    rw [hsel] at hz hz'
    have hpos : 0 < y+B := by omega
    have ho := Side.add_spec hs.2.1 hf.1
    have hj : ∃ j : ℕ, 0 < j ∧ s.x+B+(y+B) = (j : ℤ)^2 := by
      refine ⟨r+1,by omega,?_⟩
      change s.x+B+(y+B) = (((r+1 : ℕ) : ℤ))^2
      rw [he]
      dsimp [y,eta,B]
      omega
    have hmin : ∀ w, 0 < w → ¬ v.occupied w →
        (∃ j : ℕ, 0 < j ∧ s.x+B+w = (j : ℤ)^2) → y+B ≤ w := by
      rintro w _ hw ⟨j,_,hj⟩
      rcases cases_root w hw j hj with h₁ | h₂ <;> omega
    have hprefer : y+B < z+B ∨ y+B = z+B ∧ s.positive = false := by
      rcases hf.2 with hh | ⟨hh,hb⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega,hb⟩
    simp only [Local.toWalk, Local.step, h, if_true, hsel]
    refine ⟨oriented_next_cross hxc hpos hca hf' hj hprefer hmin, ?_, ?_⟩
    · rw [oriented_insert_cross hpos, Side.add_shift]
    · refine ⟨ho.2.1,hs.1,?_,hs.2.2.1,?_,hs.2.2.2.2.1⟩
      · have hp := hs.2.2.2.1
        exact le_trans hp ho.1
      · exact hs.2.2.2.2.2.add hs.2.1 hf.1 hz'
  · have hsel : s.choice eta z = z := by simp [Local.choice,h]
    have hf := (Side.candidate_spec hc).1
    have ho := Side.add_spec hs.1 hf
    change -64 ≤ s.choice eta z at hz
    change s.choice eta z ≤ 36 at hz'
    rw [hsel] at hz hz'
    have hpos : 0 < z+B := by omega
    have hmin : ∀ w, 0 < w → ¬ v.occupied w →
        (∃ j : ℕ, 0 < j ∧ s.x+B+w = (j : ℤ)^2) →
          z+B < w ∨ z+B = w ∧ s.positive = true := by
      rintro w _ hw ⟨j,_,hj⟩
      rcases cases_root w hw j hj with heq | hlarge
      · subst w
        have hfree : ¬ s.passive.occupied y := fun hh =>
          hw ((Side.occupied_shift B y s.passive).mpr hh)
        rw [s.cross_iff eta z] at h
        have h' : ¬ (y < z ∨ y = z ∧ s.positive = false) := fun hz => h ⟨hfree,hz⟩
        by_cases he : z < y
        · exact Or.inl (by omega)
        · have heq : z = y := by
            by_contra hn
            exact h' (.inl (by omega))
          have hsign : s.positive = true := by
            cases hb : s.positive with
            | false => exact (h' (.inr ⟨heq.symm,hb⟩)).elim
            | true => rfl
          exact Or.inr ⟨by omega,hsign⟩
      · exact Or.inl (by omega)
    simp only [Local.toWalk, Local.step, h, Bool.false_eq_true, if_false, hsel]
    refine ⟨oriented_next_same hxc hpos hca hmin, ?_, ?_⟩
    · rw [oriented_insert_same hpos, Side.add_shift]
    · exact ⟨ho.2.1,hs.2.1,le_trans hs.2.2.1 ho.1,hs.2.2.2.1,
        hs.2.2.2.2.1.add hs.1 hf hz',hs.2.2.2.2.2⟩

theorem Local.normal {r : ℕ} {s : Local} (hr : 1000 ≤ r) (hs : s.inBand) :
    (s.toWalk (centre (r+1))).Normal := by
  have hB := centre_large (r := r+1) (by omega)
  apply oriented_normal (Side.normal_shift _ hs.1) (Side.normal_shift _ hs.2.1)
  · change 1 ≤ s.active.p + centre (r+1)
    have := hs.2.2.1
    omega
  · change 1 ≤ s.passive.p + centre (r+1)
    have := hs.2.2.2.1
    omega

theorem LocalTrace.lift {r k n : ℕ} {s t : Local}
    (h : LocalTrace (parity (r+1)) s n t) (hr : 1000 ≤ r) (hs : s.inBand)
    (hk : (s.toWalk (centre (r+1))).size = k) :
    Segment IndexBound k (s.toWalk (centre (r+1))) n (t.toWalk (centre (r+1))) := by
  induction h generalizing k with
  | nil => exact .nil _ _
  | @cons s t n z hc hx hx' hw hw' _ ih =>
    let B := centre (r+1)
    let eta := parity (r+1)
    let b := if s.cross eta z then !s.positive else s.positive
    let x := s.choice eta z+B
    obtain ⟨hn,hins,hs'⟩ := Local.real_step hr hs hc hx hx' hw hw'
    change (s.toWalk B).Next (signed b x) at hn
    change (s.toWalk B).insert (signed b x) = (s.step eta z).toWalk B at hins
    have hsize' := Walk.insert_size (Local.normal hr hs) hn.1
    rw [hins,hk] at hsize'
    have hbound : |((k+1 : ℕ) : ℤ)-2*x| ≤ (r : ℤ)+60 := by
      change (oriented s.positive (s.active.shift B) (s.passive.shift B) (s.x+B)).size = k at hk
      rw [oriented_size, Side.mass_shift, Side.mass_shift] at hk
      have ha := hs.2.2.2.2.1.mass_le hs.1
      have hb := hs.2.2.2.2.2.mass_le hs.2.1
      have hpa : s.active.p ≤ s.active.mass := by unfold Side.mass; omega
      have hpb : s.passive.p ≤ s.passive.mass := by unfold Side.mass; omega
      have hpc := hs.2.2.1
      have hpd := hs.2.2.2.1
      dsimp [x,eta]
      rw [abs_le]
      constructor <;> omega
    have hxlo : centre r-2 ≤ x := by
      have hgap := centre_gap r
      dsimp [x,B,eta]
      omega
    have hbs := indexBound_of_small_error (b := b) hr hxlo hbound
    have htail := ih hs' (by exact_mod_cast hsize')
    exact .cons hn hbs (hins.symm ▸ htail)

end A379059.Mode

/- PrimaFase.lean -/

namespace A379059.Mode

theorem period_error {s : Side} {x z : ℤ} (hs : Periodic s x)
    (hc : s.candidate x = some z) : |s.mass-z| ≤ 11 := by
  obtain ⟨_,_,hl,w,hw,hlo,hhi,_⟩ := hs.step
  have he : z = w := by simpa [hc] using hw
  subst w
  rw [abs_le]
  unfold Side.mass
  omega

theorem no_small_cross {r j : ℕ} {s t : Side} {x y : ℤ}
    (hmin : (r : ℤ)^2 - t.p < s.p + (read s x).mu)
    (hfree : ¬ t.occupied y) (hj : x+y = (j : ℤ)^2) (hr : j ≤ r) : False := by
  have hmu : (read s x).mu ≤ x-s.p := min_le_left _ _
  have hle := Side.sq_le_sq hr
  apply hfree
  exact Or.inl (by omega)

theorem initial_bound {r k : ℕ} {b : Bool} {s t : Side} {x z : ℤ}
    (hr : 1000 ≤ r) (ha : centre r ≤ z) (hb : z ≤ centre (r+1)+20)
    (h₁ : centre r-2 ≤ t.mass) (h₂ : t.mass ≤ centre r+16)
    (he : |s.mass-z| ≤ 11) (hk : (oriented b s t x).size = k) :
    IndexBound (k+1) (signed b z) := by
  have hg := centre_gap r
  rw [oriented_size] at hk
  apply indexBound_of_small_error hr (by omega : centre r-2 ≤ z)
  rw [abs_le] at he ⊢
  constructor <;> omega

/-- While below the cut, the period keeps the other sign behind every choice. -/
theorem initial_to_cut {r k : ℕ} {b : Bool} {s t : Side} {x : ℤ}
    (hr : 1000 ≤ r) (hn : s.Normal) (hp : Periodic s x) (hA : centre r ≤ s.p)
    (hB : s.p ≤ centre (r+1)-60) (hU : SideBelow s (centre (r+1)+20))
    (h₁ : centre r-2 ≤ t.mass) (h₂ : t.mass ≤ centre r+16)
    (hguard : (r : ℤ)^2 - t.p < s.p + (read s x).mu)
    (hk : (oriented b s t x).size = k) :
    ∃ n u y, Segment IndexBound k (oriented b s t x) n (oriented b u t y) ∧ u.Normal ∧ Periodic u y ∧
      centre (r+1)-64 ≤ u.p ∧ u.p ≤ centre (r+1)-60 ∧
      SideBelow u (centre (r+1)+20) ∧
      (r : ℤ)^2 - t.p < u.p + (read u y).mu ∧
      (oriented b u t y).size = ((k+n : ℕ) : ℤ) := by
  let B := centre (r+1)
  let fuel := fun u : Side => (B-52-u.mass).toNat
  suffices hh : ∀ (j k : ℕ) (s : Side) (x : ℤ), fuel s = j →
      s.Normal → Periodic s x → centre r ≤ s.p → s.p ≤ B-60 →
      SideBelow s (B+20) → (r : ℤ)^2 - t.p < s.p + (read s x).mu →
      (oriented b s t x).size = k →
      ∃ n u y, Segment IndexBound k (oriented b s t x) n (oriented b u t y) ∧ u.Normal ∧ Periodic u y ∧
        B-64 ≤ u.p ∧ u.p ≤ B-60 ∧ SideBelow u (B+20) ∧
        (r : ℤ)^2 - t.p < u.p + (read u y).mu ∧ (oriented b u t y).size = ((k+n : ℕ) : ℤ) by
    exact hh _ k s x rfl hn hp hA hB hU hguard hk
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro k s x hj hn hp ha hb hU hg hk
    by_cases h : B-64 ≤ s.p
    · exact ⟨0,s,x,.nil _ _,hn,hp,h,hb,hU,hg,by simpa using hk⟩
    · obtain ⟨hx₁,hx₂,hlen,z,hc,hz,hz',hp',hper,hmu⟩ := hp.step
      have hf := (Side.candidate_spec hc).1
      obtain ⟨hpb,hno,hm,_⟩ := Side.add_spec hn hf
      have ha' := centre_large hr
      have hx : 0 < x := by omega
      have hz0 : 0 < z := by omega
      have hnext : (oriented b s t x).Next (signed b z) := by
        apply oriented_next_same hx hz0 hc
        rintro y _ hy ⟨j,hj',hj₂⟩
        by_cases hrj : j ≤ r
        · exact False.elim (no_small_cross hg hy hj₂ hrj)
        · have hs := Side.sq_le_sq (show r+1 ≤ j by omega)
          have hh := centre_parity (r+1)
          rcases parity_cases (r+1) with h₀ | h₀ <;>
            dsimp [B] at h hx₂ hz' <;> omega
      have hbs := initial_bound (b := b) hr (by omega : centre r ≤ z)
        (by omega : z ≤ centre (r+1)+20) h₁ h₂ (period_error hp hc) hk
      have hin := oriented_insert_same (s := s) (t := t) (x := x) (b := b) hz0
      have hdec : fuel (s.add z) < j := by
        dsimp [fuel] at hj ⊢
        have hmass : s.mass ≤ B-54 := by unfold Side.mass; omega
        omega
      have hsize' : (oriented b (s.add z) t z).size = ((k+1 : ℕ) : ℤ) := by
        rw [oriented_size] at hk ⊢
        omega
      obtain ⟨n,u,y,hu,huN,huP,hu₁,hu₂,huU,huG,huK⟩ :=
        ih _ hdec (k+1) (s.add z) z rfl hno hper (by omega) (by omega)
          (hU.add hn hf (by omega)) (by omega) hsize'
      exact ⟨n+1,u,y,.cons hnext hbs (hin.symm ▸ hu),
        huN,huP,hu₁,hu₂,huU,huG,by
          rw [show k+(n+1) = k+1+n by omega]; exact huK⟩

end A379059.Mode

/- PrimoSalto.lean -/

namespace A379059.Mode

theorem mem_cut {p : ℤ} {u : Mode} (hp : -64 ≤ p) (hq : p ≤ -60)
    (hu : u ∈ modes) : (p,u) ∈ cut := by
  apply List.mem_flatMap.mpr
  refine ⟨p,?_,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem first_catalogue (cert : Certificates) {eta : ℤ} {b : Bool} {p : ℤ} {u : Mode}
    (he : eta = 0 ∨ eta = 1) (hi : (p,u) ∈ cut) :
    ∃ d ∈ departures, firstCross eta b 120 (u.atBase p) (u.v+p) = some d := by
  have ha : eta ∈ ([0,1] : List ℤ) := by simpa using he
  have hb : b ∈ [false,true] := by cases b <;> simp
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert.all_firstCross eta ha) b hb) (p,u) hi
  cases h : firstCross eta b 120 (u.atBase p) (u.v+p) with
  | none => simp [firstCrossCheck,h] at ht
  | some d => exact ⟨d,by simpa [firstCrossCheck,h] using ht,rfl⟩

/-- Replay the first crossing calculation with the old passive side still fixed. -/
theorem first_lift {r k fuel : ℕ} {b : Bool} {s t : Side} {x : ℤ}
    {d : Departure}
    (hr : 1000 ≤ r) (ht : t.Normal)
    (hq₁ : centre r-2 ≤ t.p) (hq₂ : SideBelow t (centre r+15))
    (hs : s.Normal) (hp : Periodic s x)
    (hA : centre r ≤ s.p+centre (r+1))
    (hU : SideBelow s 20)
    (hguard : (r : ℤ)^2 - t.p < s.p+centre (r+1)+(read s x).mu)
    (hk : (oriented b (s.shift (centre (r+1))) t (x+centre (r+1))).size = k)
    (hf : firstCross (parity (r+1)) b fuel s x = some d) :
    let B := centre (r+1)
    ∃ n v u X, Segment IndexBound k (oriented b (s.shift B) t (x+B))
          (n+1) (oriented (!b) v u (d.y+B)) ∧
      u = (d.u.atBase d.p).shift B ∧ u.Normal ∧ SideBelow u (B+20) ∧ B-9 ≤ u.p ∧
      X = d.y+B ∧ v = t.add X ∧ ¬ t.occupied X ∧ -7 ≤ d.y ∧ d.y ≤ 2 ∧
      d.eta = parity (r+1) ∧ d.positive = b := by
  let B := centre (r+1)
  let eta := parity (r+1)
  have hmass₁ : centre r-2 ≤ t.mass := by unfold Side.mass; omega
  have hmass₂ := hq₂.mass_le ht
  have hgap := centre_gap r
  have hB := centre_large (r := r+1) (by omega)
  induction fuel generalizing k s x with
  | zero => simp [firstCross] at hf
  | succ fuel ih =>
    obtain ⟨hx₁,_,_,z,hc,hz₁,_,_,hPer,hMu⟩ := hp.step
    let y := eta-x
    change firstCross eta b (fuel+1) s x = some d at hf
    have hrule : (if y < -20 then none else
        if prefersCross b y z then
          if -9 ≤ s.p ∧ -7 ≤ y ∧ y ≤ 2 ∧ x ≤ 20 then
            some (⟨eta,b,s.p,read s x,y⟩ : Departure)
          else none
        else if z ≤ 20 then firstCross eta b fuel (s.add z) z else none) = some d := by
      simpa only [firstCross,hc,Option.bind_eq_bind,Option.bind_some] using hf
    have hshift : (s.shift B).candidate (x+B) = some (z+B) := by
      simpa [hc] using Side.candidate_shift B s x
    have hxc : 0 < x+B := by have := centre_large hr; omega
    have hzc : 0 < z+B := by have := centre_large hr; omega
    by_cases hbad : y < -20
    · rw [if_pos hbad] at hrule
      cases hrule
    · rw [if_neg hbad] at hrule
      have hpos : 0 < y+B := by omega
      have hfree : ¬ t.occupied (y+B) := fun hu => by
        have hle := hq₂.occupied_le hu
        omega
      have hroot (w : ℤ) (hw : ¬ t.occupied w) (j : ℕ)
          (hj : x+B+w = (j : ℤ)^2) : y+B ≤ w := by
        have hh := centre_parity (r+1)
        by_cases hjr : j ≤ r
        · have hs' := Side.sq_le_sq hjr
          have hm : (read s x).mu ≤ x-s.p := min_le_left _ _
          exact (hw (.inl (by omega))).elim
        · have hs' := Side.sq_le_sq (show r+1 ≤ j by omega)
          dsimp [y,eta,B]
          omega
      by_cases hchoose : prefersCross b y z = true
      · rw [if_pos hchoose] at hrule
        have hall : -9 ≤ s.p ∧ -7 ≤ y ∧ y ≤ 2 ∧ x ≤ 20 := by
          by_contra hn
          rw [if_neg hn] at hrule
          cases hrule
        have hd : (⟨eta,b,s.p,read s x,y⟩ : Departure) = d := by
          simpa only [if_pos hall,Option.some.injEq] using hrule
        subst d
        have hj : ∃ j : ℕ, 0 < j ∧ x+B+(y+B) = (j : ℤ)^2 :=
          ⟨r+1,by omega,by
            change x+B+(y+B) = (((r+1 : ℕ) : ℤ))^2
            rw [centre_parity (r+1)]
            dsimp [y,eta,B]
            omega⟩
        have hprefer := (prefer_iff b y z).mp hchoose
        have hprefer' : y+B < z+B ∨ y+B = z+B ∧ b = false := by
          rcases hprefer with hh | ⟨hh,hb⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega,hb⟩
        have hn := oriented_next_cross hxc hpos hshift hfree hj hprefer'
          (fun w _ hw ⟨j,_,hj⟩ => hroot w hw j hj)
        have hi := oriented_insert_cross (b := b) (s := s.shift B) (t := t) (x := x+B) hpos
        have hm₁ : s.p ≤ s.mass := by unfold Side.mass; omega
        have hm₂ := hU.mass_le hs
        have hbs : IndexBound (k+1) (signed (!b) (y+B)) := by
          have hy := hall.2.1
          have hy' := hall.2.2.1
          rw [oriented_size, Side.mass_shift] at hk
          apply indexBound_of_small_error hr (by omega : centre r-2 ≤ y+B)
          rw [abs_le]
          constructor <;> omega
        refine ⟨0,t.add (y+B),s.shift B,y+B,.cons hn hbs (hi.symm ▸ .nil _ _),
          ?_,Side.normal_shift _ hs,?_,?_,rfl,rfl,hfree,hall.2.1,hall.2.2.1,rfl,rfl⟩
        · rw [atBase_read]
        · simpa [add_comm] using hU.shift B
        · change B-9 ≤ s.p+B
          have := hall.1
          omega
      · rw [if_neg hchoose] at hrule
        have hz : z ≤ 20 := by
          by_contra hn
          rw [if_neg hn] at hrule
          cases hrule
        have hh : firstCross eta b fuel (s.add z) z = some d := by
          simpa only [if_pos hz] using hrule
        have hn : (oriented b (s.shift B) t (x+B)).Next (signed b (z+B)) := by
          apply oriented_next_same hxc hzc hshift
          rintro w _ hw ⟨j,_,hj⟩
          have hh := hroot w hw j hj
          rw [prefer_iff] at hchoose
          by_cases hlt : z+B < w
          · exact Or.inl (by omega)
          · have heq : z = y := by
              by_contra hn
              exact hchoose (.inl (by omega))
            have he : b = true := by
              cases hb : b with
              | false => exact (hchoose (.inr ⟨heq.symm,hb⟩)).elim
              | true => rfl
            exact Or.inr ⟨by omega,he⟩
        have hi := oriented_insert_same (b := b) (s := s.shift B) (t := t) (x := x+B) hzc
        rw [Side.add_shift] at hi
        have hsadd := Side.add_spec hs (Side.candidate_spec hc).1
        have hsize' : (oriented b ((s.add z).shift B) t (z+B)).size = ((k+1 : ℕ) : ℤ) := by
          rw [oriented_size, Side.mass_shift] at hk ⊢
          have := hsadd.2.2.1
          omega
        have hbnd := initial_bound (b := b) (s := s.shift B) (t := t) (x := x+B) hr
          (by omega : centre r ≤ z+B) (by omega : z+B ≤ centre (r+1)+20)
          hmass₁ hmass₂ (by simpa [Side.mass_shift] using period_error hp hc) hk
        obtain ⟨n,v,u,X,hs',hu,huN,huU,hu₁,hX,hv,hXf,hy₁,hy₂,he,hb⟩ :=
          ih hsadd.2.1 hPer (by have := hsadd.1; omega) (hU.add hs (Side.candidate_spec hc).1 hz)
            (by omega) hsize' hh
        exact ⟨n+1,v,u,X,.cons hn hbnd (hi.symm ▸ hs'),hu,huN,huU,hu₁,hX,hv,hXf,hy₁,hy₂,he,hb⟩

end A379059.Mode

/- Ostacoli.lean -/

namespace A379059.Mode

/-- All the return phases share the same passive count interval. -/
theorem SingleTrace.lift_after_descent
    {c e : ℤ} {m f : Side} {x y : ℤ} {n : ℕ} (h : SingleTrace c e m x n f y)
    {s t : Side} {l : List ℤ} {r k : ℕ} {b : Bool}
    (hr : 1000 ≤ r) (ha : centre r-2 ≤ m.p) (hx : 0 < x)
    (hm : m.Normal) (hi : Side.WithIgnored s m l)
    (hk : (oriented b s t x).size = k)
    (hmt₁ : centre (r+1)-9 ≤ t.mass) (hmt₂ : t.mass ≤ centre (r+1)+21)
    (hq : c < t.p) (hc : c ≤ centre (r+1)+2)
    (havoid : ∀ w ∈ l, c < w ∨ ¬ f.occupied w)
    (he : e ≤ 36) (hl : ((l.length : ℤ)+1)^2 ≤ 4*((r : ℤ)+5)) :
    ∃ u, Segment IndexBound k (oriented b s t x) n (oriented b u t y) ∧
      Side.WithIgnored u f l ∧ centre r-2 ≤ f.p ∧ 0 < y := by
  have hgap := centre_gap r
  apply h.lift (dist := centre (r+1)-centre r+22) (q := (l.length : ℤ)+1)
    hr ha hx hm hi hk hq havoid
  · intro z hz hz'
    rw [abs_le]
    constructor <;> omega
  · omega
  · positivity
  · exact hl

/-- Remove the high obstacles in order, leaving only the crossing destination. -/
theorem absorb_obstacles (cert : Certificates) {r : ℕ} {b : Bool} {t : Side} {Y : ℤ}
    (hr : 1000 ≤ r) (hY : Y ≤ centre (r+1)+2)
    (hq : centre (r+1)-9 ≤ t.p)
    (htt₁ : centre (r+1)-9 ≤ t.mass) (htt₂ : t.mass ≤ centre (r+1)+21)
    (tn : t.Normal) :
    ∀ (l : List ℤ) (k : ℕ) (s m : Side) (x : ℤ), Y ∈ l →
      l.Pairwise (fun a z : ℤ => a+225 ≤ z) → (∀ z ∈ l, z ≤ Y) →
      (∀ z ∈ l, SideBelow m (z-1)) → SideBelow m (centre (r+1)-65) →
      ((l.length : ℤ)+1)^2 ≤ 4*((r : ℤ)+5) →
      centre r-2 ≤ m.p → m.Normal → Periodic m x → 0 < x →
      Side.WithIgnored s m l → (oriented b s t x).size = k →
      ∃ n u f y, Segment IndexBound k (oriented b s t x) n (oriented b u t y) ∧
        Side.WithIgnored u f [Y] ∧ SideBelow f (centre (r+1)-65) ∧
        centre r-2 ≤ f.p ∧ f.Normal ∧ Periodic f y ∧ 0 < y := by
  intro l
  induction l with
  | nil => intro k s m x hy; simp at hy
  | cons w l ih =>
    intro k s m x hYmem hpair hYm hlow hbelow hlen ha hm hp hx hi hk
    have hw := (List.pairwise_cons.mp hpair).1
    by_cases hwY : w = Y
    · have hnil : l = [] := by
        cases l with
        | nil => rfl
        | cons z zs =>
          have hl := hw z (by simp)
          have hu := hYm z (by simp)
          omega
      subst w
      subst l
      exact ⟨0,s,m,x,.nil _ _,hi,hbelow,ha,hm,hp,hx⟩
    · have hYm' : Y ∈ l := (List.mem_cons.mp hYmem).resolve_left (Ne.symm hwY)
      have hgap := hw Y hYm'
      have hfree : ¬ m.occupied w := fun ho => by
        have hle := (hlow w (by simp)).occupied_le ho
        omega
      obtain ⟨n,f,y,hh,hfN,hfP,hfc⟩ := periodic_to_obstacle hm hp hfree
      have hfFree := (Side.candidate_spec hfc).1
      have havoid : ∀ z ∈ w::l, w+11 < z ∨ ¬ f.occupied z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact .inr hfFree
        · exact .inl (by have := hw z hz; omega)
      obtain ⟨s',hs',hi',ha',hy⟩ := hh.lift_after_descent hr ha hx hm hi hk
        htt₁ htt₂ (by omega) (by omega) havoid (by omega) hlen
      have he := hi'.absorb hfN hfFree
      obtain ⟨msteps,g,z,hgP,hg⟩ := obstacle_case cert hfP hfc
      have hsize' : (oriented b s' t y).size = ((k+n : ℕ) : ℤ) := by
        have h_norm : (oriented b s t x).Normal := by
          apply oriented_normal hi.normal tn
          · have hs : s.p = (s.p : ℤ) := rfl
            by_contra ht
            have hh : ¬ s.occupied s.p := Side.not_occupied_p hi.normal
            exact hh ((hi.occupied _).mpr (.inl (.inl (by have := centre_large hr; omega))))
          · have := centre_large (r := r+1) (by omega)
            omega
        exact hs'.size_end h_norm hk
      have hadd := Side.add_spec hfN hfFree
      have hlen' : ((l.length : ℤ)+1)^2 ≤ 4*((r : ℤ)+5) := by
        have hle : l.length+1 ≤ (w::l).length+1 := by simp
        have hsq := Side.sq_le_sq hle
        push_cast at hsq
        exact hsq.trans hlen
      obtain ⟨s'',hs'',hi'',ha'',hz⟩ := hg.lift_after_descent hr (by omega)
        hy hadd.2.1 he hsize' htt₁ htt₂ (by omega) (by omega)
        (fun a ha => .inl (by have := hw a ha; omega)) (by omega) hlen'
      have hfBelow : SideBelow (f.add w) (w+29) := by
        have hfmax := hh.end_below (by omega : w+11 ≤ w+29) hm
          (by
            refine ⟨?_, fun z hz => ?_⟩
            · have := (hlow w (by simp)).1; omega
            · have := (hlow w (by simp)).2 z hz; omega)
        exact hfmax.2.add hfN hfFree (by omega)
      obtain ⟨hgN,hgBelow⟩ := hg.end_below (by omega : w+29 ≤ w+29) hadd.2.1 hfBelow
      have hsize'' : (oriented b s'' t z).size = (((k+n)+msteps : ℕ) : ℤ) := by
        have h_norm : (oriented b s' t y).Normal := by
          apply oriented_normal hi'.normal tn
          · by_contra ht
            have hh : ¬ s'.occupied s'.p := Side.not_occupied_p hi'.normal
            exact hh ((hi'.occupied _).mpr (.inl (.inl (by have := centre_large hr; omega))))
          · have := centre_large (r := r+1) (by omega)
            omega
        exact hs''.size_end h_norm hsize'
      obtain ⟨j,u,last,lastx,hj,huf,hub,hup,huN,huP,hux⟩ :=
        ih (k+n+msteps) s'' g z hYm' (List.pairwise_cons.mp hpair).2
          (fun a ha => hYm a (List.mem_cons_of_mem _ ha))
          (fun a ha => by
            have hwa := hw a ha
            exact ⟨by have := hgBelow.1; omega, fun x hx => by have := hgBelow.2 x hx; omega⟩)
          (by
            exact ⟨by have := hgBelow.1; omega, fun x hx => by have := hgBelow.2 x hx; omega⟩)
          hlen' ha'' hgN hgP hz hi'' hsize''
      refine ⟨n+msteps+j,u,last,lastx,(hs'.append hs'').append ?_,
        huf,hub,hup,huN,huP,hux⟩
      rwa [← Nat.add_assoc]

end A379059.Mode

/- RestaBasso.lean -/

namespace A379059.Mode

/-- A residual between 64 and 255 can be lowered once. The old residual becomes
the lowest ignored obstacle. The single move is part of the checked low table. -/
theorem prepare_low (cert : Certificates)
    {r k : ℕ} {b : Bool} {s m t : Side} {z Y : ℤ} {l : List ℤ}
    (hr : 1000 ≤ r) (ha : centre r-2 ≤ m.p) (hm : m.Normal)
    (hl : m.extra.map (· - m.p) ∈ profiles) (hz : m.p ≤ z) (hz' : z < m.p+256)
    (hfree : ¬m.occupied z) (hi : Side.WithIgnored s (m.add z) l)
    (hquota : ((l.length : ℤ)+2)^2 ≤ 4*((r : ℤ)+5))
    (hpair : (z::l).Pairwise (fun a w : ℤ => a+225 ≤ w))
    (hY : Y ∈ l) (hy : ∀ w ∈ l, w ≤ Y) (hy' : Y ≤ centre (r+1)+2)
    (hq : centre (r+1)-9 ≤ t.p) (ht₁ : centre (r+1)-9 ≤ t.mass)
    (ht₂ : t.mass ≤ centre (r+1)+21) (hk : (oriented b s t z).size = k) :
    ∃ n u x L, Segment IndexBound k (oriented b s t z) n (oriented b u t x) ∧
      m.p ≤ x ∧ x < m.p+64 ∧ ¬m.occupied x ∧ Side.WithIgnored u (m.add x) L ∧
      L.Pairwise (fun a w : ℤ => a+225 ≤ w) ∧ Y ∈ L ∧ (∀ w ∈ L, w ≤ Y) ∧
      (∀ w ∈ L, x+40 < w) ∧ x+225 ≤ Y ∧
      ((L.length : ℤ)+1)^2 ≤ 4*((r : ℤ)+5) := by
  have hgap := centre_gap r
  have hsep := (List.pairwise_cons.mp hpair).1 Y hY
  have hy'' : ∀ w ∈ z::l, w ≤ Y := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · exact hy w hw
  by_cases hsmall : z < m.p+64
  · have hlow (w : ℤ) (hw : w ∈ l) : z+40 < w := by
      have hh := (List.pairwise_cons.mp hpair).1 w hw
      omega
    refine ⟨0,s,z,l,.nil _ _,hz,hsmall,hfree,hi,(List.pairwise_cons.mp hpair).2,
      hY,hy,hlow,hsep,?_⟩
    have hsq := Side.sq_le_sq (show l.length+1 ≤ l.length+2 by omega)
    push_cast at hsq
    exact hsq.trans hquota
  · let Z := (z-m.p).toNat
    let f : Side := ⟨0,m.extra.map (· - m.p)⟩
    have hZ : (Z : ℤ) = z-m.p := by dsimp [Z]; omega
    have hNot : (Z : ℤ) ∉ m.extra.map (· - m.p) := by
      intro hx
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
      have hEq : w = z := by omega
      exact hfree (.inr (hEq ▸ hw))
    obtain ⟨v,hv,hv0,hv64,hv40,herr⟩ := low_jump_normal cert hl
      (z := Z) (by omega) (by omega) hNot
    change f.candidate Z = some v at hv
    change |f.mass-v| ≤ 36 at herr
    have he : f.shift m.p = m := atBase_read m z
    have hx : (Z : ℤ)+m.p = z := by omega
    have hc := Side.candidate_shift m.p f Z
    rw [hv,he,hx] at hc
    let x := v+m.p
    have herror : |m.mass-x| ≤ 36 := by
      have hm' := Side.mass_shift m.p f
      rw [he] at hm'
      change |m.mass-(v+m.p)| ≤ 36
      rwa [hm',show f.mass+m.p-(v+m.p) = f.mass-v by omega]
    have hfx := (Side.candidate_spec hc).1
    have hv0' : 0 < z := by have := centre_large hr; omega
    let L := z::l
    have hIgn : Side.WithIgnored s m L := by
      have hm' := Side.add_spec hm hfree
      refine ⟨hi.normal, fun w => ?_, ?_⟩
      · change s.occupied w ↔ m.occupied w ∨ w ∈ z::l
        rw [hi.occupied,hm'.2.2.2,List.mem_cons]
        tauto
      · have ht := hi.mass
        have hmass := hm'.2.2.1
        change s.mass = m.mass + (z::l).length
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        omega
    have hstep : SingleTrace x 36 m z 1 (m.add x) x := .cons hc le_rfl herror (.nil _ _)
    have hcamp : x+40 < z := by dsimp [x]; omega
    have hlow (w : ℤ) (hw : w ∈ L) : x+40 < w := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hcamp
      · have := (List.pairwise_cons.mp hpair).1 w hw
        omega
    have hlenL : ((L.length : ℤ)+1)^2 ≤ 4*((r : ℤ)+5) := by
      simpa only [L,List.length_cons,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
        using hquota
    obtain ⟨u,hseg,hU,_,_⟩ := hstep.lift_after_descent hr ha hv0' hm hIgn hk
      ht₁ ht₂ (by omega) (by omega) (fun w hw => .inl (by have := hlow w hw; omega))
      le_rfl hlenL
    exact ⟨1,u,x,L,hseg,by dsimp [x]; omega,by dsimp [x]; omega,
      hfx,hU,hpair,List.mem_cons_of_mem _ hY,hy'',hlow,by omega,hlenL⟩

end A379059.Mode

/- Ritorno.lean -/

namespace A379059.Mode

theorem atBase_shift (u : Mode) (p c : ℤ) :
    (u.atBase p).shift c = u.atBase (p+c) := by
  simp [atBase,Side.shift,List.map_map,Function.comp_def,add_assoc]

theorem SideBelow.mono {s : Side} {a b : ℤ} (h : SideBelow s a) (hab : a ≤ b) :
    SideBelow s b :=
  ⟨by have := h.1; omega, fun z hz => le_trans (h.2 z hz) hab⟩

theorem withIgnored_min {s m : Side} {l : List ℤ} (h : Side.WithIgnored s m l) :
    m.p ≤ s.p := by
  by_contra ht
  exact Side.not_occupied_p h.normal ((h.occupied s.p).mpr (.inl (.inl (by omega))))

theorem return_to_local (cert : Certificates) {r k : ℕ} {d : Departure} {m t : Side}
    (hr : 1000 ≤ r) (hm : m.Normal) (ht : t.Normal)
    (hq₁ : centre r-2 ≤ m.p) (hq₂ : SideBelow m (centre r+15))
    (hprof : m.extra.map (· - m.p) ∈ profiles)
    (hT : t = (d.u.atBase d.p).shift (centre (r+1)))
    (htp : centre (r+1)-9 ≤ t.p) (htU : SideBelow t (centre (r+1)+20))
    (hy₁ : -7 ≤ d.y) (hy₂ : d.y ≤ 2)
    (hf : ¬ m.occupied (d.y+centre (r+1)))
    (hk : (oriented (!d.positive) (m.add (d.y+centre (r+1))) t
      (d.y+centre (r+1))).size = k) :
    ∃ n i, i ∈ cut ∧ (localStart d i).inBand ∧
      Segment IndexBound k (oriented (!d.positive) (m.add (d.y+centre (r+1))) t
        (d.y+centre (r+1))) n ((localStart d i).toWalk (centre (r+1))) := by
  let A := centre r
  let B := centre (r+1)
  let Y := d.y+B
  let b := !d.positive
  have hA := centre_large hr
  have hgap := centre_gap r
  have ht₁ : B-9 ≤ t.mass := by unfold Side.mass; omega
  have ht₂ := htU.mass_le ht
  have hm₂ := hq₂.mass_le hm
  change ¬ m.occupied Y at hf
  have hplus := Side.add_spec hm hf
  have hign : Side.WithIgnored (m.add Y) m [Y] := by
    refine ⟨hplus.2.1,fun x => ?_,by simpa using hplus.2.2.1⟩
    rw [hplus.2.2.2]
    simp [or_comm]
  have hx : m.p+256 ≤ Y := by have := hq₂.1; dsimp [A,B,Y] at *; omega
  have hlo : ∀ w ∈ m.extra, w ≤ m.p+12 := by
    intro w hw
    have hh := profile_range hprof (List.mem_map.mpr ⟨w,hw,rfl⟩)
    omega
  have hbudget : (Y-m.p).toNat.sqrt + 2 ≤ (4*(r+5)).sqrt := by
    let D := (Y-m.p).toNat
    have hD₁ : 256 ≤ D := by dsimp [D]; omega
    have hD₂ : D ≤ r+5 := by dsimp [D,A,B,Y] at *; omega
    have hroot : 16 ≤ D.sqrt := Nat.le_sqrt'.2 hD₁
    have hsq := Nat.sqrt_le' D
    apply Nat.le_sqrt'.2
    change (D.sqrt+2)^2 ≤ 4*(r+5)
    have hle : D.sqrt+2 ≤ 2*D.sqrt := by omega
    have hmul := Nat.mul_le_mul hle hle
    nlinarith only [hsq,hD₂,hmul]
  obtain ⟨n0,s0,z0,l0,hseg0,hz₁0,hz₂0,hzf0,hsi0,hsep0,hYU0,hkeep,_,hquota⟩ :=
    descend_until_low (b := b) (Y := Y) hr hq₁ hx hm hlo hign
      (by simp) (by simp) (by omega) htp ht₁ ht₂ hm₂ hk (by simpa using hbudget)
  have hlY0 : Y ∈ l0 := by
    have he := hkeep Y (by simp)
    exact (List.mem_cons.mp he).resolve_left (by omega)
  have h0 : (oriented b (m.add Y) t Y).Normal := by
    apply oriented_normal hplus.2.1 ht
    · have := hplus.1
      omega
    · dsimp [B,A] at *
      omega
  have hsK0 := hseg0.size_end h0 hk
  obtain ⟨n1,s,z,l,hseg1,hz₁,hz₂,hzf,hsi,hsep,hlY,hYU,hlo₁,hzbig,hlen⟩ :=
    prepare_low cert hr hq₁ hm hprof hz₁0 hz₂0 hzf0 hsi0 hquota hsep0 hlY0
      (fun x hx => hYU0 x (List.mem_cons_of_mem _ hx)) (by omega) htp ht₁ ht₂ hsK0
  let n := n0+n1
  have hseg : Segment IndexBound k (oriented b (m.add Y) t Y) n (oriented b s t z) :=
    hseg0.append hseg1
  let Z := (z-m.p).toNat
  have hZ : (Z : ℤ) = z-m.p := by dsimp [Z]; omega
  have hNot : (Z : ℤ) ∉ m.extra.map (· - m.p) := by
    intro hh
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hh
    have : w = z := by omega
    exact hzf (.inr (this ▸ hw))
  obtain ⟨j,f,w,hfp,htr⟩ := low_case cert hprof (show Z < 64 by omega) hNot
  have htr' := htr.shift m.p
  have hmForm : ((⟨0,m.extra.map (· - m.p)⟩ : Side).shift m.p) = m := atBase_read m z
  have hZm : (Z : ℤ)+m.p = z := by omega
  rw [← Side.add_shift, hmForm, hZm,
    show (Z : ℤ)+40+m.p = z+40 by omega] at htr'
  have hsK := hseg.size_end h0 hk
  have hmn := Side.add_spec hm hzf
  have hp : A-2 ≤ (m.add z).p := by have := hmn.1; omega
  have hz0 : 0 < z := by omega
  obtain ⟨u,hside,hi,huP,hy⟩ := htr'.lift_after_descent hr hp hz0 hmn.2.1 hsi hsK
    ht₁ ht₂ (by omega) (by omega)
    (fun x hx => .inl (by have := hlo₁ x hx; omega)) (by omega) hlen
  have hM : SideBelow m (z+40) := by
    refine ⟨by omega,fun x hx => ?_⟩
    have := hlo x hx
    omega
  have hF := htr'.end_below le_rfl hmn.2.1 (hM.add hm hzf (by omega))
  have hsN : (oriented b s t z).Normal := hseg.normal h0
  have huK := hside.size_end hsN hsK
  have hwP : Periodic (f.shift m.p) (w+m.p) := by simpa [Periodic] using hfp
  obtain ⟨a,v,g,y,habs,habsI,habsB,habsP,habsN,habsPer,hy0⟩ :=
    absorb_obstacles cert hr (by omega) htp ht₁ ht₂ ht l (k+n+j) u (f.shift m.p) (w+m.p)
      hlY hsep hYU
      (fun x hx => hF.2.mono (by have := hlo₁ x hx; omega))
      (hF.2.mono (by omega)) hlen huP hF.1 hwP hy hi huK
  have huN := hside.normal hsN
  have hvK := habs.size_end huN huK
  obtain ⟨e,g',y',hcut,hgn,hper,hg₁,hg₂,_⟩ :=
    periodic_to_cut (B-64) habsN habsPer (by have := habsB.1; omega)
  obtain ⟨v',hseg',hstate,hgp,hy'⟩ := hcut.lift_after_descent hr habsP hy0 habsN habsI hvK
    ht₁ ht₂ (by omega) (by omega)
    (fun z hz => .inl (by simp at hz; omega)) (by omega) (by simp; omega)
  let i : ℤ × Mode := (g'.p-B,read g' y')
  have hmCut : i ∈ cut := mem_cut (p := g'.p-B) (by omega) (by omega) hper
  have hact : (i.2.atBase i.1).shift B = g' := by
    rw [atBase_shift]
    change (read g' y').atBase (g'.p-B+B) = g'
    simpa using atBase_read g' y'
  have hcur : i.2.v+i.1+B = y' := by dsimp [i,read]; omega
  have hcutU : SideBelow g' (B-54) :=
    (hcut.end_below (by omega) habsN (habsB.mono (by omega))).2
  have hnormal : (g'.withExtras [Y]).Normal := by
    refine Side.normal_withExtras hgn (by simp) ?_ ?_
    · intro z hz
      simp only [List.mem_singleton] at hz
      omega
    · intro z hz
      have hh := hcutU.2 z hz
      simp only [List.mem_singleton]
      omega
  have heq : (oriented b v' t y').Equivalent (oriented b (g'.withExtras [Y]) t y') := by
    have hh := hstate.withExtras
    apply oriented_equiv_active hnormal ht (by change 1 ≤ g'.p; omega) (by omega)
    · exact fun z => (hh.1 z).symm
    · exact hh.2.symm
  have hlocalEq : (localStart d i).toWalk B = oriented b (g'.withExtras [Y]) t y' := by
    have hshift : ((i.2.atBase i.1).withExtras [d.y]).shift B =
        ((i.2.atBase i.1).shift B).withExtras [Y] := by
      simp [Side.withExtras,Side.shift,Y]
    change oriented b (((i.2.atBase i.1).withExtras [d.y]).shift B)
      ((d.u.atBase d.p).shift B) (i.2.v+i.1+B) = _
    rw [hshift,hact,← hT,hcur]
  have hband : (localStart d i).inBand := by
    let L := localStart d i
    change L.inBand
    have haEq : L.active.shift B = g'.withExtras [Y] := by
      change ((i.2.atBase i.1).withExtras [d.y]).shift B = _
      rw [show ((i.2.atBase i.1).withExtras [d.y]).shift B =
        ((i.2.atBase i.1).shift B).withExtras [Y] by simp [Side.withExtras,Side.shift,Y],hact]
    have hpEq : L.passive.shift B = t := hT.symm
    have norm_unshift (s : Side) (hn : (s.shift B).Normal) : s.Normal := by
      simpa [Side.shift,List.map_map,Function.comp_def] using Side.normal_shift (-B) hn
    have haU : SideBelow (g'.withExtras [Y]) (B+36) := by
      refine below_of_occupied (fun z hz => ?_)
      rcases (Side.occupied_withExtras _ _ _).mp hz with hh | hh
      · have := hcutU.occupied_le hh
        omega
      · simp only [List.mem_singleton] at hh
        omega
    have h₁ := SideBelow.shift (c := -B) haU
    have h₂ := SideBelow.shift (c := -B) htU
    rw [← haEq] at h₁
    rw [← hpEq] at h₂
    change SideBelow ((L.passive.shift B).shift (-B)) (B+20 + -B) at h₂
    rw [show B+20 + -B = 20 by omega] at h₂
    refine ⟨norm_unshift _ (haEq ▸ hnormal),norm_unshift _ (hpEq ▸ ht),?_,?_,?_,?_⟩
    · have he := congrArg Side.p haEq
      change L.active.p+B = g'.p at he
      omega
    · have he := congrArg Side.p hpEq
      change L.passive.p+B = t.p at he
      omega
    · simpa [Side.shift,List.map_map,Function.comp_def] using h₁
    · have hh : SideBelow L.passive 20 := by
        simpa [Side.shift,List.map_map,Function.comp_def] using h₂
      exact hh.mono (by omega)
  refine ⟨n+j+a+e,i,hmCut,hband,?_⟩
  rw [hlocalEq]
  exact (((hseg.append hside).append (by simpa [Nat.add_assoc] using habs)).append
    (by simpa [Nat.add_assoc] using hseg')).reframeEnd heq

end A379059.Mode

/- Passo.lean -/

namespace A379059

open Mode

theorem band_of_local {r : ℕ} {u : Local}
    (hf : localFinish (parity r) u) (hg : localGood u) :
    Band r (u.toWalk (centre r)) := by
  let B := centre r
  let s := u.active.shift B
  let t := u.passive.shift B
  let x := u.x+B
  refine ⟨u.positive,s,t,x,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [s,x,Periodic,read_shift] using hf.1
  · change B ≤ u.active.p+B
    have := hg.1
    omega
  · simpa [add_comm] using hg.2.1.shift B
  · change B-2 ≤ u.passive.p+B
    have := hg.2.2.1
    omega
  · simpa [add_comm] using hg.2.2.2.1.shift B
  · have hh := congrArg Mode.extra (read_shift u.passive (0:ℤ) B)
    change t.extra.map (· - t.p) = u.passive.extra.map (· - u.passive.p) at hh
    rw [hh]
    exact hg.2.2.2.2
  · have he := centre_parity r
    have h := hf.2
    rw [show Mode.read s x = Mode.read u.active u.x from read_shift _ _ _]
    change (r : ℤ)^2 - (u.passive.p+B) < u.active.p+B+(Mode.read u.active u.x).mu
    omega

theorem advance_band (cert : Certificates) (r k : ℕ) (s : Walk) (hr : 1000 ≤ r)
    (hb : Band r s) (hs : Represents s k) :
    ∃ n u, 0 < n ∧ Segment IndexBound k s n u ∧ Band (r+1) u := by
  obtain ⟨b,w,t,x,rfl,hper,hw,hwB,ht,htB,hprof,hguard⟩ := hb
  let B := centre (r+1)
  have hg := centre_gap r
  have hwN : w.Normal := by cases b <;> first | exact hs.normal.1 | exact hs.normal.2.1
  have htN : t.Normal := by cases b <;> first | exact hs.normal.1 | exact hs.normal.2.1
  have ht₁ : centre r-2 ≤ t.mass := by unfold Side.mass; omega
  have ht₂ := htB.mass_le htN
  have hwb : w.p ≤ B-60 := by have := hwB.1; omega
  have hwb' : SideBelow w (B+20) := hwB.mono (by omega)
  obtain ⟨n,u,y,hu,huN,huP,hu₁,hu₂,huB,huG,huK⟩ :=
    initial_to_cut hr hwN hper hw hwb hwb' ht₁ ht₂ hguard hs.size
  let v := u.shift (-B)
  let z := y + (-B)
  have hvp : v.p = u.p-B := by change u.p + (-B) = u.p-B; omega
  have hv : v.shift B = u := by simp [v,Side.shift,List.map_map,Function.comp_def]
  have hz : z+B = y := by dsimp [z]; omega
  have hvN := Side.normal_shift (-B) huN
  have hvB : SideBelow v 20 := by
    have h := huB.shift (-B)
    change SideBelow v (B+20 + -B) at h
    rwa [show B+20 + -B = 20 by omega] at h
  have hzp : Periodic v z := by simpa only [v,z,Periodic,read_shift] using huP
  have hc : (v.p,Mode.read v z) ∈ cut := mem_cut (by omega) (by omega) hzp
  obtain ⟨d,hd,hf⟩ := first_catalogue cert (parity_cases (r+1)) hc
  rw [atBase_read, show (Mode.read v z).v+v.p = z by simp [Mode.read]] at hf
  have hvA : centre r ≤ v.p+B := by omega
  have hvg : (r : ℤ)^2 - t.p < v.p+B+(Mode.read v z).mu := by
    have hread : Mode.read v z = Mode.read u y := read_shift _ _ _
    rw [hread]
    omega
  have huK' : (oriented b (v.shift B) t (z+B)).size = ((k+n : ℕ) : ℤ) := by
    rw [hv,hz]
    exact huK
  obtain ⟨j,m,q,Y,hj,hq,hqN,hqB,hq₁,hY,hm,hfY,hy₁,hy₂,he,hb⟩ :=
    first_lift hr htN ht htB hvN hzp hvA hvB hvg huK' hf
  change Segment IndexBound (k+n) (oriented b (v.shift B) t (z+B)) (j+1)
    (oriented (!b) m q (d.y+B)) at hj
  rw [hv,hz] at hj
  have hu' := hu.append hj
  have hmK := hu'.size_end hs.normal hs.size
  rw [hY] at hm hfY
  obtain ⟨a,i,hi,hin,hA⟩ := return_to_local cert hr htN hqN ht htB hprof
    hq hq₁ hqB hy₁ hy₂ hfY (by rwa [hb,← hm])
  have hA' : Segment IndexBound (k+(n+(j+1))) (oriented (!b) m q (d.y+B)) a
      ((localStart d i).toWalk B) := by simpa [hb,← hm] using hA
  have hall := hu'.append hA'
  obtain ⟨f,w,hwf,hwg,hf⟩ := local_catalogue cert hd hi
  rw [he] at hf hwf
  have hfk := hall.size_end hs.normal hs.size
  have hlast := hf.lift hr hin hfk
  exact ⟨n+(j+1)+a+f,w.toWalk B,by omega,hall.append hlast,band_of_local hwf hwg⟩

end A379059

/- Ripetizioni.lean -/

namespace A379059.Mode

theorem SingleTrace.weaken {b e c f : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : SingleTrace b e s x n t y) (hb : b ≤ c) (he : e ≤ f) :
    SingleTrace c f s x n t y := by
  induction h with
  | nil => exact .nil _ _
  | cons hc hz he' _ ih => exact .cons hc (le_trans hz hb) (le_trans he' he) ih

theorem SingleTrace.append {ceiling error : ℤ} {s t u : Side} {x y z : ℤ} {n j : ℕ}
    (h : SingleTrace ceiling error s x n t y) (h' : SingleTrace ceiling error t y j u z) :
    SingleTrace ceiling error s x (n+j) u z := by
  induction h with
  | nil => simpa using h'
  | @cons s t x w y n hc hb he _ ih =>
    rw [show n+1+j = n+j+1 by omega]
    exact .cons hc hb he (ih h')

theorem side_shift_add (s : Side) (a b : ℤ) :
    (s.shift a).shift b = s.shift (a+b) := by
  simp [Side.shift,List.map_map,Function.comp_def,add_assoc]

/-- Replay a cycle in which the free minimum advances by the number of moves. -/
theorem SingleTrace.repeat_shift {b e : ℤ} {s : Side} {x : ℤ} {d : ℕ}
    (h : SingleTrace b e s x d (s.shift d) (x+d)) (j : ℕ) :
    SingleTrace (b+((j*d : ℕ) : ℤ)) e s x (j*d) (s.shift (j*d : ℕ))
      (x+(j*d : ℕ)) := by
  induction j with
  | zero => simpa [Side.shift] using (SingleTrace.nil (bound := b) (error := e) s x)
  | succ j ih =>
    have hstep : SingleTrace (b+((j*d : ℕ) : ℤ)) e (s.shift (j*d : ℕ)) (x+(j*d : ℕ)) d
        (s.shift ((j*d : ℕ)+(d : ℤ))) (x+((j*d : ℕ)+(d : ℤ))) := by
      simpa only [side_shift_add, add_assoc, add_comm (d : ℤ) ((j*d : ℕ) : ℤ)]
        using h.shift ((j*d : ℕ) : ℤ)
    have ht := ih.append hstep
    have hu := ht.weaken (by omega : b+((j*d : ℕ) : ℤ) ≤ b+((j*d : ℕ) : ℤ)+d) le_rfl
    simpa only [Nat.succ_mul,Nat.cast_add,add_assoc] using hu

def cycleLength (u : Mode) : ℕ := if u.v = -1 then 1 else 5

/-- Upper bound on the relative modulus reached during one cycle. -/
def cycleCeiling (u : Mode) : ℤ :=
  if u.v = -1 then 0 else if -3 ≤ u.v ∧ u.v ≤ 2 then 7 else 16

def sideBlock (b e : ℤ) : ℕ → Side → ℤ → Option (Side × ℤ)
  | 0, s, x => some (s,x)
  | n+1, s, x => do
    let z ← s.candidate x
    if z ≤ b ∧ |s.mass-z| ≤ e then sideBlock b e n (s.add z) z else none

theorem sideBlock_sound {ceiling error : ℤ} {s t : Side} {x y : ℤ} {n : ℕ}
    (h : sideBlock ceiling error n s x = some (t,y)) :
    SingleTrace ceiling error s x n t y := by
  induction n generalizing s x with
  | zero =>
    simp [sideBlock] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil _ _
  | succ n ih =>
    cases hc : s.candidate x with
    | none => simp [sideBlock,hc] at h
    | some z =>
      by_cases hz : z ≤ ceiling ∧ |s.mass-z| ≤ error
      · exact .cons hc hz.1 hz.2 (ih (by simpa [sideBlock,hc,hz] using h))
      · simp [sideBlock,hc,hz] at h

def cycleValid (u : Mode) : Prop :=
  sideBlock u.cycleCeiling 11 u.cycleLength (u.atBase 0) u.v =
    some (u.atBase (u.cycleLength : ℤ), u.v+u.cycleLength)

instance (u : Mode) : Decidable (cycleValid u) := by
  unfold cycleValid
  infer_instance

theorem cycle_catalogue : modes.all (fun u => decide (cycleValid u)) = true := by
  decide +kernel

theorem cycle_trace (u : Mode) (hu : u ∈ modes) :
    SingleTrace u.cycleCeiling 11 (u.atBase 0) u.v u.cycleLength
      ((u.atBase 0).shift u.cycleLength) (u.v+u.cycleLength) := by
  have hc := all_mem cycle_catalogue hu
  have ht := sideBlock_sound hc
  simpa [atBase,Side.shift] using ht

end A379059.Mode

/- PrefissoPeriodico.lean -/

namespace A379059.Mode

/-- A fixed upper bound on the index error proves both thresholds above a fixed modulus. -/
theorem squareBounds_from_range {k : ℕ} {m z e : ℤ} {b : Bool}
    (hm : 1 ≤ m) (hz : m ≤ z) (he : |(k : ℤ)-2*z| ≤ e)
    (h₁ : e^2 < 4*m) (h₂ : 10000*e^2 < 25281*m) :
    SquareBounds k (signed b z) := by
  have he' : ((k : ℤ)-2*z)^2 ≤ e^2 := by
    have ha := abs_nonneg ((k : ℤ)-2*z)
    have hpos : 0 ≤ e := le_trans ha he
    simpa [← pow_two,sq_abs] using (mul_le_mul he he ha hpos)
  cases b
  · have hnot : ¬ 10 ≤ -z := by omega
    have hnot' : ¬ 1000 ≤ -z := by omega
    simp [SquareBounds,signed,hnot,hnot']
  · change SquareBounds k z
    exact ⟨fun _ => by omega,fun _ => by omega⟩

theorem SingleTrace.lift_base
    {ceiling m error : ℤ} {s f t : Side} {x y : ℤ} {n k : ℕ} {b : Bool} {l : List ℤ}
    (h : SingleTrace ceiling 11 s x n f y) (hn : s.Normal)
    (hs : SideBelow s ceiling) (hx : 0 < x)
    (hk : (oriented b (s.withExtras l) t x).size = k)
    (hm : 1 ≤ m) (hp : m ≤ s.p) (hxlo : m-5 ≤ x) (hxhi : x ≤ ceiling)
    (hcross : ∀ x z w, m-5 ≤ x → x ≤ ceiling → z ≤ ceiling → ¬t.occupied w →
        (∃ j : ℕ, 0 < j ∧ x+w = (j : ℤ)^2) → z < w)
    (ho : ∀ w ∈ l, ceiling+1 < w)
    (he : ∀ z, m ≤ z → z ≤ ceiling → |t.mass-1+(l.length : ℤ)-z| ≤ error)
    (h₁ : (11+error)^2 < 4*m) (h₂ : 10000*(11+error)^2 < 25281*m) :
    Segment SquareBounds k (oriented b (s.withExtras l) t x) n (oriented b (f.withExtras l) t y) := by
  induction h generalizing k with
  | nil => exact .nil _ _
  | @cons s f x z y n hc hb hzerror _ ih =>
    have hf := (Side.candidate_spec hc).1
    have hsp := Side.add_spec hn hf
    have hlow := Walk.candidate_ge_p hc
    have hz : 0 < z := by omega
    have hnf : ¬(s.withExtras l).occupied z := by
      rw [Side.occupied_withExtras]
      rintro (hh | hh)
      · exact hf hh
      · have := ho z hh
        omega
    have hj := (Side.candidate_spec hc).2.1
    have hmin : ∀ w, ¬ (s.withExtras l).occupied w → Jump x w → z ≤ w :=
      fun w hw => (Side.candidate_spec hc).2.2 w
        (fun hh => hw ((Side.occupied_withExtras _ _ _).mpr (.inl hh)))
    have hnext : (oriented b (s.withExtras l) t x).Next (signed b z) := by
      apply oriented_next_same_min hx hz hnf hj hmin
      intro w _ hw hj
      exact .inl (hcross x z w hxlo hxhi hb hw hj)
    have hB := hs.add hn hf hb
    have hadd : (s.withExtras l).add z = (s.add z).withExtras l := by
      apply Side.add_withExtras
      · intro w hw
        have := ho w hw
        omega
      · intro w hw
        have := ho w hw
        have := hB.1
        omega
    have hins := oriented_insert_same (s := s.withExtras l) (t := t) (x := x) (b := b) hz
    rw [hadd] at hins
    have hend : (oriented b ((s.add z).withExtras l) t z).size = ((k+1 : ℕ) : ℤ) := by
      rw [oriented_size,Side.mass_withExtras] at hk ⊢
      have := hsp.2.2.1
      omega
    have hcount : |((k+1 : ℕ) : ℤ)-2*z| ≤ 11+error := by
      have h := he z (by omega) hb
      rw [oriented_size,Side.mass_withExtras] at hk
      rw [abs_le] at hzerror h ⊢
      constructor <;> omega
    have hbs := squareBounds_from_range (b := b) hm (by omega) hcount h₁ h₂
    exact .cons hnext hbs (hins.symm ▸ ih hsp.2.1 hB hz hend (by have := hsp.1; omega) (by omega) hb)

end A379059.Mode

/- PrefissoCompresso.lean -/

namespace A379059.Mode

/-- A window in which many full periods can be checked together. -/
structure Window where
  positive : Bool
  model : Side
  fixed : Side
  ignored : List ℤ
  x : ℤ
  cycles : ℕ

namespace Window

def ofWalk (cycles : ℕ) (s : Walk) : Window :=
  let positive := decide (0 ≤ s.last)
  let a := if positive then s.pos else s.neg
  let t := if positive then s.neg else s.pos
  let extra := a.extra.takeWhile (fun z => decide (z ≤ a.p+11))
  ⟨positive,⟨a.p,extra⟩,t,a.extra.drop extra.length,(s.last.natAbs : ℤ),cycles⟩

def mode (w : Window) : Mode := read w.model w.x

def length (w : Window) : ℕ := w.cycles * w.mode.cycleLength

def ceiling (w : Window) : ℤ := w.model.p+w.mode.cycleCeiling+w.length

def start (w : Window) : Walk := oriented w.positive (w.model.withExtras w.ignored) w.fixed w.x

def endState (w : Window) : Walk :=
  oriented w.positive ((w.model.shift w.length).withExtras w.ignored)
    w.fixed (w.x+w.length)

def centreCount (w : Window) : ℤ := w.fixed.mass-1+w.ignored.length

def discrepancy (w : Window) : ℤ :=
  max |w.centreCount-w.model.p| |w.centreCount-w.ceiling|

def root (w : Window) : ℕ := rootFast (w.fixed.p+w.model.p-6).toNat

def crossGuard (w : Window) : Prop :=
  w.ceiling < w.fixed.p ∨
    (w.root : ℤ)^2 < w.fixed.p+w.model.p-5 ∧
    2*w.ceiling < (((w.root+1 : ℕ) : ℤ))^2

instance (w : Window) : Decidable w.crossGuard := by
  unfold crossGuard
  infer_instance

theorem cross_after {w : Window} (hg : w.crossGuard) (x z y : ℤ)
    (hx : w.model.p-5 ≤ x) (hx' : x ≤ w.ceiling) (hz : z ≤ w.ceiling)
    (hf : ¬w.fixed.occupied y) (hj : ∃ j : ℕ, 0 < j ∧ x+y = (j : ℤ)^2) : z < y := by
  have hp : w.fixed.p ≤ y := by
    by_contra hn
    exact hf (.inl (by omega))
  rcases hg with hb | ⟨hl,hu⟩
  · omega
  · obtain ⟨j,_,hj⟩ := hj
    by_cases h : j ≤ w.root
    · have h' := Side.sq_le_sq h
      omega
    · have h' := Side.sq_le_sq (show w.root+1 ≤ j by omega)
      omega

def Good (w : Window) (s : Walk) : Prop :=
  w.start = s ∧ Periodic w.model w.x ∧ w.model.Normal ∧
  SideBelow w.model w.ceiling ∧ 0 < w.x ∧ 1 ≤ w.model.p ∧
  w.crossGuard ∧ (∀ z ∈ w.ignored, w.ceiling+1 < z) ∧
  (11+w.discrepancy)^2 < 4*w.model.p ∧
  10000*(11+w.discrepancy)^2 < 25281*w.model.p

instance (s : Side) : Decidable s.Normal := by
  unfold Side.Normal
  infer_instance

instance (w : Window) (s : Walk) : Decidable (w.Good s) := by
  unfold Good
  infer_instance

theorem discrepancy_le (w : Window) (z : ℤ) (hp : w.model.p ≤ z) (hc : z ≤ w.ceiling) :
    |w.centreCount-z| ≤ w.discrepancy := by
  have ha := le_max_left |w.centreCount-w.model.p| |w.centreCount-w.ceiling|
  have hb := le_max_right |w.centreCount-w.model.p| |w.centreCount-w.ceiling|
  change |w.centreCount-w.model.p| ≤ w.discrepancy at ha
  change |w.centreCount-w.ceiling| ≤ w.discrepancy at hb
  rw [abs_le] at ha hb ⊢
  constructor <;> omega

theorem trace {w : Window} {s : Walk} (h : w.Good s) :
    SingleTrace w.ceiling 11 w.model w.x w.length
      (w.model.shift w.length) (w.x+w.length) := by
  have hu : w.mode ∈ modes := h.2.1
  have hh := ((cycle_trace w.mode hu).repeat_shift w.cycles).shift w.model.p
  have hbase : (w.mode.atBase 0).shift w.model.p = w.model := by
    change ((read w.model w.x).atBase 0).shift w.model.p = w.model
    simpa [atBase,Side.shift] using atBase_read w.model w.x
  have hx : w.mode.v+w.model.p = w.x := by simp [mode,read]
  change SingleTrace (w.mode.cycleCeiling+(w.length : ℤ)+w.model.p) 11
    ((w.mode.atBase 0).shift w.model.p) (w.mode.v+w.model.p) w.length
    (((w.mode.atBase 0).shift w.length).shift w.model.p) (w.mode.v+w.length+w.model.p) at hh
  rwa [side_shift_add, add_comm (w.length : ℤ) w.model.p, ← side_shift_add, hbase,
    show w.mode.v+w.length+w.model.p = w.x+w.length by omega,
    show w.mode.cycleCeiling+(w.length : ℤ)+w.model.p = w.ceiling by unfold ceiling; omega,
    hx] at hh

theorem segment {w : Window} {s : Walk} {k : ℕ} (h : w.Good s) (hk : s.size = k) :
    Segment SquareBounds k s w.length w.endState := by
  obtain ⟨he,hp,hn,hc,hx,hmin,hq,hl,h₁,h₂⟩ := h
  have ht := trace (show w.Good s from ⟨he,hp,hn,hc,hx,hmin,hq,hl,h₁,h₂⟩)
  have hs : (oriented w.positive (w.model.withExtras w.ignored) w.fixed w.x).size = k := by
    change w.start.size = k
    rwa [he]
  obtain ⟨hxlo,hxhi,_,_⟩ := hp.step
  have hv : w.mode.v ≤ 11 := by change w.x-w.model.p ≤ 11; omega
  have hcap : w.mode.v ≤ w.mode.cycleCeiling := by
    unfold cycleCeiling
    split
    · omega
    · split <;> omega
  have hxhi' : w.x ≤ w.ceiling := by
    change w.x-w.model.p ≤ w.mode.cycleCeiling at hcap
    unfold ceiling
    omega
  have hSeg := ht.lift_base hn hc hx hs hmin (le_refl _) hxlo hxhi'
    (cross_after hq) hl w.discrepancy_le h₁ h₂
  exact he ▸ hSeg

end Window

def runWindow (cycles : ℕ) (s : Walk) : Option (ℕ × Walk) :=
  let w := Window.ofWalk cycles s
  if w.Good s then some (w.length,w.endState) else none

theorem runWindow_correct {cycles k len : ℕ} {s t : Walk} (hk : s.size = k)
    (h : runWindow cycles s = some (len,t)) : Segment SquareBounds k s len t := by
  let w := Window.ofWalk cycles s
  change (if w.Good s then some (w.length,w.endState) else none) = some (len,t) at h
  by_cases hw : w.Good s
  · rw [if_pos hw, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact Window.segment hw hk
  · simp [hw] at h

/-- Each pair specifies a short direct check followed by a number of full periods. -/
def blocks : List (ℕ × ℕ) → ℕ → Walk → Option (ℕ × Walk)
  | [], k, s => some (k,s)
  | (raw,cycles)::rest,k,s => do
    let t ← runBlock raw k s
    if cycles = 0 then blocks rest (k+raw) t
    else
      let (len,u) ← runWindow cycles t
      blocks rest (k+raw+len) u

theorem blocks_correct {ops : List (ℕ × ℕ)} {k j : ℕ} {s t : Walk}
    (hn : s.Normal) (hk : s.size = k) (h : blocks ops k s = some (j,t)) :
      k ≤ j ∧ Segment SquareBounds k s (j-k) t := by
  induction ops generalizing k s with
  | nil =>
    simp [blocks] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨le_rfl,by simpa using (Segment.nil k s)⟩
  | cons op ops ih =>
    obtain ⟨raw,cycles⟩ := op
    cases he : runBlock raw k s with
    | none => simp [blocks,he] at h
    | some u =>
      have hr := runBlock_correct hn he
      have un := hr.normal hn
      have uk := hr.size_end hn hk
      by_cases hc : cycles = 0
      · have hh : blocks ops (k+raw) u = some (j,t) := by
          simpa [blocks,he,hc] using h
        obtain ⟨hl,ht⟩ := ih un uk hh
        exact ⟨by omega,by simpa [show raw+(j-(k+raw)) = j-k by omega] using hr.append ht⟩
      · cases hw : runWindow cycles u with
        | none => simp [blocks,he,hc,hw] at h
        | some a =>
          obtain ⟨len,v⟩ := a
          have hr' := runWindow_correct uk hw
          have hh : blocks ops (k+raw+len) v = some (j,t) := by
            simpa [blocks,he,hc,hw] using h
          obtain ⟨hl,ht⟩ := ih (hr'.normal un) (hr'.size_end un uk) hh
          have hf : Segment SquareBounds k s (raw+len+(j-(k+raw+len))) t :=
            (hr.append hr').append (by simpa only [Nat.add_assoc] using ht)
          exact ⟨by omega, by simpa only [show raw+len+(j-(k+raw+len)) = j-k by omega] using hf⟩

end A379059.Mode

/- CertificatoBase.lean -/

namespace A379059.Mode

/-- A group of direct checks and periodic windows, with its expected end. -/
structure Checkpoint where
  ops : List (ℕ × ℕ)
  index : ℕ
  state : Walk

/-- Check each group, then use its verified literal state for the next group. -/
def Checkpoint.run : List Checkpoint → ℕ → Walk → Option (ℕ × Walk)
  | [], k, s => some (k, s)
  | c :: cs, k, s =>
    if blocks c.ops k s = some (c.index, c.state) then
      run cs c.index c.state
    else none

theorem Checkpoint.correct {cs : List Checkpoint} {k j : ℕ} {s t : Walk}
    (hn : s.Normal) (hk : s.size = k) (h : Checkpoint.run cs k s = some (j, t)) :
    k ≤ j ∧ Segment SquareBounds k s (j - k) t := by
  induction cs generalizing k s with
  | nil =>
    simp [Checkpoint.run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, by simpa using Segment.nil k s⟩
  | cons c cs ih =>
    by_cases hc : blocks c.ops k s = some (c.index, c.state)
    · obtain ⟨hkc, hs⟩ := blocks_correct hn hk hc
      have hsize := hs.size_end hn hk
      have hsum : k + (c.index - k) = c.index := Nat.add_sub_of_le hkc
      rw [hsum] at hsize
      have hrest : Checkpoint.run cs c.index c.state = some (j, t) := by
        simpa [Checkpoint.run, hc] using h
      obtain ⟨hcj, ht⟩ := ih (hs.normal hn) hsize hrest
      have ht' : Segment SquareBounds (k + (c.index - k)) c.state (j - c.index) t := by
        rwa [hsum]
      have hjoined := hs.append ht'
      exact ⟨hkc.trans hcj,
        by simpa only [show c.index - k + (j - c.index) = j - k by omega] using hjoined⟩
    · simp [Checkpoint.run, hc] at h

end A379059.Mode

namespace A379059

theorem Segment.extendCheckpoint {cs : List Mode.Checkpoint} {k j : ℕ} {s t : Walk}
    (h : Segment SquareBounds 0 Walk.initial k s) (hc : Mode.Checkpoint.run cs k s = some (j, t)) :
    Segment SquareBounds 0 Walk.initial j t := by
  have hk : s.size = k := by
    simpa using h.size_end Walk.initial_normal (by decide : Walk.initial.size = 0)
  obtain ⟨hle, ht⟩ := Mode.Checkpoint.correct (h.normal Walk.initial_normal) hk hc
  have ht' : Segment SquareBounds (0 + k) s (j - k) t := by simpa only [Nat.zero_add] using ht
  simpa only [Nat.add_sub_of_le hle] using h.append ht'

end A379059

/- BaseSegmento.lean -/

namespace A379059

private def baseState3669 : Walk := ⟨⟨1862, []⟩, ⟨1806, [1807, 1811, 1860]⟩, -1807⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck3669 : Mode.Checkpoint.run [
  ⟨[(32, 0)], 32, ⟨⟨14, [18]⟩, ⟨19, []⟩, 18⟩⟩,
  ⟨[(32, 0)], 64, ⟨⟨33, []⟩, ⟨33, []⟩, 29⟩⟩,
  ⟨[(32, 0)], 96, ⟨⟨51, []⟩, ⟨46, [50]⟩, -45⟩⟩,
  ⟨[(32, 0)], 128, ⟨⟨69, []⟩, ⟨61, []⟩, 68⟩⟩,
  ⟨[(32, 0)], 160, ⟨⟨86, []⟩, ⟨76, []⟩, 85⟩⟩,
  ⟨[(32, 0)], 192, ⟨⟨94, [98]⟩, ⟨99, []⟩, 93⟩⟩,
  ⟨[(32, 0)], 224, ⟨⟨112, [113]⟩, ⟨113, []⟩, 111⟩⟩,
  ⟨[(32, 0)], 256, ⟨⟨129, []⟩, ⟨129, []⟩, 127⟩⟩,
  ⟨[(32, 0)], 288, ⟨⟨144, [145]⟩, ⟨145, []⟩, 143⟩⟩,
  ⟨[(32, 0)], 320, ⟨⟨158, [162]⟩, ⟨163, []⟩, 157⟩⟩,
  ⟨[(32, 0)], 352, ⟨⟨171, [172, 181]⟩, ⟨181, []⟩, 172⟩⟩,
  ⟨[(32, 0)], 384, ⟨⟨201, []⟩, ⟨181, [182, 183, 184, 200]⟩, -182⟩⟩,
  ⟨[(32, 0)], 416, ⟨⟨217, []⟩, ⟨201, []⟩, 216⟩⟩,
  ⟨[(32, 0)], 448, ⟨⟨229, []⟩, ⟨221, []⟩, 228⟩⟩,
  ⟨[(32, 0)], 480, ⟨⟨243, []⟩, ⟨238, [242]⟩, -237⟩⟩,
  ⟨[(32, 0)], 512, ⟨⟨266, []⟩, ⟨245, [247, 248, 264]⟩, -247⟩⟩,
  ⟨[(32, 0)], 544, ⟨⟨281, []⟩, ⟨265, []⟩, 280⟩⟩,
  ⟨[(32, 0)], 576, ⟨⟨289, []⟩, ⟨289, []⟩, -286⟩⟩,
  ⟨[(32, 0)], 608, ⟨⟨314, []⟩, ⟨295, [314]⟩, -294⟩⟩,
  ⟨[(32, 0)], 640, ⟨⟨314, []⟩, ⟨328, []⟩, -325⟩⟩,
  ⟨[(32, 0)], 672, ⟨⟨332, [333, 334, 337]⟩, ⟨338, [339]⟩, 333⟩⟩,
  ⟨[(32, 0)], 704, ⟨⟨340, [366]⟩, ⟨365, []⟩, 366⟩⟩,
  ⟨[(32, 0)], 736, ⟨⟨365, [366]⟩, ⟨370, [371, 372]⟩, -371⟩⟩,
  ⟨[(32, 0)], 768, ⟨⟨375, [377, 394]⟩, ⟨393, []⟩, 377⟩⟩,
  ⟨[(32, 0)], 800, ⟨⟨393, [394]⟩, ⟨408, []⟩, -405⟩⟩,
  ⟨[(32, 0)], 832, ⟨⟨412, [419]⟩, ⟨420, [422]⟩, 411⟩⟩,
  ⟨[(32, 0)], 864, ⟨⟨423, []⟩, ⟨443, []⟩, -440⟩⟩,
  ⟨[(32, 0)], 896, ⟨⟨446, [447, 452]⟩, ⟨450, []⟩, 447⟩⟩,
  ⟨[(32, 0)], 928, ⟨⟨451, [452]⟩, ⟨478, []⟩, -475⟩⟩,
  ⟨[(32, 0)], 960, ⟨⟨478, [479, 480, 481]⟩, ⟨480, [482]⟩, 481⟩⟩,
  ⟨[(7, 25), (25, 0)], 1017, ⟨⟨513, []⟩, ⟨503, [504, 505, 512]⟩, -504⟩⟩,
  ⟨[(11, 4), (21, 0)], 1069, ⟨⟨525, [526, 544]⟩, ⟨543, [545]⟩, 526⟩⟩,
  ⟨[(25, 25), (7, 0)], 1126, ⟨⟨547, [549, 578]⟩, ⟨579, []⟩, 578⟩⟩,
  ⟨[(7, 21), (6, 22), (19, 0)], 1201, ⟨⟨589, [613]⟩, ⟨613, []⟩, 587⟩⟩,
  ⟨[(28, 4), (4, 0)], 1253, ⟨⟨637, [638]⟩, ⟨617, []⟩, 638⟩⟩,
  ⟨[(32, 0)], 1285, ⟨⟨649, []⟩, ⟨635, [636, 637, 649]⟩, -636⟩⟩,
  ⟨[(32, 0)], 1317, ⟨⟨669, [671]⟩, ⟨648, [649]⟩, 671⟩⟩,
  ⟨[(32, 0)], 1349, ⟨⟨684, [686]⟩, ⟨665, [683]⟩, -664⟩⟩,
  ⟨[(25, 4), (7, 0)], 1401, ⟨⟨687, []⟩, ⟨714, [715, 716]⟩, -715⟩⟩,
  ⟨[(32, 0)], 1433, ⟨⟨710, [711, 721]⟩, ⟨722, [723]⟩, 711⟩⟩,
  ⟨[(32, 0)], 1465, ⟨⟨740, []⟩, ⟨727, []⟩, 738⟩⟩,
  ⟨[(32, 0)], 1497, ⟨⟨760, [762]⟩, ⟨735, [736, 737, 759]⟩, -736⟩⟩,
  ⟨[(29, 31), (3, 0)], 1560, ⟨⟨798, []⟩, ⟨763, [764]⟩, 797⟩⟩,
  ⟨[(32, 0)], 1592, ⟨⟨801, []⟩, ⟨791, [792, 800]⟩, -792⟩⟩,
  ⟨[(13, 28), (16, 30), (3, 0)], 1682, ⟨⟨843, []⟩, ⟨841, []⟩, 842⟩⟩,
  ⟨[(3, 29), (16, 32), (6, 31), (7, 0)], 1806, ⟨⟨925, []⟩, ⟨883, []⟩, 924⟩⟩,
  ⟨[(9, 32), (6, 31), (17, 0)], 1901, ⟨⟨969, []⟩, ⟨933, [968]⟩, -931⟩⟩,
  ⟨[(0, 5), (15, 5), (17, 0)], 1983, ⟨⟨1014, []⟩, ⟨969, [978, 1014]⟩, -978⟩⟩,
  ⟨[(9, 5), (12, 5), (11, 0)], 2065, ⟨⟨1014, []⟩, ⟨1052, [1054]⟩, -1054⟩⟩,
  ⟨[(14, 5), (17, 5), (1, 0)], 2147, ⟨⟨1088, [1089]⟩, ⟨1060, []⟩, 1089⟩⟩,
  ⟨[(29, 32), (3, 0)], 2211, ⟨⟨1107, []⟩, ⟨1105, [1106]⟩, 1106⟩⟩,
  ⟨[(3, 36), (29, 0)], 2279, ⟨⟨1153, []⟩, ⟨1125, [1126, 1127, 1152]⟩, -1126⟩⟩,
  ⟨[(30, 37), (2, 0)], 2348, ⟨⟨1197, []⟩, ⟨1153, []⟩, 1196⟩⟩,
  ⟨[(32, 0)], 2380, ⟨⟨1202, []⟩, ⟨1178, [1180, 1200]⟩, -1180⟩⟩,
  ⟨[(26, 37), (6, 0)], 2449, ⟨⟨1250, []⟩, ⟨1201, []⟩, 1249⟩⟩,
  ⟨[(8, 41), (6, 40), (14, 41), (4, 0)], 2603, ⟨⟨1304, []⟩, ⟨1301, []⟩, 1303⟩⟩,
  ⟨[(2, 40), (16, 6), (14, 0)], 2705, ⟨⟨1353, []⟩, ⟨1351, [1352, 1353, 1354]⟩, -1354⟩⟩,
  ⟨[(3, 48), (18, 5), (11, 0)], 2810, ⟨⟨1406, []⟩, ⟨1405, [1406]⟩, -1406⟩⟩,
  ⟨[(4, 7), (19, 7), (9, 0)], 2912, ⟨⟨1454, [1455, 1457]⟩, ⟨1457, [1459]⟩, 1455⟩⟩,
  ⟨[(8, 48), (10, 45), (6, 46), (8, 0)], 3083, ⟨⟨1514, [1519, 1568]⟩, ⟨1569, []⟩, 1519⟩⟩,
  ⟨[(6, 45), (6, 47), (14, 7), (6, 0)], 3242, ⟨⟨1617, [1619, 1625]⟩, ⟨1625, []⟩, 1619⟩⟩,
  ⟨[(11, 47), (17, 45), (4, 0)], 3366, ⟨⟨1685, []⟩, ⟨1683, []⟩, 1684⟩⟩,
  ⟨[(2, 49), (17, 45), (6, 49), (7, 0)], 3541, ⟨⟨1801, []⟩, ⟨1741, [1800]⟩, -1800⟩⟩,
  ⟨[(12, 45), (6, 51), (14, 0)], 3669, ⟨⟨1862, []⟩, ⟨1806, [1807, 1811, 1860]⟩, -1807⟩⟩
] 0 Walk.initial = some (3669, baseState3669) := by
  decide +kernel

private def baseState16262 : Walk := ⟨⟨8068, [8070, 8071, 8192]⟩, ⟨8193, []⟩, 8070⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck16262 : Mode.Checkpoint.run [
  ⟨[(5, 45), (6, 51), (20, 7), (1, 0)], 3832, ⟨⟨1923, []⟩, ⟨1909, [1911, 1922]⟩, -1911⟩⟩,
  ⟨[(16, 53), (16, 0)], 3917, ⟨⟨1931, [1932, 1936, 1985]⟩, ⟨1985, []⟩, 1932⟩⟩,
  ⟨[(5, 45), (6, 55), (21, 0)], 4049, ⟨⟨2001, [2048]⟩, ⟨2049, []⟩, 2000⟩⟩,
  ⟨[(0, 45), (6, 56), (8, 59), (6, 58), (8, 59), (4, 0)], 4358, ⟨⟨2179, []⟩, ⟨2181, []⟩, -2180⟩⟩,
  ⟨[(2, 58), (8, 10), (17, 65), (5, 0)], 4563, ⟨⟨2249, [2254, 2263, 2312]⟩, ⟨2313, []⟩, 2254⟩⟩,
  ⟨[(13, 7), (17, 60), (2, 0)], 4690, ⟨⟨2379, []⟩, ⟨2313, []⟩, 2378⟩⟩,
  ⟨[(9, 60), (6, 60), (13, 60), (4, 0)], 4902, ⟨⟨2453, []⟩, ⟨2451, []⟩, 2452⟩⟩,
  ⟨[(2, 62), (13, 60), (6, 62), (11, 0)], 5118, ⟨⟨2593, []⟩, ⟨2525, [2528, 2592]⟩, -2521⟩⟩,
  ⟨[(3, 10), (17, 65), (12, 0)], 5265, ⟨⟨2598, [2599, 2600, 2601, 2665]⟩, ⟨2665, []⟩, 2599⟩⟩,
  ⟨[(2, 60), (6, 67), (14, 60), (6, 67), (4, 0)], 5551, ⟨⟨2739, [2813]⟩, ⟨2813, []⟩, 2813⟩⟩,
  ⟨[(12, 60), (6, 69), (14, 0)], 5712, ⟨⟨2821, [2822, 2823, 2824, 2888]⟩, ⟨2889, []⟩, 2822⟩⟩,
  ⟨[(2, 60), (6, 69), (17, 10), (7, 0)], 5923, ⟨⟨2957, [2958, 2959, 2965]⟩, ⟨2965, []⟩, 2958⟩⟩,
  ⟨[(10, 69), (20, 60), (2, 0)], 6084, ⟨⟨3043, []⟩, ⟨3043, []⟩, -3041⟩⟩,
  ⟨[(4, 71), (20, 60), (6, 71), (2, 0)], 6318, ⟨⟨3199, []⟩, ⟨3121, []⟩, 3198⟩⟩,
  ⟨[(19, 10), (13, 0)], 6400, ⟨⟨3201, []⟩, ⟨3199, [3200, 3201]⟩, -3201⟩⟩,
  ⟨[(4, 78), (16, 10), (12, 0)], 6560, ⟨⟨3282, []⟩, ⟨3277, [3278, 3279, 3280]⟩, -3278⟩⟩,
  ⟨[(5, 76), (20, 10), (7, 0)], 6718, ⟨⟨3354, [3355, 3356, 3362]⟩, ⟨3363, []⟩, 3355⟩⟩,
  ⟨[(10, 76), (6, 77), (6, 76), (7, 14), (3, 0)], 7049, ⟨⟨3529, []⟩, ⟨3520, [3522, 3528]⟩, -3522⟩⟩,
  ⟨[(11, 78), (8, 77), (6, 80), (7, 0)], 7316, ⟨⟨3618, [3698]⟩, ⟨3699, []⟩, 3614⟩⟩,
  ⟨[(1, 77), (6, 80), (10, 77), (6, 82), (9, 0)], 7664, ⟨⟨3792, [3872]⟩, ⟨3873, []⟩, 3788⟩⟩,
  ⟨[(1, 77), (6, 83), (10, 14), (15, 0)], 7926, ⟨⟨3962, []⟩, ⟨3966, []⟩, -3963⟩⟩,
  ⟨[(0, 15), (21, 14), (11, 0)], 8103, ⟨⟨4053, [4054]⟩, ⟨4051, []⟩, 4054⟩⟩,
  ⟨[(1, 15), (20, 14), (11, 0)], 8280, ⟨⟨4140, [4142]⟩, ⟨4140, [4141]⟩, -4141⟩⟩,
  ⟨[(6, 15), (25, 76), (1, 0)], 8463, ⟨⟨4232, [4234]⟩, ⟨4232, []⟩, 4231⟩⟩,
  ⟨[(6, 87), (21, 12), (5, 0)], 8642, ⟨⟨4318, [4325]⟩, ⟨4325, []⟩, 4316⟩⟩,
  ⟨[(12, 87), (20, 0)], 8761, ⟨⟨4342, [4345, 4418]⟩, ⟨4419, []⟩, 4341⟩⟩,
  ⟨[(3, 12), (17, 88), (12, 0)], 8941, ⟨⟨4427, [4428, 4432, 4513]⟩, ⟨4513, []⟩, 4428⟩⟩,
  ⟨[(5, 77), (6, 90), (18, 77), (3, 0)], 9217, ⟨⟨4609, []⟩, ⟨4610, []⟩, -4609⟩⟩,
  ⟨[(3, 91), (18, 14), (11, 0)], 9410, ⟨⟨4707, []⟩, ⟨4705, []⟩, 4706⟩⟩,
  ⟨[(3, 91), (20, 14), (9, 0)], 9603, ⟨⟨4803, []⟩, ⟨4800, [4801, 4802]⟩, -4801⟩⟩,
  ⟨[(6, 17), (25, 14), (1, 0)], 9790, ⟨⟨4900, [4902]⟩, ⟨4889, [4890, 4899]⟩, -4890⟩⟩,
  ⟨[(15, 95), (17, 0)], 9917, ⟨⟨4916, [4919, 5000]⟩, ⟨5001, []⟩, 4915⟩⟩,
  ⟨[(3, 14), (15, 17), (14, 0)], 10104, ⟨⟨5101, [5102]⟩, ⟨5001, [5002, 5018, 5099]⟩, -5002⟩⟩,
  ⟨[(15, 14), (16, 17), (1, 0)], 10291, ⟨⟨5191, [5192]⟩, ⟨5101, []⟩, 5192⟩⟩,
  ⟨[(13, 18), (14, 18), (5, 0)], 10503, ⟨⟨5206, []⟩, ⟨5299, []⟩, -5297⟩⟩,
  ⟨[(24, 14), (8, 0)], 10605, ⟨⟨5301, [5303]⟩, ⟨5304, [5306]⟩, 5298⟩⟩,
  ⟨[(8, 18), (16, 96), (5, 18), (3, 0)], 10913, ⟨⟨5505, [5507]⟩, ⟨5409, []⟩, 5507⟩⟩,
  ⟨[(10, 18), (22, 0)], 11035, ⟨⟨5515, [5516, 5517]⟩, ⟨5520, []⟩, -5515⟩⟩,
  ⟨[(5, 17), (27, 0)], 11152, ⟨⟨5533, [5536, 5617]⟩, ⟨5618, [5619]⟩, 5531⟩⟩,
  ⟨[(4, 77), (9, 18), (19, 0)], 11351, ⟨⟨5627, [5726]⟩, ⟨5725, []⟩, 5623⟩⟩,
  ⟨[(1, 96), (5, 18), (21, 96), (5, 0)], 11665, ⟨⟨5832, [5834]⟩, ⟨5834, []⟩, -5831⟩⟩,
  ⟨[(4, 19), (19, 18), (9, 0)], 11882, ⟨⟨5942, [5944]⟩, ⟨5940, [5941]⟩, 5944⟩⟩,
  ⟨[(4, 19), (24, 17), (4, 0)], 12094, ⟨⟨6050, [6051]⟩, ⟨6043, [6044, 6049]⟩, -6044⟩⟩,
  ⟨[(22, 18), (10, 0)], 12216, ⟨⟨6055, [6159]⟩, ⟨6161, [6162]⟩, 6159⟩⟩,
  ⟨[(5, 18), (22, 18), (5, 0)], 12428, ⟨⟨6163, [6164]⟩, ⟨6266, []⟩, -6264⟩⟩,
  ⟨[(16, 17), (16, 0)], 12545, ⟨⟨6270, [6271, 6272, 6273]⟩, ⟨6274, []⟩, 6273⟩⟩,
  ⟨[(3, 109), (14, 96), (6, 108), (9, 0)], 12890, ⟨⟨6391, [6398, 6498]⟩, ⟨6499, []⟩, 6390⟩⟩,
  ⟨[(7, 18), (13, 21), (12, 0)], 13117, ⟨⟨6614, []⟩, ⟨6503, [6513, 6613]⟩, -6513⟩⟩,
  ⟨[(11, 96), (5, 20), (16, 0)], 13345, ⟨⟨6614, [6616, 6620, 6629, 6729]⟩, ⟨6729, []⟩, 6616⟩⟩,
  ⟨[(13, 18), (12, 21), (7, 0)], 13572, ⟨⟨6840, [6841, 6842]⟩, ⟨6732, []⟩, 6841⟩⟩,
  ⟨[(19, 18), (13, 0)], 13694, ⟨⟨6850, []⟩, ⟨6845, [6846]⟩, 6848⟩⟩,
  ⟨[(0, 20), (30, 18), (2, 0)], 13916, ⟨⟨6963, [6964]⟩, ⟨6953, [6960]⟩, -6951⟩⟩,
  ⟨[(15, 20), (17, 0)], 14048, ⟨⟨6963, [6964, 6965, 6966, 6969, 6982, 7082]⟩, ⟨7081, []⟩, 6969⟩⟩,
  ⟨[(20, 17), (12, 0)], 14165, ⟨⟨7081, [7082]⟩, ⟨7084, [7085]⟩, -7085⟩⟩,
  ⟨[(1, 21), (30, 18), (1, 0)], 14392, ⟨⟨7192, [7201]⟩, ⟨7201, []⟩, 7189⟩⟩,
  ⟨[(12, 22), (20, 0)], 14534, ⟨⟨7322, []⟩, ⟨7211, [7213, 7221, 7321]⟩, -7213⟩⟩,
  ⟨[(8, 18), (13, 22), (11, 0)], 14766, ⟨⟨7325, [7444]⟩, ⟨7442, []⟩, 7444⟩⟩,
  ⟨[(20, 17), (12, 0)], 14883, ⟨⟨7440, [7441, 7442, 7444]⟩, ⟨7442, []⟩, 7441⟩⟩,
  ⟨[(6, 22), (26, 0)], 15025, ⟨⟨7458, [7460, 7463, 7563]⟩, ⟨7565, [7566]⟩, 7460⟩⟩,
  ⟨[(3, 18), (18, 21), (11, 0)], 15252, ⟨⟨7687, [7688]⟩, ⟨7565, [7566]⟩, 7688⟩⟩,
  ⟨[(9, 21), (14, 23), (9, 0)], 15504, ⟨⟨7692, []⟩, ⟨7813, [7814]⟩, -7814⟩⟩,
  ⟨[(21, 18), (11, 0)], 15626, ⟨⟨7810, [7811, 7812, 7813, 7816]⟩, ⟨7813, [7814]⟩, 7813⟩⟩,
  ⟨[(11, 21), (20, 21), (1, 0)], 15868, ⟨⟨7930, [7932, 7940]⟩, ⟨7938, []⟩, 7932⟩⟩,
  ⟨[(12, 123), (7, 117), (6, 122), (7, 0)], 16262, ⟨⟨8068, [8070, 8071, 8192]⟩, ⟨8193, []⟩, 8070⟩⟩
] 3669 baseState3669 = some (16262, baseState16262) := by
  decide +kernel

private def baseState37633 : Walk := ⟨⟨18815, [18818]⟩, ⟨18819, []⟩, 18812⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck37633 : Mode.Checkpoint.run [
  ⟨[(3, 117), (6, 123), (10, 22), (13, 0)], 16644, ⟨⟨8322, []⟩, ⟨8323, [8325]⟩, -8325⟩⟩,
  ⟨[(2, 23), (21, 22), (9, 0)], 16901, ⟨⟨8450, [8451, 8452]⟩, ⟨8451, []⟩, 8451⟩⟩,
  ⟨[(3, 23), (20, 22), (9, 0)], 17158, ⟨⟨8580, [8582]⟩, ⟨8577, [8578, 8579]⟩, -8578⟩⟩,
  ⟨[(8, 23), (24, 0)], 17305, ⟨⟨8594, [8714]⟩, ⟨8712, []⟩, 8590⟩⟩,
  ⟨[(1, 116), (7, 127), (21, 20), (3, 0)], 17680, ⟨⟨8836, [8845]⟩, ⟨8845, []⟩, 8833⟩⟩,
  ⟨[(14, 127), (18, 0)], 17839, ⟨⟨8861, [8978]⟩, ⟨8979, []⟩, 8856⟩⟩,
  ⟨[(5, 20), (17, 128), (10, 0)], 18099, ⟨⟨8984, [8985, 8986, 8992, 9113]⟩, ⟨9113, []⟩, 8985⟩⟩,
  ⟨[(7, 117), (6, 130), (18, 117), (1, 0)], 18495, ⟨⟨9247, [9248]⟩, ⟨9249, []⟩, 9246⟩⟩,
  ⟨[(5, 131), (18, 22), (9, 0)], 18768, ⟨⟨9382, [9383, 9384, 9385]⟩, ⟨9385, []⟩, 9383⟩⟩,
  ⟨[(5, 131), (20, 22), (7, 0)], 19041, ⟨⟨9523, []⟩, ⟨9517, [9518, 9519, 9522]⟩, -9518⟩⟩,
  ⟨[(8, 25), (24, 0)], 19198, ⟨⟨9660, [9662]⟩, ⟨9536, [9537, 9538, 9659]⟩, -9535⟩⟩,
  ⟨[(1, 22), (16, 135), (15, 0)], 19475, ⟨⟨9674, [9679, 9800]⟩, ⟨9801, []⟩, 9673⟩⟩,
  ⟨[(5, 22), (15, 25), (12, 0)], 19742, ⟨⟨9941, [9942]⟩, ⟨9801, [9939]⟩, -9939⟩⟩,
  ⟨[(17, 22), (15, 0)], 19884, ⟨⟨9943, [9944, 9945]⟩, ⟨9941, []⟩, 9944⟩⟩,
  ⟨[(1, 25), (31, 0)], 20041, ⟨⟨10083, []⟩, ⟨9958, [9962, 10083]⟩, -9957⟩⟩,
  ⟨[(4, 22), (13, 138), (15, 0)], 20321, ⟨⟨10226, []⟩, ⟨10095, [10103, 10224]⟩, -10094⟩⟩,
  ⟨[(8, 22), (15, 26), (9, 0)], 20593, ⟨⟨10226, [10367]⟩, ⟨10367, [10369]⟩, 10367⟩⟩,
  ⟨[(20, 22), (12, 0)], 20735, ⟨⟨10369, []⟩, ⟨10367, [10369]⟩, 10368⟩⟩,
  ⟨[(5, 140), (25, 22), (2, 0)], 21017, ⟨⟨10514, []⟩, ⟨10502, [10503, 10504, 10512]⟩, -10503⟩⟩,
  ⟨[(13, 26), (19, 0)], 21179, ⟨⟨10519, [10520, 10536, 10657]⟩, ⟨10658, [10659]⟩, 10517⟩⟩,
  ⟨[(21, 21), (11, 0)], 21316, ⟨⟨10658, [10659]⟩, ⟨10658, [10659]⟩, 10659⟩⟩,
  ⟨[(5, 26), (14, 27), (13, 0)], 21613, ⟨⟨10805, [10806]⟩, ⟨10807, [10808, 10809]⟩, -10808⟩⟩,
  ⟨[(1, 26), (23, 135), (7, 143), (1, 0)], 22053, ⟨⟨10953, [10954]⟩, ⟨11101, []⟩, -11100⟩⟩,
  ⟨[(10, 25), (17, 143), (5, 0)], 22353, ⟨⟨11251, []⟩, ⟨11101, [11102, 11106, 11250]⟩, -11102⟩⟩,
  ⟨[(5, 140), (6, 145), (10, 140), (6, 145), (5, 0)], 22955, ⟨⟨11553, []⟩, ⟨11401, [11404, 11408, 11552]⟩, -11404⟩⟩,
  ⟨[(6, 26), (17, 147), (9, 0)], 23264, ⟨⟨11558, [11560, 11561, 11705]⟩, ⟨11705, []⟩, 11560⟩⟩,
  ⟨[(3, 140), (6, 148), (13, 140), (6, 149), (4, 0)], 23873, ⟨⟨11859, [11860, 11869, 12013]⟩, ⟨12013, []⟩, 11860⟩⟩,
  ⟨[(10, 140), (6, 150), (15, 140), (1, 0)], 24335, ⟨⟨12167, [12168]⟩, ⟨12169, []⟩, 12166⟩⟩,
  ⟨[(5, 151), (15, 26), (12, 0)], 24648, ⟨⟨12322, [12323, 12324, 12325]⟩, ⟨12325, []⟩, 12323⟩⟩,
  ⟨[(5, 151), (18, 140), (6, 153), (3, 0)], 25124, ⟨⟨12642, []⟩, ⟨12483, [12640]⟩, -12640⟩⟩,
  ⟨[(15, 140), (6, 153), (11, 0)], 25449, ⟨⟨12801, []⟩, ⟨12646, [12647, 12648, 12656, 12800]⟩, -12648⟩⟩,
  ⟨[(8, 26), (17, 158), (7, 0)], 25769, ⟨⟨12962, []⟩, ⟨12804, [12805, 12806, 12807, 12816, 12960]⟩, -12805⟩⟩,
  ⟨[(9, 26), (17, 156), (6, 0)], 26087, ⟨⟨12964, [12978, 13122]⟩, ⟨13123, []⟩, 12963⟩⟩,
  ⟨[(14, 26), (17, 157), (1, 0)], 26406, ⟨⟨13285, []⟩, ⟨13123, []⟩, 13284⟩⟩,
  ⟨[(19, 27), (13, 0)], 26573, ⟨⟨13287, []⟩, ⟨13288, []⟩, 13286⟩⟩,
  ⟨[(0, 160), (20, 26), (12, 0)], 26895, ⟨⟨13449, []⟩, ⟨13445, [13446, 13447, 13448]⟩, -13446⟩⟩,
  ⟨[(5, 159), (22, 27), (5, 0)], 27221, ⟨⟨13607, [13608, 13609, 13613]⟩, ⟨13613, []⟩, 13608⟩⟩,
  ⟨[(8, 163), (20, 27), (4, 0)], 27551, ⟨⟨13772, [13774, 13778]⟩, ⟨13779, []⟩, 13774⟩⟩,
  ⟨[(9, 164), (22, 26), (1, 0)], 27877, ⟨⟨13932, [13934, 13945]⟩, ⟨13945, []⟩, 13934⟩⟩,
  ⟨[(16, 161), (16, 0)], 28070, ⟨⟨14113, []⟩, ⟨13956, [13957, 13968, 14112]⟩, -13957⟩⟩,
  ⟨[(10, 27), (13, 166), (9, 0)], 28403, ⟨⟨14282, []⟩, ⟨14121, [14136, 14280]⟩, -14119⟩⟩,
  ⟨[(14, 27), (13, 166), (5, 0)], 28736, ⟨⟨14451, []⟩, ⟨14284, [14290, 14306, 14450]⟩, -14290⟩⟩,
  ⟨[(26, 25), (6, 0)], 28893, ⟨⟨14451, []⟩, ⟨14442, [14444, 14450]⟩, -14444⟩⟩,
  ⟨[(11, 165), (3, 32), (13, 165), (4, 32), (1, 0)], 29575, ⟨⟨14793, []⟩, ⟨14781, [14782, 14783, 14792]⟩, -14782⟩⟩,
  ⟨[(13, 170), (19, 0)], 29777, ⟨⟨14966, []⟩, ⟨14811, [14820, 14964]⟩, -14810⟩⟩,
  ⟨[(9, 26), (17, 168), (6, 0)], 30107, ⟨⟨14966, [14967, 14968, 14969, 15138]⟩, ⟨15139, []⟩, 14967⟩⟩,
  ⟨[(2, 165), (6, 169), (9, 165), (6, 170), (9, 0)], 30808, ⟨⟨15320, [15488]⟩, ⟨15489, []⟩, 15316⟩⟩,
  ⟨[(1, 165), (6, 171), (10, 31), (15, 0)], 31331, ⟨⟨15668, []⟩, ⟨15665, []⟩, 15667⟩⟩,
  ⟨[(2, 171), (13, 165), (6, 173), (11, 0)], 31872, ⟨⟨16022, []⟩, ⟨15848, [15849, 15850, 15851, 16020]⟩, -15849⟩⟩,
  ⟨[(2, 165), (6, 173), (15, 165), (6, 175), (3, 0)], 32582, ⟨⟨16382, []⟩, ⟨16201, [16380]⟩, -16380⟩⟩,
  ⟨[(12, 165), (6, 175), (14, 0)], 32954, ⟨⟨16563, []⟩, ⟨16391, [16393, 16562]⟩, -16390⟩⟩,
  ⟨[(2, 31), (17, 177), (13, 0)], 33318, ⟨⟨16573, [16576, 16745]⟩, ⟨16745, []⟩, 16571⟩⟩,
  ⟨[(4, 165), (6, 178), (18, 165), (4, 0)], 33858, ⟨⟨16929, []⟩, ⟨16931, []⟩, -16930⟩⟩,
  ⟨[(2, 179), (18, 31), (12, 0)], 34224, ⟨⟨17112, [17113]⟩, ⟨17113, []⟩, 17110⟩⟩,
  ⟨[(5, 183), (16, 31), (11, 0)], 34594, ⟨⟨17295, [17297, 17298]⟩, ⟨17299, []⟩, 17297⟩⟩,
  ⟨[(6, 181), (20, 31), (6, 0)], 34962, ⟨⟨17486, []⟩, ⟨17476, [17478, 17484]⟩, -17478⟩⟩,
  ⟨[(11, 182), (20, 32), (1, 0)], 35336, ⟨⟨17664, [17672]⟩, ⟨17673, []⟩, 17661⟩⟩,
  ⟨[(12, 186), (19, 31), (1, 0)], 35709, ⟨⟨17848, [17850, 17861]⟩, ⟨17861, []⟩, 17850⟩⟩,
  ⟨[(16, 183), (16, 0)], 35924, ⟨⟨18051, []⟩, ⟨17871, [17872, 17873, 17881, 18050]⟩, -17872⟩⟩,
  ⟨[(7, 32), (13, 188), (12, 0)], 36304, ⟨⟨18242, []⟩, ⟨18061, [18063, 18071, 18240]⟩, -18063⟩⟩,
  ⟨[(8, 32), (13, 188), (11, 0)], 36684, ⟨⟨18433, []⟩, ⟨18251, [18263, 18432]⟩, -18250⟩⟩,
  ⟨[(12, 31), (17, 187), (3, 0)], 37058, ⟨⟨18433, [18456, 18625]⟩, ⟨18625, []⟩, 18456⟩⟩,
  ⟨[(22, 32), (10, 0)], 37250, ⟨⟨18624, [18625, 18626, 18627]⟩, ⟨18625, []⟩, 18627⟩⟩,
  ⟨[(3, 191), (23, 32), (6, 0)], 37633, ⟨⟨18815, [18818]⟩, ⟨18819, []⟩, 18812⟩⟩
] 16262 baseState16262 = some (37633, baseState37633) := by
  decide +kernel

private def baseState62504 : Walk := ⟨⟨31255, []⟩, ⟨31251, []⟩, 31252⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck62504 : Mode.Checkpoint.run [
  ⟨[(7, 192), (25, 0)], 37857, ⟨⟨18842, [18844, 18845, 18849, 19013]⟩, ⟨19013, []⟩, 18845⟩⟩,
  ⟨[(5, 30), (17, 189), (10, 0)], 38228, ⟨⟨19209, []⟩, ⟨19018, [19019, 19039, 19208]⟩, -19019⟩⟩,
  ⟨[(32, 0)], 38260, ⟨⟨19209, []⟩, ⟨19051, [19052, 19208]⟩, -19050⟩⟩,
  ⟨[(1, 29), (15, 36), (14, 193), (2, 0)], 38810, ⟨⟨19406, []⟩, ⟨19406, []⟩, -19404⟩⟩,
  ⟨[(3, 37), (29, 0)], 39027, ⟨⟨19423, [19424, 19425, 19432, 19601]⟩, ⟨19601, [19603]⟩, 19424⟩⟩,
  ⟨[(20, 29), (12, 0)], 39204, ⟨⟨19602, [19603]⟩, ⟨19602, [19603]⟩, -19601⟩⟩,
  ⟨[(5, 37), (12, 37), (14, 195), (1, 0)], 39801, ⟨⟨20000, []⟩, ⟨19803, []⟩, 19999⟩⟩,
  ⟨[(3, 37), (16, 37), (13, 0)], 40203, ⟨⟨20201, [20202]⟩, ⟨20001, [20003, 20199]⟩, -20003⟩⟩,
  ⟨[(0, 37), (17, 37), (15, 0)], 40605, ⟨⟨20403, []⟩, ⟨20201, [20203, 20207, 20403]⟩, -20203⟩⟩,
  ⟨[(13, 35), (15, 38), (4, 0)], 41002, ⟨⟨20406, []⟩, ⟨20597, [20598]⟩, -20598⟩⟩,
  ⟨[(9, 37), (17, 38), (6, 0)], 41409, ⟨⟨20606, []⟩, ⟨20804, [20806]⟩, -20806⟩⟩,
  ⟨[(13, 37), (13, 200), (6, 0)], 41826, ⟨⟨20810, [20811, 20812, 20813, 20817, 21013]⟩, ⟨21013, []⟩, 20811⟩⟩,
  ⟨[(4, 37), (15, 38), (13, 0)], 42233, ⟨⟨21014, [21021, 21217]⟩, ⟨21218, [21219]⟩, 21021⟩⟩,
  ⟨[(7, 37), (16, 38), (9, 0)], 42640, ⟨⟨21220, []⟩, ⟨21420, [21421, 21422]⟩, -21421⟩⟩,
  ⟨[(16, 192), (5, 38), (11, 0)], 43054, ⟨⟨21630, [21631]⟩, ⟨21425, []⟩, 21631⟩⟩,
  ⟨[(13, 37), (16, 39), (3, 0)], 43466, ⟨⟨21835, []⟩, ⟨21633, []⟩, 21832⟩⟩,
  ⟨[(21, 37), (11, 0)], 43683, ⟨⟨21843, []⟩, ⟨21842, []⟩, 21842⟩⟩,
  ⟨[(2, 204), (16, 37), (14, 0)], 44104, ⟨⟨22053, [22054, 22055]⟩, ⟨22051, []⟩, 22054⟩⟩,
  ⟨[(1, 39), (25, 37), (6, 0)], 44516, ⟨⟨22261, [22262]⟩, ⟨22254, [22256, 22259]⟩, -22256⟩⟩,
  ⟨[(10, 39), (22, 0)], 44743, ⟨⟨22473, []⟩, ⟨22267, [22268, 22269, 22270, 22277, 22473]⟩, -22270⟩⟩,
  ⟨[(7, 37), (15, 39), (10, 0)], 45155, ⟨⟨22683, []⟩, ⟨22474, []⟩, 22680⟩⟩,
  ⟨[(20, 37), (12, 0)], 45372, ⟨⟨22687, []⟩, ⟨22687, []⟩, 22686⟩⟩,
  ⟨[(1, 209), (19, 37), (12, 0)], 45798, ⟨⟨22899, []⟩, ⟨22901, []⟩, -22900⟩⟩,
  ⟨[(2, 209), (22, 192), (6, 210), (2, 0)], 46441, ⟨⟨23114, []⟩, ⟨23329, []⟩, -23328⟩⟩,
  ⟨[(21, 192), (6, 211), (5, 0)], 46876, ⟨⟨23330, [23333, 23349, 23545]⟩, ⟨23545, []⟩, 23329⟩⟩,
  ⟨[(17, 37), (15, 0)], 47093, ⟨⟨23550, []⟩, ⟨23545, []⟩, 23549⟩⟩,
  ⟨[(0, 211), (25, 37), (7, 0)], 47521, ⟨⟨23763, []⟩, ⟨23757, [23758, 23759, 23762]⟩, -23758⟩⟩,
  ⟨[(8, 41), (24, 0)], 47758, ⟨⟨23980, [23982]⟩, ⟨23776, [23777, 23783, 23979]⟩, -23777⟩⟩,
  ⟨[(5, 37), (17, 215), (10, 0)], 48190, ⟨⟨23989, [24004, 24200]⟩, ⟨24201, []⟩, 23985⟩⟩,
  ⟨[(15, 37), (15, 41), (2, 0)], 48612, ⟨⟨24413, []⟩, ⟨24201, []⟩, 24411⟩⟩,
  ⟨[(32, 0)], 48644, ⟨⟨24421, [24422]⟩, ⟨24221, [24223, 24228, 24419]⟩, -24228⟩⟩,
  ⟨[(6, 36), (16, 41), (10, 0)], 49061, ⟨⟨24641, []⟩, ⟨24422, []⟩, 24638⟩⟩,
  ⟨[(5, 22), (2, 37), (13, 218), (12, 0)], 49518, ⟨⟨24866, []⟩, ⟨24649, [24650, 24651, 24652, 24668, 24864]⟩, -24650⟩⟩,
  ⟨[(16, 37), (15, 42), (1, 0)], 49945, ⟨⟨24866, []⟩, ⟨25080, [25081]⟩, -25081⟩⟩,
  ⟨[(10, 22), (2, 37), (17, 42), (3, 0)], 50394, ⟨⟨25305, [25307]⟩, ⟨25090, []⟩, 25307⟩⟩,
  ⟨[(11, 22), (2, 37), (16, 42), (3, 0)], 50843, ⟨⟨25530, [25532]⟩, ⟨25314, []⟩, 25532⟩⟩,
  ⟨[(32, 0)], 50875, ⟨⟨25538, [25539]⟩, ⟨25334, [25335, 25336, 25341, 25537]⟩, -25335⟩⟩,
  ⟨[(10, 36), (16, 42), (6, 0)], 51297, ⟨⟨25758, [25759]⟩, ⟨25540, []⟩, 25759⟩⟩,
  ⟨[(8, 43), (14, 42), (10, 0)], 51754, ⟨⟨25990, []⟩, ⟨25765, [25766]⟩, 25988⟩⟩,
  ⟨[(6, 42), (19, 223), (7, 0)], 52219, ⟨⟨25993, [25994, 25995, 25996, 25997, 25998, 25999, 26221]⟩, ⟨26221, []⟩, 25997⟩⟩,
  ⟨[(2, 42), (14, 227), (4, 222), (6, 225), (6, 0)], 53135, ⟨⟨26453, [26455, 26456, 26681]⟩, ⟨26681, []⟩, 26455⟩⟩,
  ⟨[(3, 221), (6, 226), (10, 221), (6, 227), (7, 0)], 54062, ⟨⟨26917, [26920, 27145]⟩, ⟨27145, []⟩, 26913⟩⟩,
  ⟨[(3, 43), (13, 44), (16, 0)], 54529, ⟨⟨27379, [27380]⟩, ⟨27149, [27151, 27376]⟩, -27151⟩⟩,
  ⟨[(0, 43), (19, 44), (13, 0)], 54996, ⟨⟨27379, [27380, 27381, 27382, 27385, 27386, 27611]⟩, ⟨27612, [27614]⟩, 27385⟩⟩,
  ⟨[(4, 43), (16, 44), (12, 0)], 55463, ⟨⟨27847, [27849]⟩, ⟨27615, [27622, 27847]⟩, -27612⟩⟩,
  ⟨[(6, 43), (17, 232), (9, 0)], 55942, ⟨⟨28086, []⟩, ⟨27856, [27859, 28084]⟩, -27853⟩⟩,
  ⟨[(11, 41), (15, 234), (6, 0)], 56413, ⟨⟨28323, []⟩, ⟨28090, [28097, 28322]⟩, -28089⟩⟩,
  ⟨[(7, 43), (13, 46), (12, 0)], 56890, ⟨⟨28327, [28330, 28334, 28559]⟩, ⟨28561, [28562]⟩, 28330⟩⟩,
  ⟨[(6, 43), (22, 44), (4, 0)], 57357, ⟨⟨28563, [28564]⟩, ⟨28794, [28795]⟩, -28795⟩⟩,
  ⟨[(21, 221), (5, 45), (6, 0)], 57835, ⟨⟨29035, [29036]⟩, ⟨28801, []⟩, 29036⟩⟩,
  ⟨[(23, 43), (9, 0)], 58082, ⟨⟨29042, [29043, 29044]⟩, ⟨29039, [29041]⟩, 29043⟩⟩,
  ⟨[(3, 46), (26, 42), (3, 0)], 58554, ⟨⟨29273, [29284]⟩, ⟨29282, []⟩, 29270⟩⟩,
  ⟨[(15, 46), (17, 0)], 58816, ⟨⟨29288, [29289, 29292, 29298, 29523]⟩, ⟨29525, [29526]⟩, 29292⟩⟩,
  ⟨[(8, 43), (17, 45), (7, 0)], 59288, ⟨⟨29764, []⟩, ⟨29525, [29526]⟩, 29762⟩⟩,
  ⟨[(30, 42), (2, 0)], 59530, ⟨⟨29769, []⟩, ⟨29760, [29761, 29762, 29769]⟩, -29761⟩⟩,
  ⟨[(11, 46), (21, 0)], 59792, ⟨⟨30014, []⟩, ⟨29778, [29788, 30013]⟩, -29776⟩⟩,
  ⟨[(9, 43), (13, 47), (10, 0)], 60274, ⟨⟨30017, []⟩, ⟨30259, []⟩, -30257⟩⟩,
  ⟨[(18, 43), (13, 47), (1, 0)], 60756, ⟨⟨30495, [30497]⟩, ⟨30262, []⟩, 30497⟩⟩,
  ⟨[(30, 43), (2, 0)], 61003, ⟨⟨30505, []⟩, ⟨30497, [30498, 30499, 30506]⟩, -30498⟩⟩,
  ⟨[(11, 46), (21, 0)], 61265, ⟨⟨30753, [30754]⟩, ⟨30507, [30509, 30510, 30511, 30514, 30525, 30750]⟩, -30511⟩⟩,
  ⟨[(13, 43), (18, 46), (1, 0)], 61742, ⟨⟨30753, [30754]⟩, ⟨30989, [30990]⟩, -30990⟩⟩,
  ⟨[(32, 0)], 61774, ⟨⟨30773, [30777, 31002]⟩, ⟨31001, []⟩, 30770⟩⟩,
  ⟨[(9, 42), (13, 47), (10, 0)], 62251, ⟨⟨31001, [31002]⟩, ⟨31251, []⟩, -31249⟩⟩,
  ⟨[(27, 221), (5, 0)], 62504, ⟨⟨31255, []⟩, ⟨31251, []⟩, 31252⟩⟩
] 37633 baseState37633 = some (62504, baseState62504) := by
  decide +kernel

private def baseState94857 : Walk := ⟨⟨47424, [47425, 47432]⟩, ⟨47433, []⟩, 47425⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck94857 : Mode.Checkpoint.run [
  ⟨[(0, 47), (15, 22), (2, 43), (13, 47), (2, 0)], 63243, ⟨⟨31742, [31743, 31744]⟩, ⟨31500, [31501]⟩, 31743⟩⟩,
  ⟨[(32, 0)], 63275, ⟨⟨31752, [31754]⟩, ⟨31522, [31525, 31750]⟩, -31520⟩⟩,
  ⟨[(4, 221), (9, 48), (19, 0)], 63768, ⟨⟨32005, [32006]⟩, ⟨31759, [31760, 31761, 31762, 31778, 32003]⟩, -31760⟩⟩,
  ⟨[(16, 43), (16, 0)], 64015, ⟨⟨32010, []⟩, ⟨32005, [32006, 32008]⟩, -32006⟩⟩,
  ⟨[(10, 46), (22, 0)], 64277, ⟨⟨32015, [32016, 32017, 32018, 32019, 32032, 32257]⟩, ⟨32257, [32259]⟩, 32019⟩⟩,
  ⟨[(18, 42), (14, 0)], 64519, ⟨⟨32256, [32257, 32258, 32259, 32260, 32262]⟩, ⟨32260, []⟩, 32260⟩⟩,
  ⟨[(2, 251), (30, 0)], 64802, ⟨⟨32286, [32288, 32289, 32290, 32293, 32513]⟩, ⟨32513, []⟩, 32290⟩⟩,
  ⟨[(4, 42), (13, 49), (15, 0)], 65289, ⟨⟨32769, []⟩, ⟨32520, [32544, 32769]⟩, -32517⟩⟩,
  ⟨[(29, 42), (3, 0)], 65531, ⟨⟨32769, []⟩, ⟨32763, [32769]⟩, -32760⟩⟩,
  ⟨[(10, 48), (22, 0)], 65803, ⟨⟨33024, [33026]⟩, ⟨32778, [32798, 33023]⟩, -32774⟩⟩,
  ⟨[(20, 43), (12, 0)], 66050, ⟨⟨33027, []⟩, ⟨33022, [33023, 33024, 33028]⟩, 33024⟩⟩,
  ⟨[(4, 253), (28, 0)], 66335, ⟨⟨33283, []⟩, ⟨33052, [33057, 33282]⟩, -33051⟩⟩,
  ⟨[(5, 43), (13, 50), (14, 0)], 66832, ⟨⟨33290, [33314, 33539]⟩, ⟨33541, [33542]⟩, 33287⟩⟩,
  ⟨[(29, 42), (3, 0)], 67074, ⟨⟨33533, [33539]⟩, ⟨33541, [33542]⟩, 33530⟩⟩,
  ⟨[(19, 48), (13, 0)], 67346, ⟨⟨33543, [33544, 33545, 33546, 33801]⟩, ⟨33801, []⟩, 33546⟩⟩,
  ⟨[(7, 47), (16, 255), (8, 252), (1, 0)], 68120, ⟨⟨34062, []⟩, ⟨34059, [34060]⟩, -34058⟩⟩,
  ⟨[(5, 255), (10, 252), (6, 257), (10, 252), (1, 0)], 69168, ⟨⟨34586, []⟩, ⟨34583, [34584]⟩, -34582⟩⟩,
  ⟨[(5, 257), (11, 49), (15, 50), (1, 0)], 69952, ⟨⟨35104, [35105]⟩, ⟨34849, []⟩, 35105⟩⟩,
  ⟨[(20, 49), (12, 0)], 70229, ⟨⟨35114, []⟩, ⟨35117, []⟩, -35115⟩⟩,
  ⟨[(0, 50), (20, 49), (12, 0)], 70756, ⟨⟨35378, [35379]⟩, ⟨35378, [35379]⟩, -35377⟩⟩,
  ⟨[(5, 50), (25, 252), (2, 0)], 71290, ⟨⟨35646, []⟩, ⟨35645, [35646]⟩, 35645⟩⟩,
  ⟨[(4, 261), (22, 47), (6, 0)], 71818, ⟨⟨35913, []⟩, ⟨35905, [35907, 35912]⟩, -35907⟩⟩,
  ⟨[(11, 262), (21, 0)], 72112, ⟨⟨36182, []⟩, ⟨35930, [35932, 36180]⟩, -35929⟩⟩,
  ⟨[(2, 47), (17, 262), (13, 0)], 72641, ⟨⟨36451, []⟩, ⟨36189, [36190, 36194, 36450]⟩, -36190⟩⟩,
  ⟨[(5, 252), (6, 265), (18, 252), (3, 0)], 73442, ⟨⟨36723, []⟩, ⟨36721, []⟩, 36722⟩⟩,
  ⟨[(3, 265), (19, 49), (10, 0)], 73984, ⟨⟨36993, []⟩, ⟨36993, []⟩, -36989⟩⟩,
  ⟨[(4, 267), (19, 49), (9, 0)], 74528, ⟨⟨37263, [37264, 37265]⟩, ⟨37265, []⟩, 37264⟩⟩,
  ⟨[(6, 52), (25, 49), (1, 0)], 75065, ⟨⟨37527, [37528, 37537]⟩, ⟨37537, [37539]⟩, 37528⟩⟩,
  ⟨[(15, 270), (17, 0)], 75367, ⟨⟨37814, []⟩, ⟨37553, [37556, 37812]⟩, -37552⟩⟩,
  ⟨[(3, 49), (15, 52), (14, 0)], 75904, ⟨⟨37814, [37815, 37831, 38087]⟩, ⟨38088, [38089]⟩, 37815⟩⟩,
  ⟨[(15, 49), (16, 52), (1, 0)], 76441, ⟨⟨38089, []⟩, ⟨38353, [38354]⟩, -38354⟩⟩,
  ⟨[(32, 0)], 76473, ⟨⟨38108, [38110, 38366]⟩, ⟨38365, []⟩, 38107⟩⟩,
  ⟨[(2, 49), (13, 273), (17, 0)], 77023, ⟨⟨38380, [38386, 38642]⟩, ⟨38643, []⟩, 38379⟩⟩,
  ⟨[(6, 49), (15, 53), (11, 0)], 77565, ⟨⟨38920, [38922]⟩, ⟨38643, [38647, 38663, 38919]⟩, -38647⟩⟩,
  ⟨[(18, 49), (14, 0)], 77842, ⟨⟨38923, []⟩, ⟨38921, []⟩, 38920⟩⟩,
  ⟨[(3, 275), (25, 49), (4, 0)], 78394, ⟨⟨39193, [39194, 39200]⟩, ⟨39201, []⟩, 39194⟩⟩,
  ⟨[(11, 53), (21, 0)], 78691, ⟨⟨39481, [39482]⟩, ⟨39206, [39207, 39208, 39209, 39223, 39479]⟩, -39209⟩⟩,
  ⟨[(19, 48), (13, 0)], 78963, ⟨⟨39483, []⟩, ⟨39482, []⟩, 39481⟩⟩,
  ⟨[(3, 53), (15, 22), (2, 49), (12, 0)], 79527, ⟨⟨39765, []⟩, ⟨39764, []⟩, 39764⟩⟩,
  ⟨[(1, 278), (28, 49), (3, 0)], 80082, ⟨⟨40046, []⟩, ⟨40037, [40044]⟩, -40034⟩⟩,
  ⟨[(12, 54), (11, 22), (2, 49), (7, 0)], 80651, ⟨⟨40322, [40323, 40324, 40327]⟩, ⟨40327, [40329]⟩, 40323⟩⟩,
  ⟨[(10, 54), (14, 22), (2, 49), (6, 0)], 81220, ⟨⟨40613, [40614]⟩, ⟨40606, [40608, 40611]⟩, -40608⟩⟩,
  ⟨[(10, 54), (22, 0)], 81522, ⟨⟨40898, [40899]⟩, ⟨40622, [40623, 40641, 40897]⟩, -40623⟩⟩,
  ⟨[(23, 48), (9, 0)], 81794, ⟨⟨40898, [40899]⟩, ⟨40895, [40896, 40897]⟩, -40896⟩⟩,
  ⟨[(7, 54), (21, 21), (2, 49), (2, 0)], 82362, ⟨⟨41185, []⟩, ⟨41176, [41177, 41178, 41186]⟩, -41177⟩⟩,
  ⟨[(11, 283), (21, 0)], 82677, ⟨⟨41473, []⟩, ⟨41202, [41203, 41204, 41216, 41472]⟩, -41203⟩⟩,
  ⟨[(25, 46), (7, 0)], 82939, ⟨⟨41473, []⟩, ⟨41465, [41466, 41467, 41472]⟩, -41466⟩⟩,
  ⟨[(10, 282), (22, 0)], 83253, ⟨⟨41762, []⟩, ⟨41491, [41504, 41760]⟩, -41488⟩⟩,
  ⟨[(21, 47), (11, 0)], 83520, ⟨⟨41762, [41765]⟩, ⟨41758, [41760]⟩, 41765⟩⟩,
  ⟨[(6, 282), (4, 286), (6, 285), (4, 286), (6, 285), (4, 56), (2, 0)], 85256, ⟨⟨42633, []⟩, ⟨42624, [42632]⟩, -42621⟩⟩,
  ⟨[(12, 290), (20, 0)], 85578, ⟨⟨42926, []⟩, ⟨42652, [42668, 42924]⟩, -42649⟩⟩,
  ⟨[(29, 46), (3, 0)], 85840, ⟨⟨42926, []⟩, ⟨42915, [42924]⟩, -42912⟩⟩,
  ⟨[(14, 286), (8, 55), (10, 0)], 86433, ⟨⟨43219, []⟩, ⟨43215, [43218]⟩, -43213⟩⟩,
  ⟨[(7, 289), (9, 285), (6, 290), (10, 0)], 87329, ⟨⟨43521, [43808]⟩, ⟨43809, []⟩, 43520⟩⟩,
  ⟨[(0, 285), (6, 291), (10, 55), (16, 0)], 88212, ⟨⟨44109, []⟩, ⟨44105, []⟩, 44108⟩⟩,
  ⟨[(1, 291), (13, 285), (6, 293), (12, 0)], 89113, ⟨⟨44702, []⟩, ⟨44412, [44700]⟩, -44408⟩⟩,
  ⟨[(1, 285), (6, 293), (15, 285), (6, 295), (4, 0)], 90303, ⟨⟨45302, []⟩, ⟨45001, [45011, 45300]⟩, -45011⟩⟩,
  ⟨[(11, 285), (6, 295), (15, 0)], 90915, ⟨⟨45603, []⟩, ⟨45312, [45313, 45602]⟩, -45311⟩⟩,
  ⟨[(1, 55), (17, 297), (14, 0)], 91519, ⟨⟨45613, [45615, 45616, 45905]⟩, ⟨45905, []⟩, 45615⟩⟩,
  ⟨[(3, 285), (6, 298), (18, 285), (5, 0)], 92419, ⟨⟨46209, []⟩, ⟨46212, []⟩, -46211⟩⟩,
  ⟨[(1, 299), (18, 55), (13, 0)], 93025, ⟨⟨46512, [46513, 46514]⟩, ⟨46513, []⟩, 46514⟩⟩,
  ⟨[(4, 303), (16, 55), (12, 0)], 93635, ⟨⟨46815, [46816, 46817, 46818]⟩, ⟨46819, []⟩, 46816⟩⟩,
  ⟨[(5, 301), (20, 55), (7, 0)], 94243, ⟨⟨47126, []⟩, ⟨47116, [47117, 47118, 47124]⟩, -47117⟩⟩,
  ⟨[(10, 302), (20, 56), (2, 0)], 94857, ⟨⟨47424, [47425, 47432]⟩, ⟨47433, []⟩, 47425⟩⟩
] 62504 baseState62504 = some (94857, baseState94857) := by
  decide +kernel

private def baseState127088 : Walk := ⟨⟨63370, []⟩, ⟨63720, []⟩, -63718⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck127088 : Mode.Checkpoint.run [
  ⟨[(11, 306), (19, 55), (2, 0)], 95470, ⟨⟨47728, [47729, 47730, 47741]⟩, ⟨47741, []⟩, 47729⟩⟩,
  ⟨[(15, 303), (17, 0)], 95805, ⟨⟨48051, []⟩, ⟨47754, [47761, 48050]⟩, -47751⟩⟩,
  ⟨[(6, 56), (13, 308), (13, 0)], 96425, ⟨⟨48362, []⟩, ⟨48061, [48062, 48063, 48071, 48360]⟩, -48062⟩⟩,
  ⟨[(7, 56), (13, 308), (12, 0)], 97045, ⟨⟨48673, []⟩, ⟨48372, [48383, 48672]⟩, -48371⟩⟩,
  ⟨[(11, 55), (17, 307), (4, 0)], 97659, ⟨⟨48673, [48680, 48696, 48985]⟩, ⟨48985, []⟩, 48680⟩⟩,
  ⟨[(21, 56), (11, 0)], 97971, ⟨⟨48984, [48985, 48986, 48987, 48988]⟩, ⟨48985, []⟩, 48988⟩⟩,
  ⟨[(2, 311), (23, 56), (7, 0)], 98594, ⟨⟨49295, [49296, 49298]⟩, ⟨49299, []⟩, 49296⟩⟩,
  ⟨[(6, 312), (26, 0)], 98938, ⟨⟨49322, [49324, 49325, 49326, 49329, 49613]⟩, ⟨49613, []⟩, 49326⟩⟩,
  ⟨[(4, 54), (17, 309), (11, 0)], 99549, ⟨⟨49929, []⟩, ⟨49620, [49639, 49928]⟩, -49618⟩⟩,
  ⟨[(32, 0)], 99581, ⟨⟨49929, []⟩, ⟨49653, [49928]⟩, -49651⟩⟩,
  ⟨[(0, 53), (15, 60), (17, 0)], 100178, ⟨⟨50246, []⟩, ⟨49932, [49956, 50245]⟩, -49929⟩⟩,
  ⟨[(29, 54), (3, 0)], 100480, ⟨⟨50246, []⟩, ⟨50235, [50245]⟩, -50232⟩⟩,
  ⟨[(13, 312), (19, 0)], 100824, ⟨⟨50261, [50273, 50562]⟩, ⟨50563, []⟩, 50259⟩⟩,
  ⟨[(17, 54), (15, 0)], 101126, ⟨⟨50565, []⟩, ⟨50563, []⟩, 50564⟩⟩,
  ⟨[(2, 313), (9, 21), (2, 55), (17, 314), (2, 0)], 102081, ⟨⟨50882, []⟩, ⟨51201, []⟩, -51200⟩⟩,
  ⟨[(32, 0)], 102113, ⟨⟨50910, [50911, 50912, 50916, 51200]⟩, ⟨51201, []⟩, 50912⟩⟩,
  ⟨[(12, 53), (15, 61), (5, 0)], 102715, ⟨⟨51516, []⟩, ⟨51201, []⟩, 51513⟩⟩,
  ⟨[(32, 0)], 102747, ⟨⟨51521, [51522]⟩, ⟨51224, [51225, 51230, 51519]⟩, -51225⟩⟩,
  ⟨[(18, 53), (14, 0)], 103044, ⟨⟨51523, [51525]⟩, ⟨51522, []⟩, 51525⟩⟩,
  ⟨[(2, 61), (30, 0)], 103381, ⟨⟨51843, []⟩, ⟨51538, [51554, 51843]⟩, -51535⟩⟩,
  ⟨[(29, 53), (3, 0)], 103678, ⟨⟨51843, []⟩, ⟨51836, [51843]⟩, -51833⟩⟩,
  ⟨[(10, 318), (22, 0)], 104028, ⟨⟨52166, []⟩, ⟨51862, [51875, 52164]⟩, -51859⟩⟩,
  ⟨[(21, 54), (11, 0)], 104330, ⟨⟨52166, []⟩, ⟨52165, [52166]⟩, -52166⟩⟩,
  ⟨[(4, 62), (28, 0)], 104672, ⟨⟨52184, [52198, 52487]⟩, ⟨52487, [52489]⟩, 52182⟩⟩,
  ⟨[(27, 53), (5, 0)], 104969, ⟨⟨52482, [52487]⟩, ⟨52487, [52489]⟩, 52480⟩⟩,
  ⟨[(12, 62), (20, 0)], 105311, ⟨⟨52813, [52814]⟩, ⟨52496, [52497, 52522, 52811]⟩, -52495⟩⟩,
  ⟨[(32, 0)], 105343, ⟨⟨52813, [52814]⟩, ⟨52528, [52530, 52535, 52811]⟩, -52535⟩⟩,
  ⟨[(6, 53), (16, 62), (10, 0)], 105950, ⟨⟨53138, []⟩, ⟨52814, []⟩, 53135⟩⟩,
  ⟨[(32, 0)], 105982, ⟨⟨53138, [53139]⟩, ⟨52842, [52843, 52848, 53137]⟩, -52843⟩⟩,
  ⟨[(18, 53), (14, 0)], 106279, ⟨⟨53140, [53142]⟩, ⟨53140, []⟩, 53142⟩⟩,
  ⟨[(2, 62), (14, 63), (14, 62), (2, 0)], 107246, ⟨⟨53782, []⟩, ⟨53465, [53466]⟩, 53780⟩⟩,
  ⟨[(14, 5), (18, 0)], 107303, ⟨⟨53792, [53794]⟩, ⟨53507, [53509, 53510, 53511, 53514, 53790]⟩, -53511⟩⟩,
  ⟨[(4, 53), (16, 63), (12, 0)], 107915, ⟨⟨54122, []⟩, ⟨53793, [53797, 54121]⟩, -53797⟩⟩,
  ⟨[(4, 62), (16, 324), (8, 62), (4, 0)], 108891, ⟨⟨54440, [54441, 54450]⟩, ⟨54451, []⟩, 54441⟩⟩,
  ⟨[(13, 325), (10, 320), (6, 325), (3, 0)], 109893, ⟨⟨55113, []⟩, ⟨54781, [55112]⟩, -55112⟩⟩,
  ⟨[(8, 62), (17, 327), (7, 0)], 110562, ⟨⟨55116, [55117, 55121, 55445]⟩, ⟨55445, []⟩, 55115⟩⟩,
  ⟨[(5, 320), (6, 328), (13, 320), (6, 329), (2, 0)], 111891, ⟨⟨55779, [56113]⟩, ⟨56113, []⟩, 56113⟩⟩,
  ⟨[(12, 320), (6, 330), (14, 0)], 112573, ⟨⟨56125, [56448]⟩, ⟨56449, []⟩, 56121⟩⟩,
  ⟨[(1, 320), (6, 331), (15, 62), (10, 0)], 113566, ⟨⟨56782, [56785]⟩, ⟨56785, []⟩, 56780⟩⟩,
  ⟨[(7, 331), (18, 320), (6, 333), (1, 0)], 114582, ⟨⟨57461, []⟩, ⟨57123, []⟩, 57460⟩⟩,
  ⟨[(17, 320), (6, 333), (9, 0)], 115267, ⟨⟨57801, []⟩, ⟨57464, [57465, 57467, 57476, 57800]⟩, -57465⟩⟩,
  ⟨[(10, 62), (17, 338), (5, 0)], 115947, ⟨⟨58142, []⟩, ⟨57804, [57807, 57816, 58140]⟩, -57807⟩⟩,
  ⟨[(11, 62), (17, 336), (4, 0)], 116625, ⟨⟨58142, [58158, 58482]⟩, ⟨58483, []⟩, 58158⟩⟩,
  ⟨[(16, 62), (16, 0)], 116967, ⟨⟨58486, []⟩, ⟨58483, []⟩, 58485⟩⟩,
  ⟨[(1, 337), (20, 63), (11, 0)], 117651, ⟨⟨58826, []⟩, ⟨58823, [58824, 58825, 58826, 58827]⟩, -58827⟩⟩,
  ⟨[(2, 340), (20, 62), (10, 0)], 118333, ⟨⟨59169, []⟩, ⟨59165, [59168]⟩, -59163⟩⟩,
  ⟨[(7, 339), (22, 63), (3, 0)], 119019, ⟨⟨59507, [59513]⟩, ⟨59513, []⟩, 59505⟩⟩,
  ⟨[(10, 343), (20, 63), (2, 0)], 119709, ⟨⟨59850, [59851, 59858]⟩, ⟨59859, []⟩, 59851⟩⟩,
  ⟨[(11, 344), (21, 0)], 120085, ⟨⟨59880, [59881, 60205]⟩, ⟨60205, []⟩, 59879⟩⟩,
  ⟨[(1, 62), (17, 341), (14, 0)], 120768, ⟨⟨60553, []⟩, ⟨60213, [60214, 60215, 60228, 60552]⟩, -60214⟩⟩,
  ⟨[(12, 63), (13, 346), (7, 0)], 121461, ⟨⟨60902, []⟩, ⟨60558, [60560, 60576, 60900]⟩, -60557⟩⟩,
  ⟨[(16, 63), (13, 346), (3, 0)], 122154, ⟨⟨61251, []⟩, ⟨60904, [61250]⟩, -61250⟩⟩,
  ⟨[(28, 61), (4, 0)], 122491, ⟨⟨61251, []⟩, ⟨61240, [61241, 61250]⟩, -61241⟩⟩,
  ⟨[(13, 345), (19, 0)], 122868, ⟨⟨61266, [61267, 61277, 61601]⟩, ⟨61601, []⟩, 61267⟩⟩,
  ⟨[(23, 60), (9, 0)], 123200, ⟨⟨61599, [61600, 61601]⟩, ⟨61601, []⟩, 61600⟩⟩,
  ⟨[(6, 67), (26, 0)], 123567, ⟨⟨61612, [61613, 61614, 61629, 61953]⟩, ⟨61953, []⟩, 61613⟩⟩,
  ⟨[(20, 61), (12, 0)], 123904, ⟨⟨61950, [61951, 61952, 61953]⟩, ⟨61953, []⟩, 61951⟩⟩,
  ⟨[(4, 347), (28, 0)], 124283, ⟨⟨62306, []⟩, ⟨61976, [61977, 61980, 62304]⟩, -61977⟩⟩,
  ⟨[(8, 61), (17, 348), (7, 0)], 124968, ⟨⟨62306, [62307, 62308, 62309, 62334, 62658]⟩, ⟨62659, []⟩, 62307⟩⟩,
  ⟨[(2, 21), (2, 62), (17, 349), (11, 0)], 125680, ⟨⟨63014, []⟩, ⟨62664, [62665, 62666, 62688, 63012]⟩, -62665⟩⟩,
  ⟨[(32, 0)], 125712, ⟨⟨63014, []⟩, ⟨62695, [62696, 62697, 62698, 62701, 63012]⟩, -62694⟩⟩,
  ⟨[(3, 60), (15, 68), (14, 0)], 126384, ⟨⟨63014, [63018, 63043, 63367]⟩, ⟨63368, [63369]⟩, 63018⟩⟩,
  ⟨[(32, 0)], 126416, ⟨⟨63047, [63048, 63367]⟩, ⟨63368, [63369]⟩, 63042⟩⟩,
  ⟨[(9, 60), (16, 68), (7, 0)], 127088, ⟨⟨63370, []⟩, ⟨63720, []⟩, -63718⟩⟩
] 94857 baseState94857 = some (127088, baseState127088) := by
  decide +kernel

private def baseState167274 : Walk := ⟨⟨83633, [83635, 83639]⟩, ⟨83640, [83642]⟩, 83635⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck167274 : Mode.Checkpoint.run [
  ⟨[(32, 0)], 127120, ⟨⟨63393, [63394, 63395, 63402, 63726]⟩, ⟨63725, []⟩, 63394⟩⟩,
  ⟨[(20, 60), (12, 0)], 127452, ⟨⟨63727, []⟩, ⟨63727, []⟩, -63726⟩⟩,
  ⟨[(1, 353), (31, 0)], 127837, ⟨⟨63752, [63753, 63754, 63758, 64082]⟩, ⟨64083, []⟩, 63753⟩⟩,
  ⟨[(12, 61), (15, 69), (5, 0)], 128519, ⟨⟨64438, []⟩, ⟨64083, []⟩, 64435⟩⟩,
  ⟨[(32, 0)], 128551, ⟨⟨64440, [64442]⟩, ⟨64109, [64110, 64115, 64439]⟩, -64110⟩⟩,
  ⟨[(18, 60), (14, 0)], 128883, ⟨⟨64443, []⟩, ⟨64442, []⟩, -64440⟩⟩,
  ⟨[(3, 69), (29, 0)], 129260, ⟨⟨64459, [64475, 64799]⟩, ⟨64800, [64801]⟩, 64456⟩⟩,
  ⟨[(29, 60), (3, 0)], 129592, ⟨⟨64792, [64799]⟩, ⟨64800, [64801]⟩, 64789⟩⟩,
  ⟨[(13, 69), (19, 0)], 129969, ⟨⟨64807, [64811, 64836, 65160]⟩, ⟨65160, [65161]⟩, 64806⟩⟩,
  ⟨[(32, 0)], 130001, ⟨⟨64840, [64841, 65160]⟩, ⟨65160, [65161]⟩, 64835⟩⟩,
  ⟨[(9, 60), (16, 69), (7, 0)], 130678, ⟨⟨65163, []⟩, ⟨65517, []⟩, -65515⟩⟩,
  ⟨[(7, 357), (7, 357), (18, 0)], 131424, ⟨⟨65538, [65540, 65561, 65885]⟩, ⟨65885, []⟩, 65540⟩⟩,
  ⟨[(23, 320), (6, 358), (3, 0)], 132134, ⟨⟨65886, [66248]⟩, ⟨66249, []⟩, 66248⟩⟩,
  ⟨[(1, 70), (16, 70), (15, 0)], 132866, ⟨⟨66614, []⟩, ⟨66252, [66253, 66614]⟩, -66251⟩⟩,
  ⟨[(1, 70), (12, 70), (13, 70), (6, 0)], 133948, ⟨⟨66969, [66970, 66971, 66977]⟩, ⟨66977, [66979]⟩, 66970⟩⟩,
  ⟨[(12, 362), (8, 357), (6, 361), (6, 0)], 135060, ⟨⟨67713, []⟩, ⟨67345, [67346, 67347, 67351, 67712]⟩, -67346⟩⟩,
  ⟨[(12, 68), (17, 362), (3, 0)], 135794, ⟨⟨68082, []⟩, ⟨67713, [68080]⟩, -68080⟩⟩,
  ⟨[(15, 68), (17, 0)], 136166, ⟨⟨68087, []⟩, ⟨68081, []⟩, 68086⟩⟩,
  ⟨[(0, 362), (13, 357), (6, 365), (13, 0)], 137282, ⟨⟨68822, []⟩, ⟨68461, [68820]⟩, -68460⟩⟩,
  ⟨[(0, 357), (6, 365), (15, 357), (6, 367), (5, 0)], 138760, ⟨⟨69566, []⟩, ⟨69193, [69194, 69203, 69564]⟩, -69194⟩⟩,
  ⟨[(10, 357), (6, 367), (16, 0)], 139516, ⟨⟨69939, []⟩, ⟨69578, [69938]⟩, -69576⟩⟩,
  ⟨[(0, 70), (15, 72), (17, 0)], 140258, ⟨⟨70314, []⟩, ⟨69941, [69942, 69943, 69944, 69953, 70314]⟩, -69942⟩⟩,
  ⟨[(9, 70), (12, 72), (11, 0)], 141000, ⟨⟨70314, []⟩, ⟨70687, [70689]⟩, -70689⟩⟩,
  ⟨[(14, 70), (17, 72), (1, 0)], 141742, ⟨⟨71053, [71054]⟩, ⟨70690, []⟩, 71054⟩⟩,
  ⟨[(28, 70), (4, 0)], 142124, ⟨⟨71065, []⟩, ⟨71058, [71059, 71060, 71066]⟩, -71059⟩⟩,
  ⟨[(11, 72), (21, 0)], 142516, ⟨⟨71442, [71444]⟩, ⟨71073, [71079, 71440]⟩, -71072⟩⟩,
  ⟨[(6, 70), (16, 73), (10, 0)], 143263, ⟨⟨71822, []⟩, ⟨71443, []⟩, 71820⟩⟩,
  ⟨[(18, 70), (14, 0)], 143645, ⟨⟨71822, []⟩, ⟨71825, []⟩, -71824⟩⟩,
  ⟨[(0, 374), (20, 70), (12, 0)], 144401, ⟨⟨72202, []⟩, ⟨72201, []⟩, 72201⟩⟩,
  ⟨[(3, 375), (23, 357), (6, 0)], 145165, ⟨⟨72586, []⟩, ⟨72581, []⟩, 72585⟩⟩,
  ⟨[(0, 375), (23, 70), (9, 0)], 145922, ⟨⟨72963, []⟩, ⟨72959, [72961, 72962]⟩, -72961⟩⟩,
  ⟨[(6, 377), (24, 70), (2, 0)], 146681, ⟨⟨73335, [73336, 73337, 73345]⟩, ⟨73345, []⟩, 73336⟩⟩,
  ⟨[(13, 74), (19, 0)], 147083, ⟨⟨73354, [73355, 73366, 73727]⟩, ⟨73727, [73729]⟩, 73355⟩⟩,
  ⟨[(10, 70), (17, 380), (5, 0)], 147845, ⟨⟨74114, []⟩, ⟨73730, [73735, 73751, 74112]⟩, -73735⟩⟩,
  ⟨[(20, 70), (12, 0)], 148227, ⟨⟨74114, []⟩, ⟨74115, []⟩, -74113⟩⟩,
  ⟨[(3, 74), (29, 0)], 148629, ⟨⟨74129, [74131, 74136, 74497]⟩, ⟨74498, [74499]⟩, 74131⟩⟩,
  ⟨[(11, 69), (16, 74), (5, 0)], 149376, ⟨⟨74500, []⟩, ⟨74878, []⟩, -74875⟩⟩,
  ⟨[(10, 22), (2, 70), (13, 383), (7, 0)], 150163, ⟨⟨74888, [74891, 74895, 74911, 75272]⟩, ⟨75273, []⟩, 74887⟩⟩,
  ⟨[(21, 70), (11, 0)], 150545, ⟨⟨75273, [75274]⟩, ⟨75273, []⟩, 75274⟩⟩,
  ⟨[(4, 75), (11, 22), (2, 70), (15, 0)], 151324, ⟨⟨75663, []⟩, ⟨75662, [75664]⟩, -75664⟩⟩,
  ⟨[(2, 75), (14, 22), (2, 70), (14, 0)], 152103, ⟨⟨76052, []⟩, ⟨76052, [76054]⟩, -76054⟩⟩,
  ⟨[(2, 75), (30, 0)], 152510, ⟨⟨76067, [76068, 76069, 76079, 76440]⟩, ⟨76440, [76441]⟩, 76068⟩⟩,
  ⟨[(15, 69), (16, 75), (1, 0)], 153262, ⟨⟨76443, []⟩, ⟨76820, [76821]⟩, -76821⟩⟩,
  ⟨[(20, 21), (2, 70), (10, 0)], 153665, ⟨⟨76835, []⟩, ⟨76832, []⟩, 76832⟩⟩,
  ⟨[(3, 389), (29, 0)], 154086, ⟨⟨76860, [76862, 76864, 77225]⟩, ⟨77225, []⟩, 76862⟩⟩,
  ⟨[(16, 67), (16, 0)], 154453, ⟨⟨77226, []⟩, ⟨77229, []⟩, -77225⟩⟩,
  ⟨[(1, 387), (31, 0)], 154872, ⟨⟨77251, [77252, 77253, 77257, 77618]⟩, ⟨77619, []⟩, 77252⟩⟩,
  ⟨[(12, 68), (17, 388), (3, 0)], 155632, ⟨⟨77619, [77652, 78013]⟩, ⟨78013, []⟩, 77652⟩⟩,
  ⟨[(10, 21), (2, 70), (15, 76), (5, 0)], 156415, ⟨⟨78014, []⟩, ⟨78403, []⟩, -78400⟩⟩,
  ⟨[(32, 0)], 156447, ⟨⟨78037, [78039, 78046, 78407]⟩, ⟨78408, [78409]⟩, 78039⟩⟩,
  ⟨[(21, 67), (11, 0)], 156814, ⟨⟨78405, [78407, 78412]⟩, ⟨78408, [78409]⟩, 78412⟩⟩,
  ⟨[(17, 75), (15, 0)], 157221, ⟨⟨78806, []⟩, ⟨78413, [78414, 78419, 78444, 78805]⟩, -78414⟩⟩,
  ⟨[(32, 0)], 157253, ⟨⟨78806, []⟩, ⟨78448, [78805]⟩, -78443⟩⟩,
  ⟨[(5, 68), (15, 77), (12, 0)], 158010, ⟨⟨78809, [79201]⟩, ⟨79201, [79203]⟩, 79201⟩⟩,
  ⟨[(32, 0)], 158042, ⟨⟨78839, [78840, 78841, 79201]⟩, ⟨79201, [79203]⟩, 78841⟩⟩,
  ⟨[(8, 68), (19, 77), (5, 0)], 158799, ⟨⟨79597, []⟩, ⟨79204, []⟩, 79595⟩⟩,
  ⟨[(8, 33), (2, 70), (13, 394), (5, 5), (4, 0)], 159633, ⟨⟨80001, []⟩, ⟨79632, [79639, 80000]⟩, -79629⟩⟩,
  ⟨[(6, 70), (15, 395), (3, 397), (6, 396), (2, 0)], 161203, ⟨⟨80402, []⟩, ⟨80803, []⟩, -80802⟩⟩,
  ⟨[(2, 397), (6, 397), (3, 78), (16, 397), (4, 78), (1, 0)], 163206, ⟨⟨81596, [81597, 81598, 81608]⟩, ⟨81609, []⟩, 81597⟩⟩,
  ⟨[(15, 398), (7, 78), (10, 0)], 164026, ⟨⟨82012, [82013]⟩, ⟨82013, [82015, 82016]⟩, -82015⟩⟩,
  ⟨[(3, 79), (12, 78), (14, 79), (3, 0)], 165238, ⟨⟨82422, []⟩, ⟨82818, []⟩, -82815⟩⟩,
  ⟨[(13, 78), (13, 78), (6, 0)], 166050, ⟨⟨82825, [82826]⟩, ⟨83225, [83227]⟩, -83227⟩⟩,
  ⟨[(22, 77), (10, 0)], 166467, ⟨⟨83233, [83234]⟩, ⟨83235, []⟩, -83233⟩⟩,
  ⟨[(3, 79), (23, 76), (6, 0)], 167274, ⟨⟨83633, [83635, 83639]⟩, ⟨83640, [83642]⟩, 83635⟩⟩
] 127088 baseState127088 = some (167274, baseState167274) := by
  decide +kernel

private def baseState210676 : Walk := ⟨⟨105342, []⟩, ⟨105333, [105334, 105335, 105341]⟩, -105334⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck210676 : Mode.Checkpoint.run [
  ⟨[(13, 406), (8, 78), (11, 0)], 168102, ⟨⟨84051, [84052, 84053, 84054]⟩, ⟨84049, [84050]⟩, 84052⟩⟩,
  ⟨[(2, 80), (19, 78), (11, 0)], 168924, ⟨⟨84461, [84462]⟩, ⟨84464, []⟩, -84461⟩⟩,
  ⟨[(2, 79), (27, 392), (3, 0)], 169743, ⟨⟨84872, [84874]⟩, ⟨84871, [84873]⟩, 84874⟩⟩,
  ⟨[(6, 80), (20, 78), (6, 0)], 170565, ⟨⟨85285, [85286]⟩, ⟨85279, [85281, 85283]⟩, -85281⟩⟩,
  ⟨[(20, 78), (12, 0)], 170987, ⟨⟨85290, [85697]⟩, ⟨85697, [85699]⟩, 85697⟩⟩,
  ⟨[(8, 78), (16, 411), (8, 0)], 171820, ⟨⟨85701, [85702, 85703, 85704, 85705, 85706, 85707, 85713, 86113]⟩, ⟨86113, []⟩, 85705⟩⟩,
  ⟨[(5, 78), (15, 409), (12, 0)], 172651, ⟨⟨86122, [86128, 86528]⟩, ⟨86529, []⟩, 86121⟩⟩,
  ⟨[(6, 78), (13, 81), (13, 0)], 173478, ⟨⟨86944, [86946]⟩, ⟨86533, [86543, 86943]⟩, -86543⟩⟩,
  ⟨[(11, 396), (9, 81), (12, 0)], 174311, ⟨⟨86947, [86952, 86961, 87361]⟩, ⟨87362, [87363]⟩, 86952⟩⟩,
  ⟨[(13, 78), (19, 0)], 174733, ⟨⟨87365, [87366, 87367, 87368]⟩, ⟨87367, []⟩, 87368⟩⟩,
  ⟨[(7, 79), (25, 0)], 175160, ⟨⟨87780, [87782]⟩, ⟨87380, [87779]⟩, -87378⟩⟩,
  ⟨[(0, 78), (16, 415), (16, 0)], 175997, ⟨⟨88201, []⟩, ⟨87795, [87797, 87800, 88200]⟩, -87797⟩⟩,
  ⟨[(3, 78), (15, 414), (14, 0)], 176833, ⟨⟨88622, []⟩, ⟨88211, [88220, 88620]⟩, -88210⟩⟩,
  ⟨[(9, 78), (13, 82), (10, 0)], 177665, ⟨⟨88626, []⟩, ⟨89041, []⟩, -89039⟩⟩,
  ⟨[(18, 78), (14, 0)], 178087, ⟨⟨89044, [89046]⟩, ⟨89044, []⟩, 89040⟩⟩,
  ⟨[(2, 82), (30, 0)], 178529, ⟨⟨89465, [89466]⟩, ⟨89064, [89463]⟩, -89062⟩⟩,
  ⟨[(0, 78), (26, 80), (6, 0)], 179351, ⟨⟨89470, []⟩, ⟨89882, [89884]⟩, -89884⟩⟩,
  ⟨[(23, 78), (9, 0)], 179773, ⟨⟨89885, [89887, 89892]⟩, ⟨89887, [89889]⟩, 89892⟩⟩,
  ⟨[(8, 82), (24, 0)], 180215, ⟨⟨90313, []⟩, ⟨89902, [89914, 90314]⟩, -89901⟩⟩,
  ⟨[(12, 78), (13, 82), (7, 0)], 181047, ⟨⟨90733, [90734, 90735]⟩, ⟨90313, [90314]⟩, 90734⟩⟩,
  ⟨[(29, 396), (3, 0)], 181475, ⟨⟨90738, [90740]⟩, ⟨90737, [90739]⟩, -90739⟩⟩,
  ⟨[(6, 82), (26, 0)], 181917, ⟨⟨91166, []⟩, ⟨90750, [90751, 90766, 91166]⟩, -90751⟩⟩,
  ⟨[(28, 75), (4, 0)], 182324, ⟨⟨91166, []⟩, ⟨91158, [91159, 91166]⟩, -91159⟩⟩,
  ⟨[(10, 421), (22, 0)], 182777, ⟨⟨91593, []⟩, ⟨91183, [91184, 91192, 91592]⟩, -91184⟩⟩,
  ⟨[(13, 77), (13, 84), (6, 0)], 183614, ⟨⟨91597, []⟩, ⟨92018, [92020]⟩, -92020⟩⟩,
  ⟨[(32, 0)], 183646, ⟨⟨91625, [92019]⟩, ⟨92021, [92022]⟩, 91623⟩⟩,
  ⟨[(0, 77), (22, 82), (10, 0)], 184473, ⟨⟨92023, [92024]⟩, ⟨92451, []⟩, -92449⟩⟩,
  ⟨[(32, 0)], 184505, ⟨⟨92055, [92451]⟩, ⟨92451, []⟩, 92050⟩⟩,
  ⟨[(5, 76), (19, 82), (8, 0)], 185327, ⟨⟨92878, []⟩, ⟨92451, []⟩, 92875⟩⟩,
  ⟨[(10, 21), (2, 78), (16, 427), (4, 0)], 186197, ⟨⟨93313, []⟩, ⟨92883, [92884, 92912, 93312]⟩, -92912⟩⟩,
  ⟨[(32, 0)], 186229, ⟨⟨93313, []⟩, ⟨92916, [92917, 93312]⟩, -92911⟩⟩,
  ⟨[(9, 75), (15, 430), (8, 0)], 187066, ⟨⟨93746, []⟩, ⟨93320, [93344, 93744]⟩, -93316⟩⟩,
  ⟨[(1, 21), (2, 78), (13, 85), (16, 0)], 187934, ⟨⟨93755, [93777, 94177]⟩, ⟨94178, [94179]⟩, 93753⟩⟩,
  ⟨[(27, 77), (5, 0)], 188351, ⟨⟨94173, [94177]⟩, ⟨94178, [94179]⟩, 94171⟩⟩,
  ⟨[(21, 82), (11, 0)], 188793, ⟨⟨94611, [94613]⟩, ⟨94183, []⟩, 94613⟩⟩,
  ⟨[(32, 0)], 188825, ⟨⟨94614, []⟩, ⟨94211, [94214, 94614]⟩, -94208⟩⟩,
  ⟨[(11, 76), (14, 429), (7, 0)], 189666, ⟨⟨95049, []⟩, ⟨94613, [94614, 94615, 94619, 94623, 94648, 95048]⟩, -94615⟩⟩,
  ⟨[(31, 78), (1, 0)], 190088, ⟨⟨95049, []⟩, ⟨95039, [95041, 95048]⟩, -95041⟩⟩,
  ⟨[(12, 85), (20, 0)], 190545, ⟨⟨95060, [95083, 95483]⟩, ⟨95484, [95486]⟩, 95059⟩⟩,
  ⟨[(0, 21), (2, 78), (19, 85), (11, 0)], 191413, ⟨⟨95922, [95923]⟩, ⟨95490, [95521, 95921]⟩, -95521⟩⟩,
  ⟨[(32, 0)], 191445, ⟨⟨95922, [95923]⟩, ⟨95520, [95521, 95522, 95523, 95921]⟩, -95523⟩⟩,
  ⟨[(7, 76), (16, 86), (9, 0)], 192287, ⟨⟨95927, [96359]⟩, ⟨96360, [96362]⟩, 96359⟩⟩,
  ⟨[(32, 0)], 192319, ⟨⟨95958, [95959, 96359]⟩, ⟨96360, [96362]⟩, 95955⟩⟩,
  ⟨[(14, 75), (18, 0)], 192726, ⟨⟨96362, []⟩, ⟨96366, []⟩, 96358⟩⟩,
  ⟨[(1, 436), (31, 0)], 193194, ⟨⟨96801, []⟩, ⟨96391, [96392, 96393, 96400, 96800]⟩, -96392⟩⟩,
  ⟨[(20, 75), (12, 0)], 193601, ⟨⟨96801, []⟩, ⟨96799, [96800, 96801, 96802]⟩, -96802⟩⟩,
  ⟨[(3, 438), (5, 33), (2, 78), (13, 86), (9, 0)], 194924, ⟨⟨97246, []⟩, ⟨97679, [97680]⟩, -97680⟩⟩,
  ⟨[(16, 21), (2, 78), (14, 0)], 195367, ⟨⟨97680, [97681, 97682, 97683, 97684, 97686]⟩, ⟨97684, []⟩, 97684⟩⟩,
  ⟨[(2, 439), (12, 4), (9, 78), (9, 0)], 196248, ⟨⟨98123, [98125]⟩, ⟨98125, [98128]⟩, -98128⟩⟩,
  ⟨[(6, 437), (4, 86), (16, 86), (6, 0)], 197577, ⟨⟨99009, [99010]⟩, ⟨98569, []⟩, 99010⟩⟩,
  ⟨[(10, 86), (12, 86), (10, 0)], 198469, ⟨⟨99014, []⟩, ⟨99457, []⟩, -99455⟩⟩,
  ⟨[(3, 86), (18, 442), (8, 437), (3, 0)], 199810, ⟨⟨99907, []⟩, ⟨99905, []⟩, 99906⟩⟩,
  ⟨[(3, 441), (18, 84), (11, 0)], 200703, ⟨⟨100353, [100356]⟩, ⟨100350, [100352]⟩, 100356⟩⟩,
  ⟨[(6, 442), (18, 84), (8, 0)], 201597, ⟨⟨100802, []⟩, ⟨100796, [100800]⟩, -100793⟩⟩,
  ⟨[(9, 442), (13, 437), (6, 445), (4, 0)], 202953, ⟨⟨101702, []⟩, ⟨101251, [101259, 101700]⟩, -101259⟩⟩,
  ⟨[(9, 437), (6, 445), (15, 437), (2, 0)], 204304, ⟨⟨102153, []⟩, ⟨102153, []⟩, -102151⟩⟩,
  ⟨[(4, 447), (15, 437), (6, 447), (7, 0)], 205667, ⟨⟨103059, []⟩, ⟨102605, [102606, 102607, 102608, 102617, 103058]⟩, -102606⟩⟩,
  ⟨[(9, 86), (15, 88), (8, 0)], 206569, ⟨⟨103511, [103513]⟩, ⟨103059, []⟩, 103513⟩⟩,
  ⟨[(18, 86), (12, 88), (2, 0)], 207471, ⟨⟨103514, []⟩, ⟨103957, [103958, 103959]⟩, -103958⟩⟩,
  ⟨[(23, 86), (9, 0)], 207933, ⟨⟨103965, [103966, 103967]⟩, ⟨103967, [103969]⟩, 103966⟩⟩,
  ⟨[(8, 88), (24, 0)], 208405, ⟨⟨104425, []⟩, ⟨103980, [103985, 104426]⟩, -103975⟩⟩,
  ⟨[(5, 86), (15, 88), (12, 0)], 209307, ⟨⟨104882, []⟩, ⟨104427, []⟩, 104880⟩⟩,
  ⟨[(15, 86), (16, 89), (1, 0)], 210214, ⟨⟨105332, [105334]⟩, ⟨104883, []⟩, 105334⟩⟩,
  ⟨[(27, 86), (5, 0)], 210676, ⟨⟨105342, []⟩, ⟨105333, [105334, 105335, 105341]⟩, -105334⟩⟩
] 167274 baseState167274 = some (210676, baseState210676) := by
  decide +kernel

private def baseState263170 : Walk := ⟨⟨131586, []⟩, ⟨131586, []⟩, -131585⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck263170 : Mode.Checkpoint.run [
  ⟨[(9, 454), (20, 86), (3, 0)], 211592, ⟨⟨105792, [105800]⟩, ⟨105801, []⟩, 105790⟩⟩,
  ⟨[(12, 455), (20, 0)], 212079, ⟨⟨106262, []⟩, ⟨105816, [105818, 105819, 106260]⟩, -105818⟩⟩,
  ⟨[(3, 437), (6, 455), (23, 0)], 213003, ⟨⟨106723, []⟩, ⟨106279, [106280, 106281, 106722]⟩, -106280⟩⟩,
  ⟨[(0, 86), (15, 457), (17, 0)], 213922, ⟨⟨106737, [106744, 107185]⟩, ⟨107185, []⟩, 106736⟩⟩,
  ⟨[(7, 86), (15, 90), (10, 0)], 214834, ⟨⟨107186, [107206, 107647]⟩, ⟨107647, [107649]⟩, 107206⟩⟩,
  ⟨[(19, 86), (13, 0)], 215296, ⟨⟨107649, []⟩, ⟨107647, [107648, 107649]⟩, -107648⟩⟩,
  ⟨[(4, 460), (25, 86), (3, 0)], 216218, ⟨⟨108114, []⟩, ⟨108105, [108112]⟩, -108102⟩⟩,
  ⟨[(12, 90), (20, 0)], 216700, ⟨⟨108119, [108120, 108121, 108136, 108577]⟩, ⟨108578, [108579]⟩, 108121⟩⟩,
  ⟨[(20, 85), (12, 0)], 217157, ⟨⟨108580, []⟩, ⟨108578, [108579]⟩, 108578⟩⟩,
  ⟨[(4, 90), (15, 22), (2, 86), (11, 0)], 218091, ⟨⟨109047, []⟩, ⟨109046, []⟩, -109045⟩⟩,
  ⟨[(2, 463), (28, 86), (2, 0)], 219016, ⟨⟨109502, [109503, 109504, 109512]⟩, ⟨109513, []⟩, 109503⟩⟩,
  ⟨[(13, 91), (11, 22), (2, 86), (6, 0)], 219955, ⟨⟨109980, [109982]⟩, ⟨109974, [109976, 109979]⟩, -109976⟩⟩,
  ⟨[(11, 91), (14, 22), (2, 86), (5, 0)], 220894, ⟨⟨110444, [110449]⟩, ⟨110450, [110451]⟩, 110442⟩⟩,
  ⟨[(11, 91), (21, 0)], 221381, ⟨⟨110460, [110479, 110920]⟩, ⟨110920, [110921]⟩, 110457⟩⟩,
  ⟨[(24, 85), (8, 0)], 221838, ⟨⟨110918, [110920]⟩, ⟨110920, [110921]⟩, 110915⟩⟩,
  ⟨[(8, 91), (21, 21), (2, 86), (1, 0)], 222776, ⟨⟨111384, [111386, 111394]⟩, ⟨111392, []⟩, 111386⟩⟩,
  ⟨[(12, 469), (20, 0)], 223277, ⟨⟨111410, [111411, 111412, 111424, 111865]⟩, ⟨111865, []⟩, 111411⟩⟩,
  ⟨[(25, 83), (7, 0)], 223724, ⟨⟨111858, [111859, 111860, 111865]⟩, ⟨111865, []⟩, 111859⟩⟩,
  ⟨[(10, 467), (22, 0)], 224223, ⟨⟨111884, [111897, 112338]⟩, ⟨112339, []⟩, 111881⟩⟩,
  ⟨[(21, 84), (11, 0)], 224675, ⟨⟨112336, [112338]⟩, ⟨112339, [112342]⟩, -112342⟩⟩,
  ⟨[(6, 468), (13, 21), (2, 86), (11, 0)], 225626, ⟨⟨112814, []⟩, ⟨112813, [112814]⟩, -112814⟩⟩,
  ⟨[(4, 92), (28, 0)], 226118, ⟨⟨112827, [112828, 112829, 112846, 113287]⟩, ⟨113288, [113289]⟩, 112828⟩⟩,
  ⟨[(30, 83), (2, 0)], 226565, ⟨⟨113275, [113276, 113277, 113287]⟩, ⟨113288, [113289]⟩, 113276⟩⟩,
  ⟨[(26, 91), (6, 0)], 227052, ⟨⟨113761, [113763]⟩, ⟨113290, [113291, 113292]⟩, 113763⟩⟩,
  ⟨[(32, 0)], 227084, ⟨⟨113766, []⟩, ⟨113318, [113324, 113765]⟩, -113316⟩⟩,
  ⟨[(14, 84), (15, 93), (3, 0)], 228001, ⟨⟨113769, []⟩, ⟨114234, []⟩, -114231⟩⟩,
  ⟨[(32, 0)], 228033, ⟨⟨113789, [113790, 113791, 113800, 114241]⟩, ⟨114241, [114243]⟩, 113790⟩⟩,
  ⟨[(17, 84), (15, 0)], 228485, ⟨⟨114239, [114241, 114242, 114243, 114246]⟩, ⟨114244, []⟩, 114243⟩⟩,
  ⟨[(4, 93), (13, 33), (2, 86), (13, 0)], 229445, ⟨⟨114725, []⟩, ⟨114722, []⟩, 114724⟩⟩,
  ⟨[(0, 474), (5, 5), (10, 86), (15, 475), (2, 0)], 230881, ⟨⟨115201, [115681]⟩, ⟨115681, []⟩, 115681⟩⟩,
  ⟨[(6, 32), (2, 86), (15, 93), (9, 0)], 231840, ⟨⟨115682, []⟩, ⟨116158, [116159, 116160]⟩, -116159⟩⟩,
  ⟨[(10, 5), (9, 86), (13, 0)], 232327, ⟨⟨116166, []⟩, ⟨116163, []⟩, 116165⟩⟩,
  ⟨[(1, 477), (9, 5), (9, 86), (13, 0)], 233291, ⟨⟨116646, []⟩, ⟨116647, []⟩, -116646⟩⟩,
  ⟨[(2, 478), (11, 32), (2, 86), (15, 94), (2, 0)], 234733, ⟨⟨117606, []⟩, ⟨117129, []⟩, 117604⟩⟩,
  ⟨[(10, 95), (11, 481), (11, 0)], 235721, ⟨⟨118099, []⟩, ⟨117620, [117621, 117622, 117657, 118098]⟩, -117622⟩⟩,
  ⟨[(32, 0)], 235753, ⟨⟨118099, []⟩, ⟨117653, [117654, 117657, 118098]⟩, -117654⟩⟩,
  ⟨[(8, 85), (15, 94), (9, 0)], 236680, ⟨⟨118581, [118582, 118583]⟩, ⟨118099, []⟩, 118582⟩⟩,
  ⟨[(5, 95), (18, 94), (9, 0)], 237657, ⟨⟨118586, []⟩, ⟨119072, [119073]⟩, -119073⟩⟩,
  ⟨[(2, 95), (14, 95), (14, 480), (2, 0)], 239119, ⟨⟨119561, []⟩, ⟨119559, [119561]⟩, 119559⟩⟩,
  ⟨[(6, 486), (4, 95), (14, 488), (4, 95), (4, 0)], 241075, ⟨⟨120542, []⟩, ⟨120534, [120540]⟩, -120532⟩⟩,
  ⟨[(10, 488), (8, 94), (14, 0)], 242065, ⟨⟨121033, []⟩, ⟨121034, []⟩, -121033⟩⟩,
  ⟨[(3, 487), (12, 480), (6, 488), (11, 0)], 243552, ⟨⟨121531, [121532, 121533, 121534, 122018]⟩, ⟨122019, []⟩, 121532⟩⟩,
  ⟨[(2, 480), (6, 489), (14, 480), (6, 490), (4, 0)], 245523, ⟨⟨122514, [122524, 123008]⟩, ⟨123009, []⟩, 122524⟩⟩,
  ⟨[(11, 480), (6, 491), (15, 0)], 246526, ⟨⟨123022, [123505]⟩, ⟨123505, []⟩, 123020⟩⟩,
  ⟨[(0, 94), (17, 491), (15, 0)], 247519, ⟨⟨124003, []⟩, ⟨123515, [123517, 123518, 124002]⟩, -123517⟩⟩,
  ⟨[(3, 480), (6, 493), (18, 480), (5, 0)], 249004, ⟨⟨124505, []⟩, ⟨124501, []⟩, 124504⟩⟩,
  ⟨[(1, 493), (19, 94), (12, 0)], 249999, ⟨⟨125001, []⟩, ⟨124999, [125000]⟩, -124997⟩⟩,
  ⟨[(5, 498), (16, 94), (11, 0)], 250999, ⟨⟨125502, []⟩, ⟨125497, [125499, 125500]⟩, -125499⟩⟩,
  ⟨[(6, 496), (20, 94), (6, 0)], 251997, ⟨⟨125994, [125996, 126002]⟩, ⟨126003, []⟩, 125996⟩⟩,
  ⟨[(11, 497), (20, 95), (1, 0)], 253001, ⟨⟨126506, []⟩, ⟨126496, [126504]⟩, -126493⟩⟩,
  ⟨[(12, 500), (20, 0)], 253533, ⟨⟨127009, []⟩, ⟨126525, [127008]⟩, -126523⟩⟩,
  ⟨[(0, 94), (17, 499), (15, 0)], 254534, ⟨⟨127019, [127020, 127021, 127029, 127513]⟩, ⟨127513, []⟩, 127020⟩⟩,
  ⟨[(7, 95), (13, 503), (12, 0)], 255544, ⟨⟨127524, [127526, 127534, 128018]⟩, ⟨128019, []⟩, 127526⟩⟩,
  ⟨[(8, 95), (13, 504), (11, 0)], 256555, ⟨⟨128030, [128041, 128525]⟩, ⟨128525, []⟩, 128029⟩⟩,
  ⟨[(11, 94), (17, 501), (4, 0)], 257558, ⟨⟨129033, []⟩, ⟨128525, [128548, 129032]⟩, -128548⟩⟩,
  ⟨[(22, 95), (10, 0)], 258065, ⟨⟨129033, []⟩, ⟨129031, [129032, 129033, 129034]⟩, -129034⟩⟩,
  ⟨[(3, 506), (23, 95), (6, 0)], 259078, ⟨⟨129542, []⟩, ⟨129537, [129540]⟩, -129534⟩⟩,
  ⟨[(7, 506), (25, 0)], 259616, ⟨⟨130051, []⟩, ⟨129564, [129566, 129571, 130050]⟩, -129571⟩⟩,
  ⟨[(6, 93), (17, 505), (9, 0)], 260618, ⟨⟨130056, [130057, 130077, 130561]⟩, ⟨130561, []⟩, 130057⟩⟩,
  ⟨[(32, 0)], 260650, ⟨⟨130089, [130090, 130561]⟩, ⟨130561, []⟩, 130088⟩⟩,
  ⟨[(1, 92), (15, 99), (16, 0)], 261637, ⟨⟨130562, [130563, 130564, 130589, 131073]⟩, ⟨131073, []⟩, 130563⟩⟩,
  ⟨[(30, 93), (2, 0)], 262134, ⟨⟨131060, [131061, 131062, 131073]⟩, ⟨131073, []⟩, 131061⟩⟩,
  ⟨[(14, 507), (18, 0)], 262673, ⟨⟨131586, []⟩, ⟨131086, [131087, 131100, 131584]⟩, -131087⟩⟩,
  ⟨[(18, 93), (14, 0)], 263170, ⟨⟨131586, []⟩, ⟨131586, []⟩, -131585⟩⟩
] 210676 baseState210676 = some (263170, baseState263170) := by
  decide +kernel

private def baseState317550 : Walk := ⟨⟨158502, [158518, 159047]⟩, ⟨159047, [159049]⟩, 158499⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck317550 : Mode.Checkpoint.run [
  ⟨[(3, 508), (9, 21), (2, 94), (17, 509), (1, 0)], 264710, ⟨⟨132613, []⟩, ⟨132099, []⟩, 132612⟩⟩,
  ⟨[(32, 0)], 264742, ⟨⟨132614, []⟩, ⟨132127, [132128, 132133, 132612]⟩, -132133⟩⟩,
  ⟨[(13, 92), (15, 100), (4, 0)], 265734, ⟨⟨132614, []⟩, ⟨133120, [133121, 133122]⟩, -133121⟩⟩,
  ⟨[(32, 0)], 265766, ⟨⟨132637, [132643, 133127]⟩, ⟨133128, [133129]⟩, 132634⟩⟩,
  ⟨[(19, 92), (13, 0)], 266258, ⟨⟨133130, []⟩, ⟨133130, []⟩, -133128⟩⟩,
  ⟨[(3, 100), (29, 0)], 266790, ⟨⟨133143, [133144, 133145, 133162, 133646]⟩, ⟨133645, []⟩, 133144⟩⟩,
  ⟨[(30, 92), (2, 0)], 267282, ⟨⟨133636, [133637, 133638, 133646]⟩, ⟨133645, []⟩, 133637⟩⟩,
  ⟨[(11, 513), (21, 0)], 267827, ⟨⟨133662, [133663, 133664, 133678, 134162]⟩, ⟨134163, []⟩, 133663⟩⟩,
  ⟨[(22, 93), (10, 0)], 268324, ⟨⟨134163, []⟩, ⟨134163, []⟩, 134160⟩⟩,
  ⟨[(5, 101), (27, 0)], 268861, ⟨⟨134680, [134682]⟩, ⟨134179, [134180, 134195, 134679]⟩, -134180⟩⟩,
  ⟨[(28, 92), (4, 0)], 269353, ⟨⟨134680, [134682]⟩, ⟨134672, [134673, 134679]⟩, -134673⟩⟩,
  ⟨[(13, 101), (19, 0)], 269890, ⟨⟨134688, [134690, 134715, 135199]⟩, ⟨135200, [135201]⟩, 134687⟩⟩,
  ⟨[(32, 0)], 269922, ⟨⟨134721, [134723, 135199]⟩, ⟨135200, [135201]⟩, 134719⟩⟩,
  ⟨[(7, 92), (16, 101), (9, 0)], 270919, ⟨⟨135202, []⟩, ⟨135717, [135718, 135719]⟩, -135718⟩⟩,
  ⟨[(32, 0)], 270951, ⟨⟨135230, [135236, 135720]⟩, ⟨135720, [135721]⟩, 135227⟩⟩,
  ⟨[(19, 92), (13, 0)], 271443, ⟨⟨135723, []⟩, ⟨135722, []⟩, -135720⟩⟩,
  ⟨[(3, 101), (15, 5), (10, 95), (4, 0)], 272480, ⟨⟨136238, [136240, 136244]⟩, ⟨136242, []⟩, 136240⟩⟩,
  ⟨[(9, 102), (11, 5), (12, 0)], 273047, ⟨⟨136278, [136279, 136280, 136281, 136282, 136284, 136763]⟩, ⟨136764, [136766]⟩, 136282⟩⟩,
  ⟨[(10, 92), (16, 102), (6, 0)], 274049, ⟨⟨136766, []⟩, ⟨137284, [137286]⟩, -137286⟩⟩,
  ⟨[(11, 32), (2, 94), (16, 519), (3, 0)], 275102, ⟨⟨137814, []⟩, ⟨137289, [137812]⟩, -137812⟩⟩,
  ⟨[(6, 32), (2, 94), (17, 520), (7, 0)], 276156, ⟨⟨137816, [137818, 137854, 138338]⟩, ⟨138339, []⟩, 137815⟩⟩,
  ⟨[(2, 5), (9, 95), (13, 524), (8, 0)], 277212, ⟨⟨138347, [138381, 138865]⟩, ⟨138865, []⟩, 138346⟩⟩,
  ⟨[(0, 32), (2, 94), (17, 521), (12, 5), (1, 0)], 278292, ⟨⟨139393, []⟩, ⟨138898, [138900, 138908, 139392]⟩, -138900⟩⟩,
  ⟨[(8, 95), (13, 526), (9, 5), (2, 0)], 279350, ⟨⟨139922, []⟩, ⟨139426, [139427, 139428, 139436, 139920]⟩, -139427⟩⟩,
  ⟨[(7, 95), (13, 526), (12, 0)], 280383, ⟨⟨140451, []⟩, ⟨139929, [139930, 139931, 139932, 139966, 140450]⟩, -139932⟩⟩,
  ⟨[(32, 0)], 280415, ⟨⟨140451, []⟩, ⟨139964, [139966, 140450]⟩, -139962⟩⟩,
  ⟨[(7, 93), (17, 525), (3, 104), (5, 0)], 281957, ⟨⟨140976, [140977, 140981]⟩, ⟨140981, []⟩, 140977⟩⟩,
  ⟨[(8, 525), (4, 104), (14, 530), (6, 0)], 283564, ⟨⟨142046, []⟩, ⟨141516, [141520, 141524, 141560, 142044]⟩, -141520⟩⟩,
  ⟨[(8, 32), (2, 94), (17, 528), (5, 0)], 284626, ⟨⟨142046, [142048, 142049, 142578]⟩, ⟨142579, []⟩, 142048⟩⟩,
  ⟨[(3, 525), (6, 529), (9, 525), (6, 530), (8, 0)], 286767, ⟨⟨143116, [143117, 143118, 143119, 143648]⟩, ⟨143649, []⟩, 143117⟩⟩,
  ⟨[(2, 525), (6, 531), (10, 103), (14, 0)], 288370, ⟨⟨144187, []⟩, ⟨144185, []⟩, 144186⟩⟩,
  ⟨[(3, 531), (13, 525), (6, 533), (10, 0)], 289991, ⟨⟨145262, []⟩, ⟨144728, [144730, 144731, 145260]⟩, -144730⟩⟩,
  ⟨[(3, 525), (6, 533), (15, 525), (6, 535), (2, 0)], 292141, ⟨⟨146342, []⟩, ⟨145801, []⟩, 146341⟩⟩,
  ⟨[(13, 525), (6, 535), (13, 0)], 293233, ⟨⟨146883, []⟩, ⟨146350, [146353, 146882]⟩, -146349⟩⟩,
  ⟨[(3, 103), (17, 537), (12, 0)], 294317, ⟨⟨146891, [146892, 146896, 147425]⟩, ⟨147425, []⟩, 146892⟩⟩,
  ⟨[(5, 525), (6, 538), (18, 525), (3, 0)], 295937, ⟨⟨147969, []⟩, ⟨147970, []⟩, -147969⟩⟩,
  ⟨[(3, 539), (18, 103), (11, 0)], 297023, ⟨⟨148510, [148511, 148513]⟩, ⟨148513, []⟩, 148511⟩⟩,
  ⟨[(6, 543), (16, 103), (10, 0)], 298113, ⟨⟨149055, [149058]⟩, ⟨149059, []⟩, 149053⟩⟩,
  ⟨[(7, 541), (20, 103), (5, 0)], 299201, ⟨⟨149606, []⟩, ⟨149596, [149604]⟩, -149594⟩⟩,
  ⟨[(12, 542), (20, 0)], 299775, ⟨⟨149621, [149622, 149623, 150152]⟩, ⟨150153, []⟩, 149622⟩⟩,
  ⟨[(0, 104), (13, 546), (19, 0)], 300873, ⟨⟨150173, [150701]⟩, ⟨150701, []⟩, 150171⟩⟩,
  ⟨[(0, 103), (17, 543), (15, 0)], 301963, ⟨⟨151251, []⟩, ⟨150711, [150713, 150721, 151250]⟩, -150713⟩⟩,
  ⟨[(8, 104), (13, 548), (11, 0)], 303063, ⟨⟨151802, []⟩, ⟨151261, [151271, 151800]⟩, -151259⟩⟩,
  ⟨[(9, 104), (13, 548), (10, 0)], 304163, ⟨⟨152353, []⟩, ⟨151810, [151823, 152352]⟩, -151809⟩⟩,
  ⟨[(13, 103), (17, 547), (2, 0)], 305257, ⟨⟨152353, [152905]⟩, ⟨152905, []⟩, 152905⟩⟩,
  ⟨[(23, 104), (9, 0)], 305809, ⟨⟨152904, [152905, 152906]⟩, ⟨152905, []⟩, 152906⟩⟩,
  ⟨[(4, 551), (23, 104), (5, 0)], 306912, ⟨⟨153452, [153453, 153454, 153458]⟩, ⟨153459, []⟩, 153453⟩⟩,
  ⟨[(8, 552), (24, 0)], 307496, ⟨⟨153482, [153484, 153489, 154013]⟩, ⟨154013, []⟩, 153489⟩⟩,
  ⟨[(6, 102), (17, 549), (9, 0)], 308587, ⟨⟨154569, []⟩, ⟨154018, [154039, 154568]⟩, -154015⟩⟩,
  ⟨[(32, 0)], 308619, ⟨⟨154569, []⟩, ⟨154050, [154052, 154568]⟩, -154046⟩⟩,
  ⟨[(2, 101), (15, 108), (15, 0)], 309696, ⟨⟨155126, []⟩, ⟨154569, [154571, 154596, 155125]⟩, -154571⟩⟩,
  ⟨[(31, 102), (1, 0)], 310238, ⟨⟨155126, []⟩, ⟨155112, [155114, 155125]⟩, -155114⟩⟩,
  ⟨[(15, 552), (17, 0)], 310822, ⟨⟨155139, [155153, 155682]⟩, ⟨155683, []⟩, 155136⟩⟩,
  ⟨[(19, 102), (13, 0)], 311364, ⟨⟨155683, []⟩, ⟨155683, []⟩, 155679⟩⟩,
  ⟨[(4, 553), (9, 21), (2, 103), (17, 0)], 312485, ⟨⟨156242, []⟩, ⟨156245, []⟩, -156244⟩⟩,
  ⟨[(0, 554), (32, 0)], 313071, ⟨⟨156270, [156271, 156800]⟩, ⟨156801, []⟩, 156267⟩⟩,
  ⟨[(14, 101), (15, 109), (3, 0)], 314153, ⟨⟨157353, [157355]⟩, ⟨156801, []⟩, 157355⟩⟩,
  ⟨[(32, 0)], 314185, ⟨⟨157361, [157362]⟩, ⟨156821, [156822, 156823, 156830, 157359]⟩, -156822⟩⟩,
  ⟨[(20, 101), (12, 0)], 314722, ⟨⟨157361, [157362]⟩, ⟨157362, []⟩, -157360⟩⟩,
  ⟨[(4, 109), (28, 0)], 315299, ⟨⟨157923, []⟩, ⟨157375, [157377, 157394, 157923]⟩, -157377⟩⟩,
  ⟨[(31, 101), (1, 0)], 315836, ⟨⟨157923, []⟩, ⟨157913, [157915, 157923]⟩, -157915⟩⟩,
  ⟨[(12, 558), (20, 0)], 316426, ⟨⟨158486, []⟩, ⟨157939, [157941, 157955, 158484]⟩, -157941⟩⟩,
  ⟨[(23, 102), (9, 0)], 316968, ⟨⟨158486, []⟩, ⟨158482, [158483, 158484]⟩, -158483⟩⟩,
  ⟨[(6, 110), (26, 0)], 317550, ⟨⟨158502, [158518, 159047]⟩, ⟨159047, [159049]⟩, 158499⟩⟩
] 263170 baseState263170 = some (317550, baseState317550) := by
  decide +kernel

private def baseState380072 : Walk := ⟨⟨190344, [190345]⟩, ⟨189729, []⟩, 190345⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck380072 : Mode.Checkpoint.run [
  ⟨[(29, 101), (3, 0)], 318087, ⟨⟨159040, [159047]⟩, ⟨159047, [159049]⟩, 159037⟩⟩,
  ⟨[(14, 110), (18, 0)], 318669, ⟨⟨159613, [159614]⟩, ⟨159054, [159057, 159082, 159611]⟩, -159050⟩⟩,
  ⟨[(32, 0)], 318701, ⟨⟨159613, [159614]⟩, ⟨159086, [159087, 159090, 159611]⟩, -159090⟩⟩,
  ⟨[(8, 101), (16, 110), (8, 0)], 319788, ⟨⟨160175, [160177]⟩, ⟨159614, []⟩, 160177⟩⟩,
  ⟨[(32, 0)], 319820, ⟨⟨160178, [160179]⟩, ⟨159639, [159640, 159641, 159648, 160177]⟩, -159640⟩⟩,
  ⟨[(20, 101), (12, 0)], 320357, ⟨⟨160178, [160179]⟩, ⟨160180, []⟩, -160178⟩⟩,
  ⟨[(4, 110), (15, 5), (10, 104), (3, 0)], 321484, ⟨⟨160745, []⟩, ⟨160740, [160746]⟩, -160738⟩⟩,
  ⟨[(10, 110), (16, 5), (6, 0)], 322091, ⟨⟨161312, [161314]⟩, ⟨160777, [160779, 160781, 161310]⟩, -160779⟩⟩,
  ⟨[(16, 101), (16, 0)], 322628, ⟨⟨161317, []⟩, ⟨161313, []⟩, 161315⟩⟩,
  ⟨[(0, 111), (17, 32), (2, 103), (13, 0)], 323762, ⟨⟨161882, []⟩, ⟨161882, []⟩, -161878⟩⟩,
  ⟨[(3, 564), (9, 32), (2, 103), (17, 565), (1, 0)], 325470, ⟨⟨163021, []⟩, ⟨162451, []⟩, 163020⟩⟩,
  ⟨[(8, 5), (9, 104), (13, 568), (2, 0)], 326615, ⟨⟨163593, []⟩, ⟨163024, []⟩, 163592⟩⟩,
  ⟨[(7, 32), (2, 103), (17, 567), (6, 0)], 327761, ⟨⟨163593, [163595, 163596, 163600, 163636, 164165]⟩, ⟨164165, []⟩, 163595⟩⟩,
  ⟨[(5, 5), (9, 104), (13, 571), (5, 0)], 328909, ⟨⟨164169, [164173, 164209, 164738]⟩, ⟨164739, []⟩, 164173⟩⟩,
  ⟨[(4, 5), (9, 104), (13, 572), (6, 0)], 330058, ⟨⟨164742, [164743, 164744, 164748, 164784, 165313]⟩, ⟨165313, []⟩, 164743⟩⟩,
  ⟨[(32, 0)], 330090, ⟨⟨164777, [164784, 165313]⟩, ⟨165313, []⟩, 164775⟩⟩,
  ⟨[(12, 102), (17, 569), (3, 0)], 331201, ⟨⟨165889, []⟩, ⟨165313, [165888]⟩, -165888⟩⟩,
  ⟨[(13, 32), (2, 103), (17, 0)], 331780, ⟨⟨165889, []⟩, ⟨165893, []⟩, -165892⟩⟩,
  ⟨[(0, 571), (3, 573), (6, 572), (4, 573), (6, 573), (3, 113), (10, 0)], 335239, ⟨⟨167618, [167620, 167621]⟩, ⟨167621, []⟩, 167620⟩⟩,
  ⟨[(6, 573), (8, 572), (6, 575), (8, 572), (4, 0)], 337563, ⟨⟨168784, []⟩, ⟨168781, []⟩, 168783⟩⟩,
  ⟨[(2, 575), (10, 572), (6, 577), (10, 572), (4, 0)], 339891, ⟨⟨169948, []⟩, ⟨169945, []⟩, 169947⟩⟩,
  ⟨[(2, 577), (11, 113), (15, 114), (4, 0)], 341635, ⟨⟨171106, [171107, 171108]⟩, ⟨170529, []⟩, 171107⟩⟩,
  ⟨[(17, 113), (12, 114), (3, 0)], 342802, ⟨⟨171114, []⟩, ⟨171690, []⟩, -171687⟩⟩,
  ⟨[(17, 113), (15, 0)], 343399, ⟨⟨171700, [171702]⟩, ⟨171700, []⟩, 171702⟩⟩,
  ⟨[(2, 114), (25, 572), (5, 0)], 344573, ⟨⟨172289, []⟩, ⟨172285, [172286]⟩, 172288⟩⟩,
  ⟨[(1, 581), (22, 111), (9, 0)], 345741, ⟨⟨172873, []⟩, ⟨172868, [172869, 172872]⟩, -172869⟩⟩,
  ⟨[(8, 582), (23, 111), (1, 0)], 346910, ⟨⟨173462, []⟩, ⟨173448, [173450, 173460]⟩, -173450⟩⟩,
  ⟨[(16, 582), (16, 0)], 347524, ⟨⟨174051, []⟩, ⟨173471, [173472, 173473, 173474, 174050]⟩, -173472⟩⟩,
  ⟨[(2, 572), (6, 585), (18, 572), (6, 0)], 349285, ⟨⟨174646, []⟩, ⟨174641, []⟩, 174645⟩⟩,
  ⟨[(0, 585), (19, 113), (13, 0)], 350467, ⟨⟨175233, []⟩, ⟨175236, []⟩, -175235⟩⟩,
  ⟨[(1, 587), (19, 113), (12, 0)], 351651, ⟨⟨175826, []⟩, ⟨175827, []⟩, -175825⟩⟩,
  ⟨[(3, 116), (25, 113), (4, 0)], 352828, ⟨⟨176409, [176410, 176411, 176417]⟩, ⟨176417, [176419]⟩, 176410⟩⟩,
  ⟨[(12, 590), (20, 0)], 353450, ⟨⟨177014, []⟩, ⟨176437, [177012]⟩, -176435⟩⟩,
  ⟨[(0, 113), (15, 116), (17, 0)], 354627, ⟨⟨177016, [177017, 177018, 177031, 177607]⟩, ⟨177608, [177609]⟩, 177017⟩⟩,
  ⟨[(12, 113), (16, 116), (4, 0)], 355804, ⟨⟨177609, []⟩, ⟨178195, [178196, 178197]⟩, -178196⟩⟩,
  ⟨[(31, 113), (1, 0)], 356401, ⟨⟨178196, [178198, 178206]⟩, ⟨178205, []⟩, 178198⟩⟩,
  ⟨[(12, 593), (20, 0)], 357026, ⟨⟨178223, [178226, 178802]⟩, ⟨178803, []⟩, 178222⟩⟩,
  ⟨[(3, 113), (15, 117), (14, 0)], 358208, ⟨⟨179400, [179402]⟩, ⟨178806, [178807, 178823, 179399]⟩, -178805⟩⟩,
  ⟨[(15, 113), (17, 0)], 358805, ⟨⟨179403, []⟩, ⟨179404, []⟩, -179403⟩⟩,
  ⟨[(0, 595), (25, 113), (7, 0)], 359997, ⟨⟨179995, [179996, 179997, 180000]⟩, ⟨180001, []⟩, 179996⟩⟩,
  ⟨[(8, 117), (24, 0)], 360614, ⟨⟨180601, [180602]⟩, ⟨180011, [180015, 180023, 180599]⟩, -180015⟩⟩,
  ⟨[(16, 112), (16, 0)], 361206, ⟨⟨180606, []⟩, ⟨180602, []⟩, 180603⟩⟩,
  ⟨[(0, 117), (15, 22), (2, 113), (13, 598), (2, 0)], 363008, ⟨⟨181806, []⟩, ⟨181204, []⟩, 181805⟩⟩,
  ⟨[(26, 113), (6, 0)], 363605, ⟨⟨181806, []⟩, ⟨181799, [181801, 181804]⟩, -181801⟩⟩,
  ⟨[(9, 118), (11, 22), (2, 113), (10, 0)], 364814, ⟨⟨182408, []⟩, ⟨182407, [182409]⟩, 182405⟩⟩,
  ⟨[(7, 118), (14, 22), (2, 113), (9, 0)], 366023, ⟨⟨183013, [183014]⟩, ⟨183009, [183010, 183011]⟩, -183010⟩⟩,
  ⟨[(7, 118), (25, 0)], 366645, ⟨⟨183618, [183619]⟩, ⟨183024, [183025, 183026, 183041, 183617]⟩, -183025⟩⟩,
  ⟨[(20, 112), (12, 0)], 367237, ⟨⟨183618, [183619]⟩, ⟨183620, []⟩, -183618⟩⟩,
  ⟨[(4, 118), (21, 21), (2, 113), (5, 0)], 368445, ⟨⟨184225, []⟩, ⟨184221, [184226]⟩, -184219⟩⟩,
  ⟨[(8, 603), (24, 0)], 369080, ⟨⟨184833, []⟩, ⟨184247, [184256, 184832]⟩, -184245⟩⟩,
  ⟨[(22, 110), (10, 0)], 369662, ⟨⟨184833, []⟩, ⟨184830, [184832]⟩, -184828⟩⟩,
  ⟨[(7, 602), (25, 0)], 370296, ⟨⟨185442, []⟩, ⟨184853, [184855, 184864, 185440]⟩, -184855⟩⟩,
  ⟨[(18, 111), (14, 0)], 370883, ⟨⟨185442, [185443, 185444, 185445]⟩, ⟨185439, [185440]⟩, -185438⟩⟩,
  ⟨[(3, 602), (14, 21), (2, 113), (13, 0)], 372103, ⟨⟨186053, [186055]⟩, ⟨186051, []⟩, 186055⟩⟩,
  ⟨[(2, 119), (30, 0)], 372730, ⟨⟨186661, [186662]⟩, ⟨186067, [186068, 186083, 186659]⟩, -186068⟩⟩,
  ⟨[(28, 110), (4, 0)], 373312, ⟨⟨186661, [186662]⟩, ⟨186650, [186651, 186659]⟩, -186651⟩⟩,
  ⟨[(24, 118), (8, 0)], 373934, ⟨⟨186663, [186664, 186665]⟩, ⟨187271, []⟩, -187268⟩⟩,
  ⟨[(32, 0)], 373966, ⟨⟨186691, [186692, 186693, 186697, 187273]⟩, ⟨187273, []⟩, 186692⟩⟩,
  ⟨[(12, 111), (15, 120), (5, 0)], 375153, ⟨⟨187879, []⟩, ⟨187276, []⟩, 187877⟩⟩,
  ⟨[(32, 0)], 375185, ⟨⟨187884, [187886]⟩, ⟨187299, [187300, 187307, 187883]⟩, -187300⟩⟩,
  ⟨[(15, 111), (17, 0)], 375772, ⟨⟨187887, []⟩, ⟨187886, [187888]⟩, -187882⟩⟩,
  ⟨[(2, 120), (13, 33), (2, 113), (13, 610), (2, 0)], 377612, ⟨⟨188500, [189113]⟩, ⟨189113, []⟩, 189113⟩⟩,
  ⟨[(2, 5), (10, 113), (15, 609), (5, 0)], 378843, ⟨⟨189729, []⟩, ⟨189113, [189116, 189152, 189728]⟩, -189116⟩⟩,
  ⟨[(4, 32), (2, 113), (15, 120), (11, 0)], 380072, ⟨⟨190344, [190345]⟩, ⟨189729, []⟩, 190345⟩⟩
] 317550 baseState317550 = some (380072, baseState380072) := by
  decide +kernel

private def baseState437587 : Walk := ⟨⟨219123, []⟩, ⟨218463, [218464, 218497, 219122]⟩, -218497⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck437587 : Mode.Checkpoint.run [
  ⟨[(8, 5), (9, 113), (14, 612), (1, 0)], 381306, ⟨⟨190346, []⟩, ⟨190962, []⟩, -190961⟩⟩,
  ⟨[(8, 5), (9, 113), (15, 0)], 381928, ⟨⟨190967, []⟩, ⟨190963, []⟩, 190966⟩⟩,
  ⟨[(0, 613), (11, 32), (2, 113), (15, 121), (4, 0)], 383775, ⟨⟨191582, []⟩, ⟨192193, [192194, 192195]⟩, -192194⟩⟩,
  ⟨[(18, 32), (2, 113), (12, 0)], 384404, ⟨⟨192205, []⟩, ⟨192201, []⟩, 192203⟩⟩,
  ⟨[(0, 121), (32, 0)], 385041, ⟨⟨192820, [192822]⟩, ⟨192219, [192220, 192243, 192819]⟩, -192220⟩⟩,
  ⟨[(28, 112), (4, 0)], 385633, ⟨⟨192820, [192822]⟩, ⟨192812, [192813, 192819]⟩, -192813⟩⟩,
  ⟨[(13, 121), (19, 0)], 386270, ⟨⟨192827, [192832, 192868, 193444]⟩, ⟨193442, []⟩, 192826⟩⟩,
  ⟨[(5, 5), (9, 113), (16, 122), (2, 0)], 387502, ⟨⟨193445, []⟩, ⟨194059, []⟩, -194057⟩⟩,
  ⟨[(32, 0)], 387534, ⟨⟨193468, [193469, 193487, 194063]⟩, ⟨194064, [194066]⟩, 193469⟩⟩,
  ⟨[(23, 112), (9, 0)], 388126, ⟨⟨194061, [194062, 194063]⟩, ⟨194064, [194066]⟩, 194062⟩⟩,
  ⟨[(7, 122), (25, 0)], 388768, ⟨⟨194076, [194077, 194078, 194079, 194113, 194689]⟩, ⟨194689, []⟩, 194079⟩⟩,
  ⟨[(32, 0)], 388800, ⟨⟨194111, [194113, 194689]⟩, ⟨194689, []⟩, 194109⟩⟩,
  ⟨[(7, 112), (13, 620), (12, 0)], 390012, ⟨⟨194698, [194701, 194737, 195313]⟩, ⟨195313, []⟩, 194695⟩⟩,
  ⟨[(32, 0)], 390044, ⟨⟨194730, [194732, 194737, 195313]⟩, ⟨195313, []⟩, 194732⟩⟩,
  ⟨[(11, 112), (15, 122), (6, 0)], 391246, ⟨⟨195314, []⟩, ⟨195933, [195934]⟩, -195934⟩⟩,
  ⟨[(32, 0)], 391278, ⟨⟨195339, [195361, 195937]⟩, ⟨195938, [195939]⟩, 195337⟩⟩,
  ⟨[(27, 112), (5, 0)], 391870, ⟨⟨195932, [195937]⟩, ⟨195938, [195939]⟩, 195930⟩⟩,
  ⟨[(11, 122), (14, 123), (7, 0)], 393127, ⟨⟨196562, [196564, 196566]⟩, ⟨196565, []⟩, 196564⟩⟩,
  ⟨[(7, 122), (23, 122), (2, 0)], 394379, ⟨⟨197185, [197186, 197187, 197194]⟩, ⟨197193, []⟩, 197186⟩⟩,
  ⟨[(11, 123), (21, 0)], 395026, ⟨⟨197204, [197207, 197243, 197819]⟩, ⟨197820, [197822]⟩, 197203⟩⟩,
  ⟨[(3, 5), (9, 113), (18, 123), (2, 0)], 396263, ⟨⟨197822, []⟩, ⟨198443, []⟩, -198441⟩⟩,
  ⟨[(16, 621), (5, 123), (11, 0)], 397531, ⟨⟨199081, [199082]⟩, ⟨198451, []⟩, 199082⟩⟩,
  ⟨[(6, 621), (9, 123), (17, 0)], 398799, ⟨⟨199713, []⟩, ⟨199085, [199087, 199088, 199713]⟩, -199087⟩⟩,
  ⟨[(3, 621), (5, 124), (16, 621), (8, 0)], 400693, ⟨⟨200347, []⟩, ⟨200347, [200348]⟩, -200348⟩⟩,
  ⟨[(1, 124), (19, 123), (12, 0)], 401960, ⟨⟨200978, [200979]⟩, ⟨200982, [200983]⟩, -200983⟩⟩,
  ⟨[(1, 124), (24, 122), (7, 0)], 403222, ⟨⟨201608, [201609, 201610, 201612]⟩, ⟨201612, [201613]⟩, 201609⟩⟩,
  ⟨[(19, 122), (13, 0)], 403864, ⟨⟨202249, []⟩, ⟨201617, []⟩, 202246⟩⟩,
  ⟨[(7, 123), (22, 123), (3, 0)], 405126, ⟨⟨202877, []⟩, ⟨202250, [202251]⟩, 202874⟩⟩,
  ⟨[(18, 122), (14, 0)], 405768, ⟨⟨202884, [202885, 202886]⟩, ⟨202882, [202883, 202884]⟩, 202885⟩⟩,
  ⟨[(5, 633), (15, 621), (6, 633), (6, 0)], 407687, ⟨⟨204162, []⟩, ⟨203523, [203525, 203526, 203535, 204160]⟩, -203525⟩⟩,
  ⟨[(10, 123), (13, 126), (9, 0)], 408964, ⟨⟨204166, []⟩, ⟨204799, [204800]⟩, -204800⟩⟩,
  ⟨[(14, 621), (5, 125), (13, 0)], 410242, ⟨⟨205442, []⟩, ⟨204801, [205441]⟩, -205441⟩⟩,
  ⟨[(16, 123), (12, 126), (4, 0)], 411519, ⟨⟨205445, []⟩, ⟨206075, [206076]⟩, -206076⟩⟩,
  ⟨[(22, 122), (10, 0)], 412161, ⟨⟨206080, [206084]⟩, ⟨206082, []⟩, 206078⟩⟩,
  ⟨[(8, 126), (24, 0)], 412823, ⟨⟨206096, [206097, 206098, 206723]⟩, ⟨206725, [206726]⟩, 206095⟩⟩,
  ⟨[(1, 123), (17, 125), (14, 0)], 414095, ⟨⟨207369, []⟩, ⟨206725, [206726, 206744, 207369]⟩, -206744⟩⟩,
  ⟨[(23, 122), (9, 0)], 414737, ⟨⟨207369, [207371]⟩, ⟨207368, [207369]⟩, 207371⟩⟩,
  ⟨[(4, 126), (28, 0)], 415399, ⟨⟨208014, []⟩, ⟨207383, [207384, 207385, 207388, 208013]⟩, -207384⟩⟩,
  ⟨[(2, 123), (13, 127), (17, 0)], 416681, ⟨⟨208022, [208034, 208659]⟩, ⟨208659, []⟩, 208019⟩⟩,
  ⟨[(11, 123), (13, 127), (8, 0)], 417963, ⟨⟨209303, []⟩, ⟨208662, []⟩, 209300⟩⟩,
  ⟨[(23, 123), (9, 0)], 418610, ⟨⟨209305, [209307]⟩, ⟨209305, [209306]⟩, 209307⟩⟩,
  ⟨[(4, 126), (28, 0)], 419272, ⟨⟨209953, [209954]⟩, ⟨209318, [209325, 209950]⟩, -209315⟩⟩,
  ⟨[(6, 123), (18, 126), (8, 0)], 420549, ⟨⟨209953, [209954]⟩, ⟨210596, [210598]⟩, -210598⟩⟩,
  ⟨[(32, 0)], 420581, ⟨⟨209980, [209982, 210602]⟩, ⟨210601, []⟩, 209976⟩⟩,
  ⟨[(2, 122), (13, 127), (17, 0)], 421858, ⟨⟨210606, [210607, 210626, 211251]⟩, ⟨211251, []⟩, 210607⟩⟩,
  ⟨[(20, 621), (5, 127), (7, 0)], 423146, ⟨⟨211897, []⟩, ⟨211251, []⟩, 211895⟩⟩,
  ⟨[(8, 22), (2, 123), (13, 127), (9, 0)], 424450, ⟨⟨212550, [212551]⟩, ⟨211900, [211901]⟩, 212551⟩⟩,
  ⟨[(29, 621), (3, 0)], 425103, ⟨⟨212552, [212554]⟩, ⟨212551, [212553]⟩, -212553⟩⟩,
  ⟨[(6, 128), (26, 0)], 425775, ⟨⟨213205, [213206]⟩, ⟨212569, [212578, 213203]⟩, -212568⟩⟩,
  ⟨[(9, 123), (23, 0)], 426422, ⟨⟨213210, []⟩, ⟨213213, [213216]⟩, -213212⟩⟩,
  ⟨[(3, 126), (29, 0)], 427084, ⟨⟨213225, [213227, 213232, 213857]⟩, ⟨213857, [213859]⟩, 213227⟩⟩,
  ⟨[(11, 122), (16, 651), (5, 0)], 428377, ⟨⟨213861, [213862, 213863, 213864, 213888, 214513]⟩, ⟨214513, []⟩, 213864⟩⟩,
  ⟨[(29, 122), (3, 0)], 429019, ⟨⟨214507, [214513]⟩, ⟨214513, []⟩, 214504⟩⟩,
  ⟨[(10, 129), (22, 0)], 429696, ⟨⟨215169, []⟩, ⟨214527, [214544, 215169]⟩, -214525⟩⟩,
  ⟨[(22, 122), (10, 0)], 430338, ⟨⟨215169, [215170, 215171]⟩, ⟨215168, [215169]⟩, 215170⟩⟩,
  ⟨[(3, 128), (29, 0)], 431010, ⟨⟨215824, [215826]⟩, ⟨215185, [215198, 215823]⟩, -215184⟩⟩,
  ⟨[(13, 123), (16, 653), (3, 0)], 432310, ⟨⟨216483, []⟩, ⟨215827, [215828, 216482]⟩, -216482⟩⟩,
  ⟨[(30, 123), (2, 0)], 432957, ⟨⟨216483, []⟩, ⟨216473, [216474, 216475, 216482]⟩, -216474⟩⟩,
  ⟨[(11, 130), (21, 0)], 433639, ⟨⟨216497, [216514, 217139]⟩, ⟨217141, [217142]⟩, 216495⟩⟩,
  ⟨[(22, 122), (10, 0)], 434281, ⟨⟨217138, [217139, 217140, 217144]⟩, ⟨217141, [217142]⟩, 217140⟩⟩,
  ⟨[(12, 128), (20, 0)], 434953, ⟨⟨217150, [217151, 217152, 217176, 217801]⟩, ⟨217801, []⟩, 217146⟩⟩,
  ⟨[(32, 0)], 434985, ⟨⟨217185, [217801]⟩, ⟨217801, []⟩, 217183⟩⟩,
  ⟨[(0, 121), (19, 128), (13, 0)], 436262, ⟨⟨218460, [218462]⟩, ⟨217801, [217834, 218459]⟩, -217834⟩⟩,
  ⟨[(10, 21), (2, 123), (16, 657), (4, 0)], 437587, ⟨⟨219123, []⟩, ⟨218463, [218464, 218497, 219122]⟩, -218497⟩⟩
] 380072 baseState380072 = some (437587, baseState437587) := by
  decide +kernel

private def baseState501987 : Walk := ⟨⟨251342, []⟩, ⟨250644, [250647, 250664, 251340]⟩, -250643⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck501987 : Mode.Checkpoint.run [
  ⟨[(32, 0)], 437619, ⟨⟨219123, []⟩, ⟨218496, [218497, 219122]⟩, -218493⟩⟩,
  ⟨[(14, 120), (15, 660), (3, 0)], 438911, ⟨⟨219786, []⟩, ⟨219126, [219784]⟩, -219784⟩⟩,
  ⟨[(11, 21), (2, 123), (13, 131), (6, 0)], 440234, ⟨⟨219790, []⟩, ⟨220445, [220447]⟩, -220447⟩⟩,
  ⟨[(32, 0)], 440266, ⟨⟨219816, [219817, 219822, 220447]⟩, ⟨220448, [220449]⟩, 219817⟩⟩,
  ⟨[(18, 120), (14, 0)], 440898, ⟨⟨220446, [220447, 220448]⟩, ⟨220450, [220451, 220452]⟩, -220451⟩⟩,
  ⟨[(2, 131), (13, 33), (2, 123), (13, 130), (2, 0)], 442883, ⟨⟨221771, []⟩, ⟨221113, [221114]⟩, 221769⟩⟩,
  ⟨[(32, 0)], 442915, ⟨⟨221779, [221780]⟩, ⟨221133, [221134, 221135, 221151, 221776]⟩, -221134⟩⟩,
  ⟨[(17, 621), (9, 130), (6, 0)], 444218, ⟨⟨222439, [222440]⟩, ⟨221780, []⟩, 222440⟩⟩,
  ⟨[(13, 5), (9, 123), (10, 0)], 444890, ⟨⟨222446, [222447, 222448]⟩, ⟨222443, [222445]⟩, 222447⟩⟩,
  ⟨[(3, 131), (14, 5), (10, 123), (5, 0)], 446217, ⟨⟨223104, [223105, 223106, 223111]⟩, ⟨223111, [223113]⟩, 223105⟩⟩,
  ⟨[(12, 131), (20, 0)], 446904, ⟨⟨223782, []⟩, ⟨223119, [223120, 223121, 223122, 223156, 223781]⟩, -223122⟩⟩,
  ⟨[(32, 0)], 446936, ⟨⟨223782, []⟩, ⟨223154, [223156, 223781]⟩, -223152⟩⟩,
  ⟨[(7, 122), (13, 131), (12, 0)], 448233, ⟨⟨224450, [224451]⟩, ⟨223780, [223781, 223788, 223824, 224449]⟩, -223788⟩⟩,
  ⟨[(8, 5), (14, 122), (10, 0)], 448900, ⟨⟨224450, [224451]⟩, ⟨224448, [224449, 224450, 224454]⟩, -224450⟩⟩,
  ⟨[(16, 130), (16, 0)], 449582, ⟨⟨224460, [224494, 225119]⟩, ⟨225121, [225122]⟩, 224459⟩⟩,
  ⟨[(0, 32), (2, 123), (22, 130), (8, 0)], 450911, ⟨⟨225123, [225124]⟩, ⟨225789, []⟩, -225786⟩⟩,
  ⟨[(13, 5), (10, 621), (9, 0)], 451589, ⟨⟨225797, []⟩, ⟨225794, []⟩, 225795⟩⟩,
  ⟨[(0, 132), (21, 32), (2, 123), (9, 0)], 452928, ⟨⟨226465, [226466]⟩, ⟨226462, [226463, 226468]⟩, -226468⟩⟩,
  ⟨[(17, 130), (15, 0)], 453610, ⟨⟨226470, [226472, 226476, 226512, 227137]⟩, ⟨227137, [227139]⟩, 226472⟩⟩,
  ⟨[(32, 0)], 453642, ⟨⟨226503, [226504, 226512, 227137]⟩, ⟨227137, [227139]⟩, 226504⟩⟩,
  ⟨[(13, 122), (16, 671), (3, 0)], 454955, ⟨⟨227141, [227142, 227188, 227813]⟩, ⟨227813, []⟩, 227188⟩⟩,
  ⟨[(32, 0)], 454987, ⟨⟨227174, [227188, 227813]⟩, ⟨227813, []⟩, 227171⟩⟩,
  ⟨[(19, 122), (13, 0)], 455629, ⟨⟨227814, []⟩, ⟨227817, []⟩, 227812⟩⟩,
  ⟨[(0, 133), (32, 0)], 456326, ⟨⟨228489, []⟩, ⟨227837, [227864, 228489]⟩, -227835⟩⟩,
  ⟨[(32, 0)], 456358, ⟨⟨228489, []⟩, ⟨227870, [228489]⟩, -227868⟩⟩,
  ⟨[(0, 122), (13, 132), (19, 0)], 457660, ⟨⟨229164, [229166]⟩, ⟨228490, [228492, 228493, 228496, 228497, 228502, 228538, 229163]⟩, -228496⟩⟩,
  ⟨[(8, 5), (9, 123), (15, 0)], 458332, ⟨⟨229167, []⟩, ⟨229166, [229168]⟩, -229162⟩⟩,
  ⟨[(2, 133), (12, 46), (2, 123), (16, 0)], 459690, ⟨⟨229843, [229844, 229846]⟩, ⟨229847, []⟩, 229844⟩⟩,
  ⟨[(10, 131), (22, 0)], 460377, ⟨⟨230520, [230522]⟩, ⟨229855, [229858, 229894, 230519]⟩, -229852⟩⟩,
  ⟨[(32, 0)], 460409, ⟨⟨230520, [230522]⟩, ⟨229887, [229889, 229894, 230519]⟩, -229889⟩⟩,
  ⟨[(11, 122), (16, 675), (5, 0)], 461726, ⟨⟨231201, []⟩, ⟨230523, [230524, 230526, 230575, 231200]⟩, -230526⟩⟩,
  ⟨[(6, 7), (8, 123), (15, 674), (3, 0)], 463082, ⟨⟨231882, []⟩, ⟨231201, [231880]⟩, -231880⟩⟩,
  ⟨[(5, 672), (6, 675), (10, 672), (6, 677), (5, 0)], 465810, ⟨⟨233246, []⟩, ⟨232563, [232564, 232568, 233244]⟩, -232564⟩⟩,
  ⟨[(5, 672), (6, 677), (11, 133), (10, 0)], 467856, ⟨⟨233929, []⟩, ⟨233929, []⟩, -233926⟩⟩,
  ⟨[(5, 134), (21, 133), (6, 0)], 469223, ⟨⟨234614, []⟩, ⟨234609, [234611, 234614]⟩, -234611⟩⟩,
  ⟨[(6, 134), (20, 133), (6, 0)], 470590, ⟨⟨235292, [235294, 235297]⟩, ⟨235297, [235299]⟩, 235294⟩⟩,
  ⟨[(11, 134), (21, 0)], 471292, ⟨⟨235985, []⟩, ⟨235307, [235310, 235986]⟩, -235305⟩⟩,
  ⟨[(4, 672), (6, 681), (22, 0)], 472677, ⟨⟨236673, []⟩, ⟨236005, [236672]⟩, -236003⟩⟩,
  ⟨[(0, 131), (17, 682), (15, 0)], 474046, ⟨⟨237362, []⟩, ⟨236683, [236684, 236685, 237360]⟩, -236685⟩⟩,
  ⟨[(8, 131), (17, 682), (7, 0)], 475415, ⟨⟨238051, []⟩, ⟨237363, [237365, 237374, 238050]⟩, -237362⟩⟩,
  ⟨[(11, 672), (6, 685), (15, 0)], 476804, ⟨⟨238742, []⟩, ⟨238061, [238063, 238064, 238740]⟩, -238063⟩⟩,
  ⟨[(3, 672), (6, 685), (19, 133), (4, 0)], 478858, ⟨⟨239433, []⟩, ⟨239424, [239425, 239426, 239432]⟩, -239425⟩⟩,
  ⟨[(10, 687), (19, 133), (3, 0)], 480242, ⟨⟨240118, [240125]⟩, ⟨240125, []⟩, 240115⟩⟩,
  ⟨[(12, 136), (20, 0)], 480954, ⟨⟨240136, [240141, 240817]⟩, ⟨240817, [240819]⟩, 240131⟩⟩,
  ⟨[(5, 133), (16, 690), (11, 0)], 482341, ⟨⟨241514, []⟩, ⟨240827, [240836, 241512]⟩, -240826⟩⟩,
  ⟨[(9, 133), (15, 136), (8, 0)], 483718, ⟨⟨241514, []⟩, ⟨242205, [242207]⟩, -242207⟩⟩,
  ⟨[(21, 133), (11, 0)], 484415, ⟨⟨242208, []⟩, ⟨242208, [242209]⟩, 242204⟩⟩,
  ⟨[(5, 136), (27, 0)], 485127, ⟨⟨242222, [242230, 242906]⟩, ⟨242905, []⟩, 242221⟩⟩,
  ⟨[(8, 133), (13, 693), (11, 0)], 486517, ⟨⟨242914, [242926, 243602]⟩, ⟨243603, []⟩, 242913⟩⟩,
  ⟨[(12, 133), (15, 137), (5, 0)], 487899, ⟨⟨244298, []⟩, ⟨243603, []⟩, 244295⟩⟩,
  ⟨[(24, 133), (8, 0)], 488596, ⟨⟨244300, [244302]⟩, ⟨244296, [244299]⟩, -244294⟩⟩,
  ⟨[(9, 695), (23, 0)], 489323, ⟨⟨244322, [244324, 245000]⟩, ⟨245001, []⟩, 244321⟩⟩,
  ⟨[(2, 133), (15, 137), (15, 0)], 490705, ⟨⟨245701, [245702]⟩, ⟨245001, [245003, 245007, 245023, 245699]⟩, -245003⟩⟩,
  ⟨[(25, 132), (7, 0)], 491397, ⟨⟨245701, [245702]⟩, ⟨245694, [245695, 245696, 245699]⟩, -245695⟩⟩,
  ⟨[(9, 137), (15, 22), (2, 133), (6, 0)], 492801, ⟨⟨246403, []⟩, ⟨246398, [246400, 246403]⟩, -246400⟩⟩,
  ⟨[(7, 698), (25, 0)], 493531, ⟨⟨247106, []⟩, ⟨246425, [246428, 247104]⟩, -246424⟩⟩,
  ⟨[(3, 133), (15, 138), (11, 22), (2, 133), (1, 0)], 495605, ⟨⟨247797, [247799, 247807]⟩, ⟨247807, [247809]⟩, 247799⟩⟩,
  ⟨[(16, 138), (14, 22), (2, 0)], 496349, ⟨⟨248513, [248514]⟩, ⟨247836, [248511]⟩, -247834⟩⟩,
  ⟨[(0, 133), (16, 138), (16, 0)], 497736, ⟨⟨249218, [249219]⟩, ⟨248517, [248541, 249217]⟩, -248514⟩⟩,
  ⟨[(29, 132), (3, 0)], 498428, ⟨⟨249218, [249219]⟩, ⟨249210, [249217]⟩, -249207⟩⟩,
  ⟨[(13, 138), (19, 0)], 499150, ⟨⟨249925, []⟩, ⟨249222, [249223, 249224, 249225, 249250, 249926]⟩, -249223⟩⟩,
  ⟨[(2, 21), (2, 133), (13, 703), (15, 0)], 500571, ⟨⟨250633, []⟩, ⟨249937, [249939, 249956, 250632]⟩, -249939⟩⟩,
  ⟨[(31, 130), (1, 0)], 501253, ⟨⟨250633, []⟩, ⟨250620, [250622, 250632]⟩, -250622⟩⟩,
  ⟨[(16, 702), (16, 0)], 501987, ⟨⟨251342, []⟩, ⟨250644, [250647, 250664, 251340]⟩, -250643⟩⟩
] 437587 baseState437587 = some (501987, baseState501987) := by
  decide +kernel

private def baseState576872 : Walk := ⟨⟨288070, [288071, 288076, 288800]⟩, ⟨288801, []⟩, 288076⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck576872 : Mode.Checkpoint.run [
  ⟨[(27, 131), (5, 0)], 502674, ⟨⟨251342, []⟩, ⟨251333, [251340]⟩, -251331⟩⟩,
  ⟨[(12, 702), (14, 21), (2, 133), (4, 0)], 504094, ⟨⟨252051, []⟩, ⟨252043, [252044, 252050]⟩, -252044⟩⟩,
  ⟨[(11, 139), (21, 0)], 504821, ⟨⟨252761, [252762]⟩, ⟨252059, [252083, 252759]⟩, -252057⟩⟩,
  ⟨[(32, 0)], 504853, ⟨⟨252761, [252762]⟩, ⟨252089, [252091, 252092, 252096, 252759]⟩, -252092⟩⟩,
  ⟨[(5, 130), (27, 0)], 505535, ⟨⟨252763, [252764, 252765]⟩, ⟨252771, [252772]⟩, -252770⟩⟩,
  ⟨[(1, 138), (31, 0)], 506257, ⟨⟨252783, [252785, 252797, 253473]⟩, ⟨253473, []⟩, 252779⟩⟩,
  ⟨[(21, 131), (11, 0)], 506944, ⟨⟨253471, [253473]⟩, ⟨253473, [253475]⟩, -253475⟩⟩,
  ⟨[(4, 140), (28, 0)], 507676, ⟨⟨254184, [254186]⟩, ⟨253491, [253507, 254183]⟩, -253489⟩⟩,
  ⟨[(24, 131), (8, 0)], 508363, ⟨⟨254184, [254186]⟩, ⟨254179, [254183]⟩, -254176⟩⟩,
  ⟨[(11, 140), (13, 33), (2, 133), (6, 0)], 509793, ⟨⟨254894, [254896, 254899]⟩, ⟨254899, []⟩, 254896⟩⟩,
  ⟨[(7, 710), (4, 5), (10, 133), (11, 0)], 511225, ⟨⟨255614, []⟩, ⟨255613, []⟩, 255610⟩⟩,
  ⟨[(4, 709), (9, 32), (2, 133), (15, 140), (2, 0)], 513363, ⟨⟨257036, []⟩, ⟨256329, []⟩, 257034⟩⟩,
  ⟨[(17, 5), (9, 133), (6, 0)], 514085, ⟨⟨257046, []⟩, ⟨257040, [257045]⟩, -257037⟩⟩,
  ⟨[(8, 712), (9, 5), (9, 133), (6, 0)], 515519, ⟨⟨257757, [257762]⟩, ⟨257763, []⟩, 257754⟩⟩,
  ⟨[(9, 713), (11, 32), (2, 133), (10, 0)], 516961, ⟨⟨258482, []⟩, ⟨258481, []⟩, -258478⟩⟩,
  ⟨[(5, 141), (22, 32), (2, 133), (3, 0)], 518395, ⟨⟨259195, [259202]⟩, ⟨259201, []⟩, 259192⟩⟩,
  ⟨[(9, 141), (23, 0)], 519132, ⟨⟨259920, [259922]⟩, ⟨259211, [259243, 259919]⟩, -259206⟩⟩,
  ⟨[(32, 0)], 519164, ⟨⟨259920, [259922]⟩, ⟨259241, [259243, 259244, 259248, 259919]⟩, -259244⟩⟩,
  ⟨[(5, 132), (17, 141), (10, 0)], 520561, ⟨⟨259923, []⟩, ⟨260640, []⟩, -260637⟩⟩,
  ⟨[(14, 5), (9, 133), (9, 0)], 521283, ⟨⟨260641, [260643, 260644]⟩, ⟨260642, []⟩, 260643⟩⟩,
  ⟨[(7, 142), (25, 0)], 522025, ⟨⟨260660, [260687, 261363]⟩, ⟨261364, [261366]⟩, 260658⟩⟩,
  ⟨[(32, 0)], 522057, ⟨⟨260693, [261363]⟩, ⟨261364, [261366]⟩, 260691⟩⟩,
  ⟨[(0, 132), (16, 142), (16, 0)], 523459, ⟨⟨261369, [261377, 261413, 262089]⟩, ⟨262089, []⟩, 261366⟩⟩,
  ⟨[(32, 0)], 523491, ⟨⟨261401, [261403, 261413, 262089]⟩, ⟨262089, []⟩, 261403⟩⟩,
  ⟨[(16, 132), (13, 720), (3, 0)], 524903, ⟨⟨262090, [262137, 262813]⟩, ⟨262813, []⟩, 262137⟩⟩,
  ⟨[(32, 0)], 524935, ⟨⟨262120, [262121, 262122, 262137, 262813]⟩, ⟨262813, []⟩, 262121⟩⟩,
  ⟨[(20, 132), (12, 0)], 525627, ⟨⟨262814, []⟩, ⟨262815, []⟩, -262813⟩⟩,
  ⟨[(3, 142), (29, 0)], 526369, ⟨⟨262829, [262833, 262861, 263537]⟩, ⟨263538, [263539]⟩, 262833⟩⟩,
  ⟨[(32, 0)], 526401, ⟨⟨262859, [262861, 262862, 262863, 262866, 263537]⟩, ⟨263538, [263539]⟩, 262863⟩⟩,
  ⟨[(4, 132), (16, 142), (12, 0)], 527803, ⟨⟨263540, []⟩, ⟨264265, []⟩, -264263⟩⟩,
  ⟨[(3, 8), (10, 672), (5, 142), (14, 0)], 529257, ⟨⟨264992, [264994]⟩, ⟨264265, [264990]⟩, -264990⟩⟩,
  ⟨[(2, 46), (2, 133), (16, 143), (12, 0)], 530715, ⟨⟨265722, []⟩, ⟨264993, [265045, 265721]⟩, -265045⟩⟩,
  ⟨[(5, 45), (2, 133), (13, 724), (9, 45), (2, 133), (1, 0)], 532891, ⟨⟨266451, []⟩, ⟨266440, [266442, 266450]⟩, -266442⟩⟩,
  ⟨[(14, 143), (18, 0)], 533638, ⟨⟨267181, [267182]⟩, ⟨266456, [266503, 267179]⟩, -266455⟩⟩,
  ⟨[(0, 45), (2, 133), (16, 143), (14, 0)], 535095, ⟨⟨267913, []⟩, ⟨267182, [267184, 267913]⟩, -267184⟩⟩,
  ⟨[(0, 144), (14, 143), (18, 0)], 536562, ⟨⟨268645, []⟩, ⟨267914, [267916, 267917, 267920, 267921, 268646]⟩, -267920⟩⟩,
  ⟨[(5, 721), (6, 727), (12, 142), (9, 0)], 538752, ⟨⟨269379, []⟩, ⟨269373, [269374, 269378]⟩, -269374⟩⟩,
  ⟨[(8, 729), (9, 725), (6, 730), (9, 0)], 540968, ⟨⟨270120, [270848]⟩, ⟨270849, []⟩, 270116⟩⟩,
  ⟨[(1, 725), (6, 731), (10, 143), (15, 0)], 543171, ⟨⟨271588, []⟩, ⟨271585, []⟩, 271587⟩⟩,
  ⟨[(2, 731), (13, 725), (6, 733), (11, 0)], 545392, ⟨⟨273062, []⟩, ⟨272328, [272329, 272330, 272331, 273060]⟩, -272329⟩⟩,
  ⟨[(2, 725), (6, 733), (15, 725), (6, 735), (3, 0)], 548342, ⟨⟨274542, []⟩, ⟨273801, [274540]⟩, -274540⟩⟩,
  ⟨[(12, 725), (6, 735), (14, 0)], 549834, ⟨⟨275283, []⟩, ⟨274551, [274553, 275282]⟩, -274550⟩⟩,
  ⟨[(2, 143), (17, 737), (13, 0)], 551318, ⟨⟨275293, [275296, 276025]⟩, ⟨276025, []⟩, 275291⟩⟩,
  ⟨[(4, 725), (6, 738), (18, 725), (4, 0)], 553538, ⟨⟨276769, []⟩, ⟨276771, []⟩, -276770⟩⟩,
  ⟨[(2, 739), (18, 143), (12, 0)], 555024, ⟨⟨277512, [277513]⟩, ⟨277513, []⟩, 277510⟩⟩,
  ⟨[(5, 743), (16, 143), (11, 0)], 556514, ⟨⟨278255, [278257, 278258]⟩, ⟨278259, []⟩, 278257⟩⟩,
  ⟨[(6, 741), (20, 143), (6, 0)], 558002, ⟨⟨279006, []⟩, ⟨278996, [278998, 279004]⟩, -278998⟩⟩,
  ⟨[(11, 742), (20, 144), (1, 0)], 559496, ⟨⟨279744, [279752]⟩, ⟨279753, []⟩, 279741⟩⟩,
  ⟨[(12, 746), (19, 143), (1, 0)], 560989, ⟨⟨280488, [280490, 280501]⟩, ⟨280501, []⟩, 280490⟩⟩,
  ⟨[(16, 743), (16, 0)], 561764, ⟨⟨281251, []⟩, ⟨280511, [280512, 280513, 280521, 281250]⟩, -280512⟩⟩,
  ⟨[(7, 144), (13, 748), (12, 0)], 563264, ⟨⟨282002, []⟩, ⟨281261, [281263, 281271, 282000]⟩, -281263⟩⟩,
  ⟨[(8, 144), (13, 748), (11, 0)], 564764, ⟨⟨282753, []⟩, ⟨282011, [282023, 282752]⟩, -282010⟩⟩,
  ⟨[(12, 143), (17, 747), (3, 0)], 566258, ⟨⟨282753, [282776, 283505]⟩, ⟨283505, []⟩, 282776⟩⟩,
  ⟨[(22, 144), (10, 0)], 567010, ⟨⟨283504, [283505, 283506, 283507]⟩, ⟨283505, []⟩, 283507⟩⟩,
  ⟨[(3, 751), (23, 144), (6, 0)], 568513, ⟨⟨284255, [284258]⟩, ⟨284259, []⟩, 284252⟩⟩,
  ⟨[(7, 752), (25, 0)], 569297, ⟨⟨284282, [284284, 284285, 284289, 285013]⟩, ⟨285013, []⟩, 284285⟩⟩,
  ⟨[(5, 142), (17, 749), (10, 0)], 570788, ⟨⟨285769, []⟩, ⟨285018, [285019, 285039, 285768]⟩, -285019⟩⟩,
  ⟨[(32, 0)], 570820, ⟨⟨285769, []⟩, ⟨285051, [285052, 285768]⟩, -285050⟩⟩,
  ⟨[(1, 141), (15, 148), (16, 0)], 572297, ⟨⟨286526, []⟩, ⟨285769, [285770, 285771, 285796, 286525]⟩, -285770⟩⟩,
  ⟨[(30, 142), (2, 0)], 573039, ⟨⟨286526, []⟩, ⟨286512, [286513, 286514, 286525]⟩, -286513⟩⟩,
  ⟨[(14, 752), (18, 0)], 573823, ⟨⟨286539, [286540, 286553, 287282]⟩, ⟨287283, []⟩, 286540⟩⟩,
  ⟨[(18, 142), (14, 0)], 574565, ⟨⟨287284, []⟩, ⟨287283, []⟩, 287283⟩⟩,
  ⟨[(3, 753), (9, 21), (2, 143), (17, 754), (1, 0)], 576840, ⟨⟨288042, []⟩, ⟨288800, []⟩, -288799⟩⟩,
  ⟨[(32, 0)], 576872, ⟨⟨288070, [288071, 288076, 288800]⟩, ⟨288801, []⟩, 288076⟩⟩
] 501987 baseState501987 = some (576872, baseState576872) := by
  decide +kernel

private def baseState660963 : Walk := ⟨⟨330486, []⟩, ⟨330476, [330477, 330478, 330484]⟩, -330477⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck660963 : Mode.Checkpoint.run [
  ⟨[(13, 141), (15, 149), (4, 0)], 578354, ⟨⟨289553, [289554, 289555]⟩, ⟨288801, []⟩, 289554⟩⟩,
  ⟨[(32, 0)], 578386, ⟨⟨289561, [289562]⟩, ⟨288824, [288830, 289559]⟩, -288821⟩⟩,
  ⟨[(19, 141), (13, 0)], 579123, ⟨⟨289563, []⟩, ⟨289562, []⟩, 289561⟩⟩,
  ⟨[(3, 149), (29, 0)], 579900, ⟨⟨290323, []⟩, ⟨289575, [289576, 289577, 289594, 290323]⟩, -289576⟩⟩,
  ⟨[(30, 141), (2, 0)], 580637, ⟨⟨290323, []⟩, ⟨290313, [290314, 290315, 290323]⟩, -290314⟩⟩,
  ⟨[(11, 758), (21, 0)], 581427, ⟨⟨291086, []⟩, ⟨290339, [290340, 290341, 290355, 291084]⟩, -290340⟩⟩,
  ⟨[(22, 142), (10, 0)], 582169, ⟨⟨291086, []⟩, ⟨291085, []⟩, -291082⟩⟩,
  ⟨[(5, 150), (27, 0)], 582951, ⟨⟨291102, [291103, 291118, 291847]⟩, ⟨291847, [291849]⟩, 291103⟩⟩,
  ⟨[(28, 141), (4, 0)], 583688, ⟨⟨291840, [291841, 291847]⟩, ⟨291847, [291849]⟩, 291841⟩⟩,
  ⟨[(13, 150), (19, 0)], 584470, ⟨⟨292613, [292614]⟩, ⟨291855, [291857, 291882, 292611]⟩, -291854⟩⟩,
  ⟨[(32, 0)], 584502, ⟨⟨292613, [292614]⟩, ⟨291888, [291890, 292611]⟩, -291886⟩⟩,
  ⟨[(7, 141), (16, 150), (9, 0)], 585989, ⟨⟨293375, [293376, 293377]⟩, ⟨292614, []⟩, 293376⟩⟩,
  ⟨[(32, 0)], 586021, ⟨⟨293378, [293379]⟩, ⟨292642, [292648, 293377]⟩, -292639⟩⟩,
  ⟨[(19, 141), (13, 0)], 586758, ⟨⟨293380, []⟩, ⟨293380, []⟩, 293378⟩⟩,
  ⟨[(3, 150), (15, 5), (10, 144), (4, 0)], 588285, ⟨⟨294145, []⟩, ⟨294140, [294142, 294146]⟩, -294142⟩⟩,
  ⟨[(9, 150), (16, 5), (7, 0)], 589092, ⟨⟨294912, [294914]⟩, ⟨294177, [294178, 294179, 294181, 294910]⟩, -294178⟩⟩,
  ⟨[(15, 141), (16, 151), (1, 0)], 590584, ⟨⟨295672, [295674]⟩, ⟨294913, []⟩, 295674⟩⟩,
  ⟨[(16, 32), (2, 143), (14, 0)], 591363, ⟨⟨295682, []⟩, ⟨295683, []⟩, -295682⟩⟩,
  ⟨[(2, 764), (9, 32), (2, 143), (17, 765), (2, 0)], 593671, ⟨⟨297222, []⟩, ⟨296451, []⟩, 297221⟩⟩,
  ⟨[(7, 5), (9, 144), (13, 768), (3, 0)], 595216, ⟨⟨297993, []⟩, ⟨297224, [297992]⟩, -297992⟩⟩,
  ⟨[(6, 32), (2, 143), (17, 767), (7, 0)], 596762, ⟨⟨297993, [297994, 297995, 297996, 298000, 298036, 298765]⟩, ⟨298765, []⟩, 297994⟩⟩,
  ⟨[(4, 5), (9, 144), (13, 771), (6, 0)], 598310, ⟨⟨298770, [298773, 298809, 299538]⟩, ⟨299539, []⟩, 298769⟩⟩,
  ⟨[(3, 5), (9, 144), (13, 772), (7, 0)], 599859, ⟨⟨299545, [299548, 299584, 300313]⟩, ⟨300313, []⟩, 299542⟩⟩,
  ⟨[(32, 0)], 599891, ⟨⟨299577, [299579, 299584, 300313]⟩, ⟨300313, []⟩, 299579⟩⟩,
  ⟨[(11, 142), (17, 769), (4, 0)], 601402, ⟨⟨301089, []⟩, ⟨300313, [300359, 301088]⟩, -300359⟩⟩,
  ⟨[(12, 32), (2, 143), (17, 771), (1, 0)], 602952, ⟨⟨301089, []⟩, ⟨301865, []⟩, -301864⟩⟩,
  ⟨[(32, 0)], 602984, ⟨⟨301119, [301136, 301865]⟩, ⟨301865, []⟩, 301117⟩⟩,
  ⟨[(22, 142), (10, 0)], 603726, ⟨⟨301862, [301865]⟩, ⟨301865, []⟩, 301860⟩⟩,
  ⟨[(7, 771), (17, 5), (8, 0)], 604554, ⟨⟨302643, []⟩, ⟨301911, [301913, 302642]⟩, -301908⟩⟩,
  ⟨[(1, 144), (13, 776), (14, 5), (4, 0)], 606107, ⟨⟨303422, []⟩, ⟨302684, [302685, 302691, 303420]⟩, -302685⟩⟩,
  ⟨[(5, 144), (13, 776), (14, 0)], 607635, ⟨⟨304201, []⟩, ⟨303432, [303433, 303435, 303471, 304200]⟩, -303433⟩⟩,
  ⟨[(32, 0)], 607667, ⟨⟨304201, []⟩, ⟨303464, [303465, 303466, 303471, 304200]⟩, -303465⟩⟩,
  ⟨[(10, 142), (17, 775), (4, 8), (1, 0)], 609224, ⟨⟨304241, [304242, 304243, 304252, 304981]⟩, ⟨304981, []⟩, 304242⟩⟩,
  ⟨[(17, 142), (15, 0)], 609966, ⟨⟨304982, []⟩, ⟨304986, []⟩, -304983⟩⟩,
  ⟨[(0, 153), (19, 45), (2, 143), (11, 0)], 611523, ⟨⟨305760, [305762, 305763]⟩, ⟨305763, []⟩, 305762⟩⟩,
  ⟨[(5, 777), (9, 45), (2, 143), (16, 0)], 613092, ⟨⟨306546, []⟩, ⟨306548, []⟩, -306547⟩⟩,
  ⟨[(1, 778), (9, 7), (14, 725), (6, 779), (2, 0)], 615441, ⟨⟨307329, [308113]⟩, ⟨308113, []⟩, 308113⟩⟩,
  ⟨[(1, 781), (6, 780), (4, 781), (6, 781), (3, 155), (12, 0)], 619371, ⟨⟨309684, [309685, 309686, 309687, 309688]⟩, ⟨309685, []⟩, 309688⟩⟩,
  ⟨[(2, 785), (11, 45), (2, 143), (17, 0)], 620948, ⟨⟨310477, []⟩, ⟨310473, []⟩, 310476⟩⟩,
  ⟨[(0, 783), (8, 780), (6, 783), (10, 780), (6, 785), (2, 0)], 624891, ⟨⟨312842, []⟩, ⟨312051, []⟩, 312841⟩⟩,
  ⟨[(8, 780), (6, 785), (11, 154), (7, 0)], 627258, ⟨⟨313633, []⟩, ⟨313624, [313625, 313626, 313632]⟩, -313625⟩⟩,
  ⟨[(10, 787), (12, 780), (6, 788), (4, 0)], 629645, ⟨⟨314426, [314434, 315218]⟩, ⟨315219, []⟩, 314434⟩⟩,
  ⟨[(9, 780), (6, 789), (14, 780), (3, 0)], 632026, ⟨⟨316014, []⟩, ⟨316014, []⟩, -316013⟩⟩,
  ⟨[(3, 790), (15, 780), (6, 791), (8, 0)], 634419, ⟨⟨316814, [316821, 317605]⟩, ⟨317605, []⟩, 316813⟩⟩,
  ⟨[(7, 154), (17, 791), (8, 0)], 636012, ⟨⟨318403, []⟩, ⟨317608, [317609, 317618, 318402]⟩, -317607⟩⟩,
  ⟨[(10, 780), (6, 793), (16, 0)], 637617, ⟨⟨319202, []⟩, ⟨318413, [318414, 318415, 318416, 319200]⟩, -318414⟩⟩,
  ⟨[(2, 780), (6, 793), (19, 154), (5, 0)], 639992, ⟨⟨320001, []⟩, ⟨319992, [320000]⟩, -319989⟩⟩,
  ⟨[(12, 798), (16, 154), (4, 0)], 641592, ⟨⟨320802, []⟩, ⟨320790, [320791, 320800]⟩, -320791⟩⟩,
  ⟨[(13, 796), (19, 0)], 642420, ⟨⟨320817, [320818, 321602]⟩, ⟨321603, []⟩, 320816⟩⟩,
  ⟨[(1, 154), (17, 797), (14, 0)], 644019, ⟨⟨322406, []⟩, ⟨321613, [321620, 322404]⟩, -321610⟩⟩,
  ⟨[(6, 155), (13, 800), (13, 0)], 645626, ⟨⟨323209, []⟩, ⟨322417, [322424, 323208]⟩, -322416⟩⟩,
  ⟨[(7, 154), (17, 799), (8, 0)], 647227, ⟨⟨323214, [323229, 324013]⟩, ⟨324013, []⟩, 323212⟩⟩,
  ⟨[(14, 155), (13, 803), (5, 0)], 648837, ⟨⟨324017, [324018, 324034, 324818]⟩, ⟨324819, []⟩, 324018⟩⟩,
  ⟨[(15, 155), (13, 804), (4, 0)], 650448, ⟨⟨324822, [324825, 324841, 325625]⟩, ⟨325625, []⟩, 324825⟩⟩,
  ⟨[(18, 154), (14, 0)], 651250, ⟨⟨325627, []⟩, ⟨325625, []⟩, 325626⟩⟩,
  ⟨[(3, 801), (26, 155), (3, 0)], 652858, ⟨⟨326433, []⟩, ⟨326426, [326432]⟩, -326424⟩⟩,
  ⟨[(10, 806), (22, 0)], 653696, ⟨⟨327242, []⟩, ⟨326454, [326456, 327240]⟩, -326451⟩⟩,
  ⟨[(1, 155), (13, 806), (18, 0)], 655309, ⟨⟨328051, []⟩, ⟨327257, [327258, 327266, 328050]⟩, -327256⟩⟩,
  ⟨[(13, 153), (17, 805), (2, 0)], 656911, ⟨⟨328051, [328861]⟩, ⟨328861, []⟩, 328861⟩⟩,
  ⟨[(32, 0)], 656943, ⟨⟨328081, [328082, 328085, 328861]⟩, ⟨328861, []⟩, 328085⟩⟩,
  ⟨[(8, 152), (15, 159), (9, 0)], 658530, ⟨⟨328862, []⟩, ⟨329668, [329669, 329670]⟩, -329669⟩⟩,
  ⟨[(32, 0)], 658562, ⟨⟨328887, [328889, 328890, 328894, 329673]⟩, ⟨329673, []⟩, 328890⟩⟩,
  ⟨[(5, 153), (16, 807), (11, 0)], 660166, ⟨⟨330486, []⟩, ⟨329678, [329679, 329680, 329700, 330484]⟩, -329679⟩⟩,
  ⟨[(25, 153), (7, 0)], 660963, ⟨⟨330486, []⟩, ⟨330476, [330477, 330478, 330484]⟩, -330477⟩⟩
] 576872 baseState576872 = some (660963, baseState660963) := by
  decide +kernel

private def baseState745651 : Walk := ⟨⟨372401, [372402, 372403, 372406, 373247]⟩, ⟨373247, [373249]⟩, 372402⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck745651 : Mode.Checkpoint.run [
  ⟨[(10, 808), (9, 21), (2, 154), (11, 0)], 662594, ⟨⟨331295, [331297, 331298]⟩, ⟨331299, []⟩, 331297⟩⟩,
  ⟨[(6, 809), (26, 0)], 663435, ⟨⟨332114, []⟩, ⟨331319, [331320, 331321, 331328, 332112]⟩, -331320⟩⟩,
  ⟨[(20, 152), (12, 0)], 664227, ⟨⟨332114, []⟩, ⟨332115, []⟩, -332113⟩⟩,
  ⟨[(3, 160), (29, 0)], 665059, ⟨⟨332129, [332131, 332143, 332927]⟩, ⟨332928, [332929]⟩, 332131⟩⟩,
  ⟨[(26, 152), (6, 0)], 665851, ⟨⟨332922, [332924, 332927]⟩, ⟨332928, [332929]⟩, 332924⟩⟩,
  ⟨[(10, 160), (22, 0)], 666683, ⟨⟨332938, [332962, 333746]⟩, ⟨333745, []⟩, 332936⟩⟩,
  ⟨[(32, 0)], 666715, ⟨⟨332968, [332970, 332971, 332975, 333746]⟩, ⟨333745, []⟩, 332971⟩⟩,
  ⟨[(5, 152), (13, 813), (14, 0)], 668320, ⟨⟨333757, [333778, 334562]⟩, ⟨334563, []⟩, 333752⟩⟩,
  ⟨[(29, 153), (3, 0)], 669117, ⟨⟨334555, [334562]⟩, ⟨334563, []⟩, 334552⟩⟩,
  ⟨[(12, 161), (20, 0)], 669954, ⟨⟨335380, [335382]⟩, ⟨334571, [334572, 334573, 334595, 335379]⟩, -334572⟩⟩,
  ⟨[(32, 0)], 669986, ⟨⟨335380, [335382]⟩, ⟨334602, [334603, 334604, 334605, 334608, 335379]⟩, -334601⟩⟩,
  ⟨[(3, 152), (17, 161), (12, 0)], 671583, ⟨⟨335383, [336199]⟩, ⟨336200, [336201]⟩, 336199⟩⟩,
  ⟨[(32, 0)], 671615, ⟨⟨335414, [335415, 336199]⟩, ⟨336200, [336201]⟩, 335411⟩⟩,
  ⟨[(14, 152), (16, 161), (2, 0)], 673212, ⟨⟨336202, []⟩, ⟨337012, []⟩, -337010⟩⟩,
  ⟨[(32, 0)], 673244, ⟨⟨336222, [336224, 336236, 337020]⟩, ⟨337020, [337021]⟩, 336224⟩⟩,
  ⟨[(26, 152), (6, 0)], 674036, ⟨⟨337015, [337017, 337020]⟩, ⟨337020, [337021]⟩, 337017⟩⟩,
  ⟨[(10, 161), (15, 5), (7, 0)], 674898, ⟨⟨337055, [337057, 337060, 337844]⟩, ⟨337842, []⟩, 337057⟩⟩,
  ⟨[(3, 155), (13, 162), (11, 5), (5, 0)], 676540, ⟨⟨337875, [337879, 338663]⟩, ⟨338664, [338666]⟩, 337873⟩⟩,
  ⟨[(17, 152), (15, 0)], 677332, ⟨⟨338666, []⟩, ⟨338667, [338668]⟩, -338668⟩⟩,
  ⟨[(1, 162), (17, 32), (2, 154), (12, 0)], 678976, ⟨⟨339486, [339487, 339488, 339489]⟩, ⟨339489, []⟩, 339487⟩⟩,
  ⟨[(4, 819), (9, 32), (2, 154), (17, 0)], 680629, ⟨⟨340314, []⟩, ⟨340317, []⟩, -340316⟩⟩,
  ⟨[(0, 820), (9, 5), (9, 155), (13, 824), (1, 0)], 683105, ⟨⟨341142, []⟩, ⟨341965, []⟩, -341964⟩⟩,
  ⟨[(7, 32), (2, 154), (17, 821), (6, 0)], 684760, ⟨⟨342793, []⟩, ⟨341965, [341968, 341972, 342008, 342792]⟩, -341968⟩⟩,
  ⟨[(6, 5), (9, 155), (13, 826), (4, 0)], 686418, ⟨⟨343622, []⟩, ⟨342796, [342836, 343620]⟩, -342836⟩⟩,
  ⟨[(5, 5), (9, 155), (13, 826), (5, 0)], 688076, ⟨⟨344451, []⟩, ⟨343624, [343630, 343666, 344450]⟩, -343630⟩⟩,
  ⟨[(32, 0)], 688108, ⟨⟨344451, []⟩, ⟨343657, [343666, 344450]⟩, -343654⟩⟩,
  ⟨[(14, 153), (17, 825), (1, 0)], 689730, ⟨⟨344451, []⟩, ⟨345281, []⟩, -345280⟩⟩,
  ⟨[(14, 32), (2, 154), (16, 0)], 690564, ⟨⟨345285, []⟩, ⟨345281, []⟩, 345284⟩⟩,
  ⟨[(1, 825), (31, 0)], 691421, ⟨⟨346113, []⟩, ⟨345306, [345307, 345308, 345328, 346112]⟩, -345307⟩⟩,
  ⟨[(25, 153), (7, 0)], 692218, ⟨⟨346113, []⟩, ⟨346104, [346105, 346106, 346112]⟩, -346105⟩⟩,
  ⟨[(10, 827), (16, 5), (6, 0)], 693102, ⟨⟨346156, [346158, 346161, 346945]⟩, ⟨346945, []⟩, 346158⟩⟩,
  ⟨[(3, 155), (13, 831), (14, 5), (2, 0)], 694765, ⟨⟨346984, [346985, 346986, 346994, 347778]⟩, ⟨347779, []⟩, 346985⟩⟩,
  ⟨[(7, 155), (13, 832), (12, 0)], 696404, ⟨⟨347790, [347793, 347829, 348613]⟩, ⟨348613, []⟩, 347787⟩⟩,
  ⟨[(32, 0)], 696436, ⟨⟨347822, [347824, 347829, 348613]⟩, ⟨348613, []⟩, 347824⟩⟩,
  ⟨[(11, 153), (17, 829), (4, 0)], 698062, ⟨⟨349449, []⟩, ⟨348613, [348664, 349448]⟩, -348664⟩⟩,
  ⟨[(1, 8), (18, 153), (13, 0)], 698899, ⟨⟨349451, [349453]⟩, ⟨349449, []⟩, 349453⟩⟩,
  ⟨[(2, 164), (19, 45), (2, 154), (9, 0)], 700566, ⟨⟨350286, []⟩, ⟨350280, [350281, 350285]⟩, -350281⟩⟩,
  ⟨[(7, 832), (9, 45), (2, 154), (14, 0)], 702245, ⟨⟨351124, []⟩, ⟨351123, []⟩, 351123⟩⟩,
  ⟨[(3, 833), (9, 7), (14, 780), (6, 0)], 703925, ⟨⟨351966, []⟩, ⟨351961, []⟩, 351965⟩⟩,
  ⟨[(0, 833), (19, 6), (9, 155), (4, 0)], 705595, ⟨⟨352801, []⟩, ⟨352794, [352796, 352800]⟩, -352796⟩⟩,
  ⟨[(9, 838), (9, 45), (2, 154), (12, 0)], 707280, ⟨⟨353642, []⟩, ⟨353637, [353638, 353639, 353640]⟩, -353638⟩⟩,
  ⟨[(5, 836), (12, 7), (14, 780), (1, 0)], 708963, ⟨⟨354481, [354482]⟩, ⟨354483, []⟩, 354480⟩⟩,
  ⟨[(5, 837), (3, 166), (16, 166), (8, 0)], 711492, ⟨⟨355326, []⟩, ⟨356167, [356169]⟩, -356169⟩⟩,
  ⟨[(2, 838), (9, 166), (16, 837), (5, 0)], 714029, ⟨⟨357017, []⟩, ⟨357013, [357014]⟩, 357016⟩⟩,
  ⟨[(1, 839), (12, 165), (15, 166), (4, 0)], 716555, ⟨⟨358696, [358697, 358698]⟩, ⟨357859, []⟩, 358697⟩⟩,
  ⟨[(16, 837), (5, 167), (11, 0)], 718259, ⟨⟨358707, [358710, 359551]⟩, ⟨359551, [359553]⟩, 358706⟩⟩,
  ⟨[(3, 166), (17, 167), (12, 0)], 719956, ⟨⟨360402, []⟩, ⟨359554, [359561, 360402]⟩, -359561⟩⟩,
  ⟨[(7, 166), (12, 167), (13, 0)], 721653, ⟨⟨360403, [360411, 361252]⟩, ⟨361250, []⟩, 360402⟩⟩,
  ⟨[(8, 166), (13, 847), (10, 166), (1, 0)], 724192, ⟨⟨362091, [362093, 362101]⟩, ⟨362101, []⟩, 362093⟩⟩,
  ⟨[(14, 167), (18, 0)], 725059, ⟨⟨362104, [362105, 362106, 362112, 362953]⟩, ⟨362953, []⟩, 362105⟩⟩,
  ⟨[(7, 837), (5, 168), (19, 166), (1, 0)], 727598, ⟨⟨363804, [363806]⟩, ⟨363793, [363795, 363803]⟩, -363795⟩⟩,
  ⟨[(16, 168), (16, 0)], 728470, ⟨⟨363811, [363819, 364660]⟩, ⟨364659, []⟩, 363807⟩⟩,
  ⟨[(8, 166), (12, 168), (12, 0)], 730172, ⟨⟨365513, []⟩, ⟨364659, [364673, 365514]⟩, -364673⟩⟩,
  ⟨[(14, 166), (13, 851), (5, 0)], 731885, ⟨⟨366369, []⟩, ⟨365515, [365518, 365527, 366368]⟩, -365518⟩⟩,
  ⟨[(11, 166), (15, 168), (6, 0)], 733587, ⟨⟨367219, [367220]⟩, ⟨366369, []⟩, 367220⟩⟩,
  ⟨[(23, 166), (9, 0)], 734449, ⟨⟨367226, []⟩, ⟨367222, [367223, 367224, 367225]⟩, -367223⟩⟩,
  ⟨[(4, 852), (19, 166), (9, 0)], 736163, ⟨⟨368079, [368080, 368081, 368082]⟩, ⟨368083, []⟩, 368080⟩⟩,
  ⟨[(5, 853), (20, 166), (7, 0)], 737878, ⟨⟨368942, []⟩, ⟨368935, [368936, 368937, 368940]⟩, -368936⟩⟩,
  ⟨[(8, 169), (24, 0)], 738755, ⟨⟨368954, [368961, 369802]⟩, ⟨369801, []⟩, 368953⟩⟩,
  ⟨[(7, 166), (12, 169), (13, 0)], 740462, ⟨⟨370660, [370662]⟩, ⟨369801, [369818, 370659]⟩, -369818⟩⟩,
  ⟨[(16, 166), (16, 0)], 741324, ⟨⟨370663, []⟩, ⟨370663, []⟩, -370662⟩⟩,
  ⟨[(1, 857), (23, 837), (6, 857), (2, 0)], 743907, ⟨⟨371523, [372385]⟩, ⟨372385, []⟩, 372385⟩⟩,
  ⟨[(22, 166), (10, 0)], 744769, ⟨⟨372386, []⟩, ⟨372385, []⟩, 372383⟩⟩,
  ⟨[(5, 170), (27, 0)], 745651, ⟨⟨372401, [372402, 372403, 372406, 373247]⟩, ⟨373247, [373249]⟩, 372402⟩⟩
] 660963 baseState660963 = some (745651, baseState745651) := by
  decide +kernel

private def baseState834478 : Walk := ⟨⟨417691, []⟩, ⟨416789, []⟩, 417689⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck834478 : Mode.Checkpoint.run [
  ⟨[(2, 166), (17, 860), (13, 0)], 747373, ⟨⟨374114, []⟩, ⟨373259, [373271, 374112]⟩, -373258⟩⟩,
  ⟨[(12, 166), (15, 170), (5, 0)], 749085, ⟨⟨374114, []⟩, ⟨374973, []⟩, -374970⟩⟩,
  ⟨[(32, 0)], 749117, ⟨⟨374135, [374136, 374137, 374138, 374141, 374977]⟩, ⟨374978, [374979]⟩, 374134⟩⟩,
  ⟨[(3, 165), (16, 170), (13, 0)], 750824, ⟨⟨374980, [375846]⟩, ⟨375845, []⟩, 375846⟩⟩,
  ⟨[(2, 22), (2, 166), (13, 863), (15, 0)], 752571, ⟨⟨375858, [375871, 376712]⟩, ⟨376713, []⟩, 375857⟩⟩,
  ⟨[(13, 166), (15, 171), (4, 0)], 754288, ⟨⟨377575, [377576, 377577]⟩, ⟨376713, []⟩, 377576⟩⟩,
  ⟨[(7, 22), (2, 166), (17, 171), (6, 0)], 756027, ⟨⟨377583, []⟩, ⟨378445, [378446]⟩, -378446⟩⟩,
  ⟨[(8, 22), (2, 166), (16, 171), (6, 0)], 757766, ⟨⟨378452, []⟩, ⟨379315, [379316]⟩, -379316⟩⟩,
  ⟨[(32, 0)], 757798, ⟨⟨378477, [378479, 379320]⟩, ⟨379320, [379321]⟩, 378475⟩⟩,
  ⟨[(7, 165), (16, 171), (9, 0)], 759510, ⟨⟨379323, []⟩, ⟨380187, [380188, 380189]⟩, -380188⟩⟩,
  ⟨[(12, 21), (2, 166), (13, 869), (5, 0)], 761262, ⟨⟨380196, [380199, 380224, 381065]⟩, ⟨381065, []⟩, 380195⟩⟩,
  ⟨[(32, 0)], 761294, ⟨⟨380228, [380229, 380232, 381065]⟩, ⟨381065, []⟩, 380232⟩⟩,
  ⟨[(8, 163), (17, 867), (7, 0)], 763008, ⟨⟨381066, [381067, 381068, 381072, 381097, 381938]⟩, ⟨381939, []⟩, 381067⟩⟩,
  ⟨[(32, 0)], 763040, ⟨⟨381101, [381105, 381938]⟩, ⟨381939, []⟩, 381105⟩⟩,
  ⟨[(4, 164), (17, 868), (11, 0)], 764760, ⟨⟨381944, [381945, 381946, 381947, 381972, 382813]⟩, ⟨382813, []⟩, 381945⟩⟩,
  ⟨[(2, 21), (2, 166), (15, 172), (13, 0)], 766503, ⟨⟨382814, [382846, 383687]⟩, ⟨383688, [383689]⟩, 382846⟩⟩,
  ⟨[(32, 0)], 766535, ⟨⟨382845, [382846, 382851, 383687]⟩, ⟨383688, [383689]⟩, 382851⟩⟩,
  ⟨[(13, 163), (19, 0)], 767382, ⟨⟨383691, [383692]⟩, ⟨383690, [383691, 383692]⟩, 383689⟩⟩,
  ⟨[(9, 171), (23, 0)], 768269, ⟨⟨384566, []⟩, ⟨383698, [383699, 383700, 383701, 383702, 383704, 383724, 384565]⟩, -383702⟩⟩,
  ⟨[(29, 164), (3, 0)], 769121, ⟨⟨384566, []⟩, ⟨384556, [384565]⟩, -384553⟩⟩,
  ⟨[(12, 173), (20, 0)], 770018, ⟨⟨384574, [384575, 384576, 384600, 385441]⟩, ⟨385441, [385443]⟩, 384576⟩⟩,
  ⟨[(32, 0)], 770050, ⟨⟨384609, [385441]⟩, ⟨385441, [385443]⟩, 384607⟩⟩,
  ⟨[(0, 164), (19, 173), (13, 0)], 771767, ⟨⟨386322, []⟩, ⟨385445, [385480, 386321]⟩, -385444⟩⟩,
  ⟨[(0, 33), (2, 166), (13, 874), (5, 5), (10, 166), (2, 0)], 774391, ⟨⟨387201, []⟩, ⟨387190, [387191, 387200]⟩, -387191⟩⟩,
  ⟨[(13, 875), (8, 32), (2, 166), (9, 0)], 776160, ⟨⟨388079, [388080, 388081]⟩, ⟨388081, []⟩, 388080⟩⟩,
  ⟨[(6, 173), (19, 5), (7, 0)], 777082, ⟨⟨388117, [388118, 388119, 388122, 388963]⟩, ⟨388963, []⟩, 388118⟩⟩,
  ⟨[(2, 166), (14, 877), (9, 5), (7, 0)], 778846, ⟨⟨389846, []⟩, ⟨388998, [388999, 389000, 389003, 389844]⟩, -388999⟩⟩,
  ⟨[(2, 166), (15, 878), (11, 32), (2, 166), (2, 0)], 781448, ⟨⟨390718, [390719, 390720, 390728]⟩, ⟨390729, []⟩, 390719⟩⟩,
  ⟨[(13, 174), (19, 0)], 782350, ⟨⟨391614, []⟩, ⟨390734, [390736, 390737, 390773, 391614]⟩, -390736⟩⟩,
  ⟨[(3, 32), (2, 166), (12, 174), (15, 0)], 784114, ⟨⟨391614, [391616, 391620, 391656, 392497]⟩, ⟨392497, [392499]⟩, 391616⟩⟩,
  ⟨[(32, 0)], 784146, ⟨⟨391647, [391648, 391656, 392497]⟩, ⟨392497, [392499]⟩, 391648⟩⟩,
  ⟨[(13, 165), (17, 174), (2, 0)], 785873, ⟨⟨393375, []⟩, ⟨392500, []⟩, 393373⟩⟩,
  ⟨[(22, 5), (9, 166), (1, 0)], 786760, ⟨⟨393385, []⟩, ⟨393376, [393386]⟩, -393373⟩⟩,
  ⟨[(15, 174), (17, 0)], 787662, ⟨⟨394272, [394274]⟩, ⟨393387, [393389, 393393, 393429, 394270]⟩, -393389⟩⟩,
  ⟨[(32, 0)], 787694, ⟨⟨394272, [394274]⟩, ⟨393420, [393421, 393429, 394270]⟩, -393421⟩⟩,
  ⟨[(13, 165), (16, 175), (3, 0)], 789426, ⟨⟨395155, []⟩, ⟨394273, []⟩, 395152⟩⟩,
  ⟨[(32, 0)], 789458, ⟨⟨395162, []⟩, ⟨394296, [394320, 395161]⟩, -394293⟩⟩,
  ⟨[(29, 165), (3, 0)], 790315, ⟨⟨395162, []⟩, ⟨395154, [395161]⟩, -395151⟩⟩,
  ⟨[(10, 884), (22, 0)], 791231, ⟨⟨396051, []⟩, ⟨395179, [395181, 395209, 396050]⟩, -395178⟩⟩,
  ⟨[(32, 0)], 791263, ⟨⟨396051, []⟩, ⟨395212, [395214, 396050]⟩, -395208⟩⟩,
  ⟨[(2, 165), (15, 175), (15, 0)], 792995, ⟨⟨396941, [396942]⟩, ⟨396051, [396053, 396062, 396098, 396939]⟩, -396053⟩⟩,
  ⟨[(32, 0)], 793027, ⟨⟨396941, [396942]⟩, ⟨396084, [396085, 396098, 396939]⟩, -396085⟩⟩,
  ⟨[(18, 165), (14, 0)], 793884, ⟨⟨396943, [396945]⟩, ⟨396942, []⟩, 396945⟩⟩,
  ⟨[(2, 175), (15, 8), (10, 837), (5, 0)], 795668, ⟨⟨397833, []⟩, ⟨397837, []⟩, -397834⟩⟩,
  ⟨[(0, 176), (11, 46), (2, 166), (16, 176), (3, 0)], 798336, ⟨⟨398726, []⟩, ⟨399612, []⟩, -399609⟩⟩,
  ⟨[(14, 45), (2, 166), (13, 890), (3, 0)], 800133, ⟨⟨399620, [399672, 400513]⟩, ⟨400513, []⟩, 399672⟩⟩,
  ⟨[(5, 45), (2, 166), (15, 176), (10, 0)], 801920, ⟨⟨400514, []⟩, ⟨401408, []⟩, -401405⟩⟩,
  ⟨[(8, 45), (2, 166), (16, 176), (6, 0)], 803707, ⟨⟨401410, []⟩, ⟨402298, [402299]⟩, -402299⟩⟩,
  ⟨[(23, 6), (9, 0)], 803769, ⟨⟨401463, [401464, 401465, 402306]⟩, ⟨402305, []⟩, 401464⟩⟩,
  ⟨[(0, 166), (16, 176), (16, 0)], 805511, ⟨⟨402307, [402310, 402314, 402363, 403204]⟩, ⟨403202, []⟩, 402310⟩⟩,
  ⟨[(6, 7), (14, 836), (7, 893), (5, 0)], 807307, ⟨⟨403203, [403204, 403207, 403211, 403260, 404101]⟩, ⟨404101, []⟩, 403207⟩⟩,
  ⟨[(7, 7), (11, 166), (14, 0)], 808204, ⟨⟨404105, []⟩, ⟨404101, []⟩, 404104⟩⟩,
  ⟨[(1, 893), (14, 7), (14, 837), (3, 0)], 810001, ⟨⟨405002, []⟩, ⟨405001, []⟩, 405001⟩⟩,
  ⟨[(3, 895), (14, 7), (14, 837), (1, 0)], 811800, ⟨⟨405902, []⟩, ⟨405899, [405900]⟩, -405898⟩⟩,
  ⟨[(5, 895), (4, 178), (14, 178), (9, 0)], 814507, ⟨⟨406807, []⟩, ⟨407701, [407702]⟩, -407702⟩⟩,
  ⟨[(12, 7), (14, 837), (6, 0)], 815411, ⟨⟨407705, []⟩, ⟨407708, []⟩, -407704⟩⟩,
  ⟨[(2, 900), (4, 897), (6, 899), (8, 896), (6, 478)], 819507, ⟨⟨409996, []⟩, ⟨409513, []⟩, 409995⟩⟩,
  ⟨[(0, 421), (10, 896), (6, 901), (10, 896), (6, 0)], 822653, ⟨⟨411330, []⟩, ⟨411325, []⟩, 411329⟩⟩,
  ⟨[(0, 901), (11, 178), (13, 180), (8, 0)], 825376, ⟨⟨412237, []⟩, ⟨413141, []⟩, -413138⟩⟩,
  ⟨[(3, 178), (19, 178), (10, 0)], 827188, ⟨⟨414048, []⟩, ⟨413141, [413142]⟩, 414045⟩⟩,
  ⟨[(12, 178), (16, 179), (4, 0)], 829005, ⟨⟨414050, [414052]⟩, ⟨414954, [414955, 414956]⟩, -414955⟩⟩,
  ⟨[(14, 178), (17, 907), (1, 0)], 830834, ⟨⟨414963, [414965]⟩, ⟨415872, []⟩, -415871⟩⟩,
  ⟨[(19, 176), (13, 0)], 831746, ⟨⟨415871, [415872, 415873, 415874, 415875]⟩, ⟨415873, []⟩, 415875⟩⟩,
  ⟨[(2, 910), (12, 178), (13, 180), (5, 0)], 834478, ⟨⟨417691, []⟩, ⟨416789, []⟩, 417689⟩⟩
] 745651 baseState745651 = some (834478, baseState834478) := by
  decide +kernel

private def baseState909180 : Walk := ⟨⟨454120, [454121, 454122, 454157, 455057]⟩, ⟨455057, [455059]⟩, 454122⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck909180 : Mode.Checkpoint.run [
  ⟨[(18, 178), (14, 0)], 835400, ⟨⟨417699, [417700, 417701]⟩, ⟨417700, [417701]⟩, 417701⟩⟩,
  ⟨[(8, 179), (24, 0)], 836327, ⟨⟨418614, []⟩, ⟨417714, [418613]⟩, -417710⟩⟩,
  ⟨[(1, 896), (5, 180), (26, 0)], 838155, ⟨⟨418625, [418628, 418629, 419529]⟩, ⟨419529, []⟩, 418624⟩⟩,
  ⟨[(3, 178), (12, 181), (17, 0)], 839982, ⟨⟨420445, []⟩, ⟨419534, [419535, 419536, 419537, 419546, 420446]⟩, -419535⟩⟩,
  ⟨[(9, 178), (13, 180), (10, 0)], 841804, ⟨⟨421360, []⟩, ⟨420445, [420446]⟩, 421358⟩⟩,
  ⟨[(20, 178), (12, 0)], 842726, ⟨⟨421363, [421364]⟩, ⟨421363, [421365]⟩, -421359⟩⟩,
  ⟨[(5, 180), (27, 0)], 843658, ⟨⟨421375, [421376, 421377, 421382, 422282]⟩, ⟨422281, []⟩, 421376⟩⟩,
  ⟨[(10, 177), (13, 181), (9, 0)], 845480, ⟨⟨422281, [422282]⟩, ⟨423199, [423200]⟩, -423200⟩⟩,
  ⟨[(21, 178), (11, 0)], 846402, ⟨⟨423199, [423201]⟩, ⟨423204, []⟩, -423201⟩⟩,
  ⟨[(2, 182), (28, 178), (2, 0)], 848234, ⟨⟨424122, []⟩, ⟨424112, [424113, 424121]⟩, -424113⟩⟩,
  ⟨[(11, 182), (21, 0)], 849176, ⟨⟨424134, [424144, 425044]⟩, ⟨425042, []⟩, 424133⟩⟩,
  ⟨[(10, 177), (18, 182), (4, 0)], 851003, ⟨⟨425043, [425044]⟩, ⟨425960, [425961]⟩, -425961⟩⟩,
  ⟨[(25, 178), (7, 0)], 851925, ⟨⟨425959, [425960, 425963]⟩, ⟨425965, [425966]⟩, 425960⟩⟩,
  ⟨[(11, 181), (21, 0)], 852862, ⟨⟨426889, []⟩, ⟨425968, [425969, 425970, 425971, 425973, 425974, 425989, 426889]⟩, -425967⟩⟩,
  ⟨[(21, 177), (11, 0)], 853779, ⟨⟨426892, []⟩, ⟨426888, [426889]⟩, 426889⟩⟩,
  ⟨[(2, 182), (30, 0)], 854721, ⟨⟨427814, []⟩, ⟨426905, [426906, 426907, 426913, 427813]⟩, -426906⟩⟩,
  ⟨[(7, 896), (5, 182), (15, 22), (2, 178), (3, 0)], 857471, ⟨⟨428733, [428739]⟩, ⟨428739, []⟩, 428730⟩⟩,
  ⟨[(10, 182), (22, 0)], 858413, ⟨⟨428748, [428763, 429663]⟩, ⟨429664, [429666]⟩, 428745⟩⟩,
  ⟨[(16, 896), (9, 183), (7, 0)], 860256, ⟨⟨429667, []⟩, ⟨430589, [430590, 430591]⟩, -430590⟩⟩,
  ⟨[(28, 178), (4, 0)], 861178, ⟨⟨430585, [430586, 430591]⟩, ⟨430592, [430593]⟩, 430586⟩⟩,
  ⟨[(22, 181), (10, 0)], 862115, ⟨⟨431520, []⟩, ⟨430597, []⟩, 431518⟩⟩,
  ⟨[(30, 177), (2, 0)], 863032, ⟨⟨431520, [431522]⟩, ⟨431510, [431511, 431512, 431519]⟩, -431511⟩⟩,
  ⟨[(14, 925), (18, 0)], 863989, ⟨⟨432451, []⟩, ⟨431538, [431550, 432450]⟩, -431536⟩⟩,
  ⟨[(17, 177), (13, 184), (2, 0)], 865826, ⟨⟨432455, []⟩, ⟨433371, [433372, 433373]⟩, -433372⟩⟩,
  ⟨[(32, 0)], 865858, ⟨⟨432475, [432476, 432477, 432482, 433382]⟩, ⟨433381, []⟩, 432476⟩⟩,
  ⟨[(10, 177), (13, 183), (9, 0)], 867690, ⟨⟨433381, [433382]⟩, ⟨434309, [434310]⟩, -434310⟩⟩,
  ⟨[(32, 0)], 867722, ⟨⟨433410, [433411, 434311]⟩, ⟨434311, [434313]⟩, 433409⟩⟩,
  ⟨[(1, 178), (16, 929), (15, 0)], 869573, ⟨⟨434328, [434345, 435245]⟩, ⟨435245, []⟩, 434327⟩⟩,
  ⟨[(17, 178), (13, 184), (2, 0)], 871415, ⟨⟨436166, [436167, 436168]⟩, ⟨435249, []⟩, 436167⟩⟩,
  ⟨[(32, 0)], 871447, ⟨⟨436179, [436180]⟩, ⟨435267, [435276, 436176]⟩, -435264⟩⟩,
  ⟨[(14, 177), (18, 0)], 872364, ⟨⟨436184, [436188]⟩, ⟨436180, [436181]⟩, 436188⟩⟩,
  ⟨[(4, 183), (28, 0)], 873311, ⟨⟨437114, []⟩, ⟨436197, [436213, 437113]⟩, -436195⟩⟩,
  ⟨[(24, 176), (8, 0)], 874223, ⟨⟨437114, []⟩, ⟨437110, [437113]⟩, -437107⟩⟩,
  ⟨[(11, 183), (21, 0)], 875170, ⟨⟨437119, [437120, 437121, 437122, 437147, 438047]⟩, ⟨438047, [438049]⟩, 437120⟩⟩,
  ⟨[(2, 21), (2, 178), (16, 933), (12, 0)], 877046, ⟨⟨438058, [438060, 438061, 438065, 438085, 438985]⟩, ⟨438985, []⟩, 438061⟩⟩,
  ⟨[(32, 0)], 877078, ⟨⟨438091, [438093, 438094, 438098, 438985]⟩, ⟨438985, []⟩, 438094⟩⟩,
  ⟨[(5, 175), (15, 935), (12, 0)], 878920, ⟨⟨438994, [438995, 438996, 438997, 439022, 439922]⟩, ⟨439923, []⟩, 438995⟩⟩,
  ⟨[(2, 21), (2, 178), (13, 186), (15, 0)], 880793, ⟨⟨440861, [440862]⟩, ⟨439927, [439928, 439929, 439930, 439934, 439959, 440859]⟩, -439928⟩⟩,
  ⟨[(32, 0)], 880825, ⟨⟨440861, [440862]⟩, ⟨439963, [439964, 440859]⟩, -439958⟩⟩,
  ⟨[(9, 175), (16, 186), (7, 0)], 882662, ⟨⟨440866, []⟩, ⟨441798, []⟩, -441796⟩⟩,
  ⟨[(6, 33), (2, 178), (13, 185), (11, 0)], 884542, ⟨⟨441801, [441802]⟩, ⟨442741, [442742]⟩, -442742⟩⟩,
  ⟨[(32, 0)], 884574, ⟨⟨441831, [441833, 441839, 442739]⟩, ⟨442741, [442742]⟩, 441833⟩⟩,
  ⟨[(8, 896), (9, 185), (15, 0)], 886427, ⟨⟨442743, [442747, 442783, 443683]⟩, ⟨443683, []⟩, 442747⟩⟩,
  ⟨[(4, 5), (9, 178), (13, 186), (6, 0)], 888304, ⟨⟨444619, [444621]⟩, ⟨443686, []⟩, 444621⟩⟩,
  ⟨[(8, 5), (10, 178), (14, 0)], 889251, ⟨⟨444627, []⟩, ⟨444622, [444623, 444624, 444625, 444628]⟩, -444621⟩⟩,
  ⟨[(3, 186), (29, 0)], 890213, ⟨⟨444642, [444643, 444644, 444669, 445569]⟩, ⟨445569, []⟩, 444643⟩⟩,
  ⟨[(30, 177), (2, 0)], 891130, ⟨⟨445560, [445561, 445562, 445569]⟩, ⟨445569, []⟩, 445561⟩⟩,
  ⟨[(11, 186), (20, 5), (1, 0)], 892117, ⟨⟨445603, [445604, 445612, 446512]⟩, ⟨446512, [446513]⟩, 445604⟩⟩,
  ⟨[(13, 177), (19, 0)], 893034, ⟨⟨446516, [446517, 446518, 446519]⟩, ⟨446517, []⟩, 446519⟩⟩,
  ⟨[(7, 184), (21, 32), (2, 178), (2, 0)], 894908, ⟨⟨447459, [447460]⟩, ⟨447447, [447448, 447449, 447456]⟩, -447448⟩⟩,
  ⟨[(20, 185), (12, 0)], 895865, ⟨⟨448404, [448406]⟩, ⟨447460, [447461, 448403]⟩, -448403⟩⟩,
  ⟨[(9, 5), (10, 896), (9, 187), (4, 0)], 897753, ⟨⟨448407, []⟩, ⟨449347, [449348]⟩, -449348⟩⟩,
  ⟨[(17, 32), (2, 178), (13, 0)], 898707, ⟨⟨449350, [449351, 449352, 449356]⟩, ⟨449354, [449355, 449356]⟩, -449355⟩⟩,
  ⟨[(13, 185), (19, 0)], 899664, ⟨⟨450300, [450302]⟩, ⟨449362, [449363, 449399, 450299]⟩, -449360⟩⟩,
  ⟨[(32, 0)], 899696, ⟨⟨450300, [450302]⟩, ⟨449395, [449399, 450299]⟩, -449392⟩⟩,
  ⟨[(9, 177), (16, 945), (7, 0)], 901558, ⟨⟨451251, []⟩, ⟨450303, [450304, 450305, 450306, 450314, 450350, 451250]⟩, -450306⟩⟩,
  ⟨[(32, 0)], 901590, ⟨⟨451251, []⟩, ⟨450338, [450340, 450350, 451250]⟩, -450340⟩⟩,
  ⟨[(16, 177), (13, 188), (3, 0)], 903447, ⟨⟨451255, []⟩, ⟨452194, []⟩, -452191⟩⟩,
  ⟨[(32, 0)], 903479, ⟨⟨451278, [451302, 452202]⟩, ⟨452201, []⟩, 451275⟩⟩,
  ⟨[(29, 177), (3, 0)], 904396, ⟨⟨452196, [452202]⟩, ⟨452201, []⟩, 452193⟩⟩,
  ⟨[(10, 187), (22, 0)], 905363, ⟨⟨452207, [452208, 452209, 452210, 452215, 452251, 453151]⟩, ⟨453151, [453153]⟩, 452203⟩⟩,
  ⟨[(5, 5), (9, 178), (17, 188), (1, 0)], 907250, ⟨⟨454097, [454099]⟩, ⟨453154, []⟩, 454099⟩⟩,
  ⟨[(11, 46), (2, 178), (19, 0)], 908218, ⟨⟨454110, []⟩, ⟨454107, [454108, 454109, 454110]⟩, -454110⟩⟩,
  ⟨[(7, 186), (25, 0)], 909180, ⟨⟨454120, [454121, 454122, 454157, 455057]⟩, ⟨455057, [455059]⟩, 454122⟩⟩
] 834478 baseState834478 = some (909180, baseState909180) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseCheck1000001 : Mode.Checkpoint.run [
  ⟨[(32, 0)], 909212, ⟨⟨454153, [454154, 454157, 455057]⟩, ⟨455057, [455059]⟩, 454154⟩⟩,
  ⟨[(8, 177), (16, 951), (8, 0)], 911080, ⟨⟨455061, [455062, 455063, 455064, 455065, 455066, 455067, 455113, 456013]⟩, ⟨456013, []⟩, 455065⟩⟩,
  ⟨[(2, 7), (8, 178), (15, 949), (7, 0)], 912986, ⟨⟨456016, [456019, 456068, 456968]⟩, ⟨456969, []⟩, 456014⟩⟩,
  ⟨[(4, 45), (2, 178), (13, 189), (13, 0)], 914898, ⟨⟨457924, [457926]⟩, ⟨456973, [457023, 457923]⟩, -457023⟩⟩,
  ⟨[(1, 8), (10, 896), (9, 189), (12, 0)], 916811, ⟨⟨457927, [457932, 457981, 458881]⟩, ⟨458882, [458883]⟩, 457932⟩⟩,
  ⟨[(6, 45), (2, 178), (24, 0)], 917778, ⟨⟨458892, [458894]⟩, ⟨458887, []⟩, 458891⟩⟩,
  ⟨[(2, 187), (18, 45), (2, 178), (10, 0)], 919680, ⟨⟨459840, [459842]⟩, ⟨459838, [459839, 459840, 459844]⟩, -459840⟩⟩,
  ⟨[(6, 955), (13, 7), (11, 178), (2, 0)], 921592, ⟨⟨460801, []⟩, ⟨460791, [460792, 460800]⟩, -460792⟩⟩,
  ⟨[(13, 954), (16, 45), (2, 178), (1, 0)], 923513, ⟨⟨461762, []⟩, ⟨461751, [461753, 461760]⟩, -461753⟩⟩,
  ⟨[(12, 190), (20, 0)], 924495, ⟨⟨461771, [461772, 461773, 461821, 462721]⟩, ⟨462721, [462723]⟩, 461773⟩⟩,
  ⟨[(8, 6), (9, 178), (15, 0)], 925447, ⟨⟨462724, [462726]⟩, ⟨462724, []⟩, 462720⟩⟩,
  ⟨[(2, 190), (23, 45), (2, 178), (5, 0)], 927364, ⟨⟨463685, [463686]⟩, ⟨463679, [463683]⟩, -463677⟩⟩,
  ⟨[(21, 188), (11, 0)], 928336, ⟨⟨463690, []⟩, ⟨464647, [464649]⟩, -464649⟩⟩,
  ⟨[(12, 45), (2, 178), (16, 961), (2, 0)], 930264, ⟨⟨464651, [464652, 465613]⟩, ⟨465613, []⟩, 465613⟩⟩,
  ⟨[(15, 45), (2, 178), (13, 191), (2, 0)], 932186, ⟨⟨466569, [466570, 466571]⟩, ⟨465617, []⟩, 466570⟩⟩,
  ⟨[(10, 190), (14, 962), (8, 0)], 934130, ⟨⟨467546, []⟩, ⟨466585, [467544]⟩, -466584⟩⟩,
  ⟨[(0, 957), (6, 961), (18, 188), (8, 0)], 937020, ⟨⟨468513, []⟩, ⟨468508, [468512]⟩, -468505⟩⟩,
  ⟨[(9, 962), (18, 188), (5, 0)], 938954, ⟨⟨469482, []⟩, ⟨469473, [469480]⟩, -469471⟩⟩,
  ⟨[(12, 962), (13, 957), (6, 965), (1, 0)], 941870, ⟨⟨471421, []⟩, ⟨470451, []⟩, 471420⟩⟩,
  ⟨[(12, 957), (6, 965), (14, 0)], 943824, ⟨⟨472393, []⟩, ⟨471432, [472392]⟩, -471428⟩⟩,
  ⟨[(1, 957), (6, 967), (15, 957), (6, 967), (4, 0)], 947704, ⟨⟨474339, []⟩, ⟨473365, [473377, 474338]⟩, -473377⟩⟩,
  ⟨[(12, 190), (15, 192), (5, 0)], 949646, ⟨⟨475309, []⟩, ⟨474339, []⟩, 475306⟩⟩,
  ⟨[(21, 190), (11, 0)], 950628, ⟨⟨475314, []⟩, ⟨475315, [475316]⟩, -475316⟩⟩,
  ⟨[(1, 192), (25, 190), (6, 0)], 952570, ⟨⟨476282, [476284, 476287]⟩, ⟨476287, [476289]⟩, 476284⟩⟩,
  ⟨[(11, 192), (21, 0)], 953562, ⟨⟨477265, []⟩, ⟨476295, [476296, 476297, 476305, 477266]⟩, -476297⟩⟩,
  ⟨[(8, 190), (15, 192), (9, 0)], 955504, ⟨⟨478237, [478238, 478239]⟩, ⟨477267, []⟩, 478238⟩⟩,
  ⟨[(18, 190), (14, 0)], 956486, ⟨⟨478245, []⟩, ⟨478243, []⟩, 478242⟩⟩,
  ⟨[(2, 193), (28, 190), (2, 0)], 958433, ⟨⟨479222, []⟩, ⟨479211, [479212, 479221]⟩, -479212⟩⟩,
  ⟨[(12, 974), (20, 0)], 959439, ⟨⟨479237, [479238, 479239, 480200]⟩, ⟨480201, []⟩, 479238⟩⟩,
  ⟨[(0, 190), (15, 975), (17, 0)], 961396, ⟨⟨481182, []⟩, ⟨480214, [480219, 481180]⟩, -480211⟩⟩,
  ⟨[(6, 957), (6, 975), (20, 0)], 963360, ⟨⟨482163, []⟩, ⟨481196, [481198, 481201, 482162]⟩, -481198⟩⟩,
  ⟨[(3, 190), (15, 977), (14, 0)], 965319, ⟨⟨482174, [482184, 483145]⟩, ⟨483145, []⟩, 482173⟩⟩,
  ⟨[(10, 190), (15, 194), (7, 0)], 967271, ⟨⟨483146, []⟩, ⟨484127, []⟩, -484125⟩⟩,
  ⟨[(22, 190), (10, 0)], 968253, ⟨⟨484124, [484125, 484126, 484127]⟩, ⟨484127, [484129]⟩, 484125⟩⟩,
  ⟨[(7, 980), (25, 0)], 969265, ⟨⟨485114, []⟩, ⟨484152, [485112]⟩, -484150⟩⟩,
  ⟨[(0, 190), (15, 194), (17, 0)], 971217, ⟨⟨485117, [485120, 485136, 486097]⟩, ⟨486098, [486099]⟩, 485114⟩⟩,
  ⟨[(23, 189), (9, 0)], 972194, ⟨⟨486095, [486096, 486097]⟩, ⟨486098, [486099]⟩, 486096⟩⟩,
  ⟨[(7, 194), (15, 22), (2, 190), (8, 0)], 974168, ⟨⟨487084, [487086]⟩, ⟨487085, []⟩, 487081⟩⟩,
  ⟨[(5, 983), (27, 0)], 975183, ⟨⟨487110, [487111, 488072]⟩, ⟨488073, []⟩, 487109⟩⟩,
  ⟨[(1, 190), (15, 195), (11, 22), (2, 190), (3, 0)], 978112, ⟨⟨489060, [489062]⟩, ⟨489052, [489059]⟩, -489049⟩⟩,
  ⟨[(14, 195), (14, 22), (2, 190), (2, 0)], 980091, ⟨⟨490039, [490040, 490041, 490049]⟩, ⟨490050, [490051]⟩, 490040⟩⟩,
  ⟨[(14, 195), (18, 0)], 981098, ⟨⟨490057, [490079, 491040]⟩, ⟨491040, [491041]⟩, 490055⟩⟩,
  ⟨[(27, 189), (5, 0)], 982075, ⟨⟨491035, [491040]⟩, ⟨491040, [491041]⟩, 491033⟩⟩,
  ⟨[(11, 195), (21, 0)], 983082, ⟨⟨491050, [491073, 492034]⟩, ⟨492032, []⟩, 491049⟩⟩,
  ⟨[(0, 21), (2, 190), (13, 989), (17, 0)], 985074, ⟨⟨492048, [492049, 492064, 493025]⟩, ⟨493025, []⟩, 492049⟩⟩,
  ⟨[(28, 187), (4, 0)], 986041, ⟨⟨493016, [493017, 493025]⟩, ⟨493025, []⟩, 493017⟩⟩,
  ⟨[(13, 987), (19, 0)], 987060, ⟨⟨493041, [493057, 494018]⟩, ⟨494019, []⟩, 493039⟩⟩,
  ⟨[(24, 188), (8, 0)], 988032, ⟨⟨494014, [494018]⟩, ⟨494019, []⟩, 494011⟩⟩,
  ⟨[(9, 988), (13, 21), (2, 190), (8, 0)], 990023, ⟨⟨495011, [495013]⟩, ⟨495013, []⟩, 495008⟩⟩,
  ⟨[(7, 196), (25, 0)], 991035, ⟨⟨495025, [495026, 495046, 496007]⟩, ⟨496008, [496009]⟩, 495026⟩⟩,
  ⟨[(32, 0)], 991067, ⟨⟨495058, [495059, 496007]⟩, ⟨496008, [496009]⟩, 495057⟩⟩,
  ⟨[(1, 187), (28, 195), (3, 0)], 993009, ⟨⟨496999, []⟩, ⟨496010, [496011, 496012]⟩, 496996⟩⟩,
  ⟨[(32, 0)], 993041, ⟨⟨497006, []⟩, ⟨496033, [496034, 496035, 496044, 497005]⟩, -496034⟩⟩,
  ⟨[(17, 188), (15, 0)], 994013, ⟨⟨497009, []⟩, ⟨497006, []⟩, -497004⟩⟩,
  ⟨[(0, 197), (32, 0)], 995030, ⟨⟨497027, [497028, 497040, 498001]⟩, ⟨498001, [498003]⟩, 497028⟩⟩,
  ⟨[(20, 188), (12, 0)], 996002, ⟨⟨497999, [498001, 498002, 498006]⟩, ⟨498001, [498003]⟩, 498002⟩⟩,
  ⟨[(7, 197), (13, 33), (2, 190), (10, 0)], 998002, ⟨⟨499002, []⟩, ⟨499002, []⟩, -498999⟩⟩,
  ⟨[(3, 994), (5, 5), (10, 190), (12, 0)], 1000001, ⟨⟨500001, []⟩, ⟨500002, []⟩, -500001⟩⟩
] 909180 baseState909180 = some (1000001, baseEnd) := by
  decide +kernel

theorem base_segment : Segment SquareBounds 0 Walk.initial 1000001 baseEnd :=
  ((show Segment SquareBounds 0 Walk.initial 0 Walk.initial from .nil _ _)
    |>.extendCheckpoint baseCheck3669
    |>.extendCheckpoint baseCheck16262
    |>.extendCheckpoint baseCheck37633
    |>.extendCheckpoint baseCheck62504
    |>.extendCheckpoint baseCheck94857
    |>.extendCheckpoint baseCheck127088
    |>.extendCheckpoint baseCheck167274
    |>.extendCheckpoint baseCheck210676
    |>.extendCheckpoint baseCheck263170
    |>.extendCheckpoint baseCheck317550
    |>.extendCheckpoint baseCheck380072
    |>.extendCheckpoint baseCheck437587
    |>.extendCheckpoint baseCheck501987
    |>.extendCheckpoint baseCheck576872
    |>.extendCheckpoint baseCheck660963
    |>.extendCheckpoint baseCheck745651
    |>.extendCheckpoint baseCheck834478
    |>.extendCheckpoint baseCheck909180
    |>.extendCheckpoint baseCheck1000001)

end A379059

/- CalcoliBassi.lean -/

namespace A379059.Mode

/-- Occupancy on the nonnegative axis, with cached minimum and mass. -/
private structure LowState where
  p : ℕ
  mass : ℕ
  visited : ℕ

private def visitedAt (visited i : ℕ) : Bool :=
  visited.testBit i

private theorem visitedAt_eq (visited i : ℕ) : visitedAt visited i = visited.testBit i := rfl

private theorem visitedAt_or (a b i : ℕ) :
    visitedAt (a ||| b) i = (visitedAt a i || visitedAt b i) := by
  simp only [visitedAt_eq, Nat.testBit_or]

private theorem visitedAt_single (j i : ℕ) : visitedAt (2^j) i = decide (j = i) := by
  rw [visitedAt_eq, Nat.testBit_two_pow]

private theorem markFree_eq_or (a j : ℕ) (hf : visitedAt a j = false) :
    a + 2^j = a ||| 2^j := by
  have hbit : a.testBit j = false := (visitedAt_eq a j).symm.trans hf
  have hparity := Nat.mod_two_eq_zero_iff_testBit_zero.mpr
    ((Nat.testBit_add a 0 j).symm.trans (by simpa using hbit))
  have hdiv : (a / 2^j + 1) / 2 = (a / 2^j) / 2 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  rcases lt_trichotomy i j with hi | rfl | hi
  · rw [Nat.add_comm a, Nat.testBit_two_pow_add_gt hi]
    simp [ne_of_gt hi]
  · rw [Nat.add_comm a, Nat.testBit_two_pow_add_eq, hbit]
    simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = (k+1)+j := ⟨i-j-1, by omega⟩
    have hne : j ≠ i := by omega
    simp only [hne, decide_false, Bool.or_false]
    rw [hk, Nat.testBit_add (a + 2^j), Nat.testBit_add a,
      Nat.add_div_right _ (Nat.two_pow_pos _), Nat.testBit_add_one, Nat.testBit_add_one, hdiv]

private def markList : List ℤ → ℕ
  | [] => 0
  | w :: ws => (2^w.toNat) ||| markList ws

private def LowState.free (t : LowState) (w : ℤ) : Bool :=
  if w < 0 then false else !visitedAt t.visited w.toNat

private def LowState.candidate (t : LowState) (x : ℤ) : Option ℤ :=
  let downStart := rootFast (x-(t.p : ℤ)).toNat
  match seek (fun i => t.free (Side.lower x (downStart-i))) downStart 0 with
  | some i => some (Side.lower x (downStart-i))
  | none =>
    let upStart := rootFast ((t.p : ℤ)-x-1).toNat + 1
    (seek (fun i => t.free (Side.upper x i)) (t.mass-t.p+1) upStart).map (Side.upper x)

private def LowState.add (t : LowState) (w : ℤ) : Option LowState :=
  let visited := t.visited + 2^w.toNat
  (seek (fun i => !visitedAt visited i) (t.mass-t.p+2) t.p).map fun p =>
    ⟨p, t.mass+1, visited⟩

private def LowState.maybePeriodic (t : LowState) (x : ℤ) : Bool :=
  let v := x-(t.p : ℤ)
  let extra := t.visited >>> t.p
  modes.any (fun u => v == u.v && extra == markList u.extra)

/-- Replay the given number of steps and check the periodic state at the end. -/
private def lowRun (ceiling discrepancy : ℤ) : ℕ → LowState → ℤ → Bool
  | 0, t, x => t.maybePeriodic x
  | fuel+1, t, x =>
    match t.candidate x with
    | none => false
    | some z =>
      if z ≤ ceiling ∧ |(t.mass : ℤ)-z| ≤ discrepancy then
        match t.add z with
        | none => false
        | some u => lowRun ceiling discrepancy fuel u z
      else false

private def lowLength (word z : ℕ) : ℕ :=
  (word >>> (7*z)) % 128

private def lowFast (e : List ℤ) (z word : ℕ) : Bool :=
  let w : ℤ := z
  if w ∈ e then true
  else
    match (⟨0,e.length,markList e⟩ : LowState).add w with
    | none => false
    | some t => lowRun (w+40) 35 (lowLength word z) t w

private structure LowState.Agrees (t : LowState) (s : Side) : Prop where
  normal : s.Normal
  sorted : s.extra.Pairwise (· ≤ ·)
  p : (t.p : ℤ) = s.p
  mass : (t.mass : ℤ) = s.mass
  visited : ∀ i : ℕ, visitedAt t.visited i = true ↔ s.occupied i

private theorem LowState.Agrees.free_eq {t : LowState} {s : Side} (h : t.Agrees s) (w : ℤ) :
    t.free w = !decide (s.occupied w) := by
  by_cases hw : w < 0
  · have ho : s.occupied w := Or.inl (by have := h.p; omega)
    simp [LowState.free, hw, ho]
  · have he := h.visited w.toNat
    have hc : (w.toNat : ℤ) = w := by omega
    rw [hc] at he
    by_cases ho : s.occupied w
    · simp [LowState.free, hw, ho, he.mpr ho]
    · have hnot : visitedAt t.visited w.toNat = false := by
        cases hh : visitedAt t.visited w.toNat <;> simp_all
      simp [LowState.free, hw, ho, hnot]

private theorem LowState.Agrees.candidate_eq {t : LowState} {s : Side}
    (h : t.Agrees s) (x : ℤ) : t.candidate x = s.candidate x := by
  have hlen : t.mass-t.p = s.extra.length := by
    have hp := h.p
    have hm := h.mass
    unfold Side.mass at hm
    omega
  simp only [LowState.candidate, Side.candidate, Side.down, Side.up, Side.downStart, Side.upStart,
    h.p, hlen, h.free_eq]
  rfl

private theorem LowState.Agrees.add {t u : LowState} {s : Side} {z : ℤ}
    (h : t.Agrees s) (hz : ¬ s.occupied z) (hu : t.add z = some u) : u.Agrees (s.add z) := by
  obtain ⟨hp, hn, hm, ho⟩ := Side.add_spec h.normal hz
  have hge : s.p ≤ z := by
    by_contra hl
    exact hz (Or.inl (by omega))
  have hz0 : 0 ≤ z := by have := h.p; omega
  let bits := t.visited + 2^z.toNat
  have hfree : visitedAt t.visited z.toNat = false := by
    have hcast : (z.toNat : ℤ) = z := by omega
    have he := h.visited z.toNat
    rw [hcast] at he
    cases hbit : visitedAt t.visited z.toNat <;> simp_all
  have hbits (i : ℕ) : visitedAt bits i = true ↔ (s.add z).occupied i := by
    have he : z.toNat = i ↔ (i : ℤ) = z := by omega
    simp [bits, markFree_eq_or _ _ hfree, visitedAt_or, visitedAt_single, ho, h.visited, he, or_comm]
  change ((seek (fun i => !visitedAt bits i) (t.mass-t.p+2) t.p).map
    (fun p => LowState.mk p (t.mass+1) bits)) = some u at hu
  cases hs : seek (fun i => !visitedAt bits i) (t.mass-t.p+2) t.p with
  | none => simp [hs] at hu
  | some j =>
    simp [hs] at hu
    subst u
    obtain ⟨hl, _, hj, hprev⟩ := seek_spec hs
    have hp' : (j : ℤ) = (s.add z).p := by
      have hfree : ¬ (s.add z).occupied j := by
        intro hocc
        simp [(hbits j).mpr hocc] at hj
      have hle : (s.add z).p ≤ (j : ℤ) := by
        by_contra hh
        exact hfree (Or.inl (by omega))
      by_contra hne
      let k := (s.add z).p.toNat
      have hsk : (k : ℤ) = (s.add z).p := by have := h.p; dsimp [k]; omega
      have hf := hprev k (by have := h.p; omega) (by omega)
      have ht : visitedAt bits k = true := by cases hv : visitedAt bits k <;> simp_all
      have hx := (hbits k).mp ht
      rw [hsk] at hx
      exact Side.not_occupied_p hn hx
    refine ⟨hn, Side.add_pairwise h.sorted _, hp', ?_, hbits⟩
    have := h.mass
    simp only [Nat.cast_add, Nat.cast_one]
    omega

private theorem markList_spec {e : List ℤ} (he : ∀ w ∈ e, 0 ≤ w) (i : ℕ) :
    visitedAt (markList e) i = true ↔ (i : ℤ) ∈ e := by
  induction e with
  | nil => simp [markList, visitedAt_eq]
  | cons w ws ih =>
    have hw := he w (by simp)
    have hws : ∀ z ∈ ws, 0 ≤ z := fun z hz => he z (by simp [hz])
    have heq : w.toNat = i ↔ (i : ℤ) = w := by omega
    simp [markList, visitedAt_or, visitedAt_single, ih hws, heq]

private theorem lowInitial {e : List ℤ} (he : (⟨0,e⟩ : Side).Normal)
    (hs : e.Pairwise (· ≤ ·)) :
    (⟨0,e.length,markList e⟩ : LowState).Agrees ⟨0,e⟩ := by
  refine ⟨he, hs, rfl, by simp [Side.mass], fun i => ?_⟩
  have hp (w : ℤ) (hw : w ∈ e) : 0 ≤ w := le_of_lt (he.2 w hw)
  simpa [Side.occupied, show ¬ (i : ℤ) < 0 by omega] using markList_spec hp i

private def validExtra (e : List ℤ) : Prop :=
  e.Nodup ∧ e.Pairwise (· ≤ ·) ∧ ∀ z ∈ e, 0 ≤ z

private instance (e : List ℤ) : Decidable (validExtra e) := by
  unfold validExtra
  infer_instance

private theorem markList_injective {e f : List ℤ} (he : validExtra e) (hf : validExtra f)
    (h : markList e = markList f) : e = f := by
  have hm : e.Perm f := (List.perm_ext_iff_of_nodup he.1 hf.1).mpr fun w => by
    by_cases hw : 0 ≤ w
    · have hcast : (w.toNat : ℤ) = w := by omega
      rw [← hcast, ← markList_spec he.2.2, ← markList_spec hf.2.2, h]
    · have hne : w ∉ e := fun hm => hw (he.2.2 w hm)
      have hnf : w ∉ f := fun hm => hw (hf.2.2 w hm)
      simp [hne, hnf]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) he.2.1 hf.2.1 hm

private theorem validModeExtras : modes.all (fun u => decide (validExtra u.extra)) = true := by
  decide +kernel

private theorem LowState.Agrees.periodic_iff {t : LowState} {s : Side}
    (h : t.Agrees s) (x : ℤ) : t.maybePeriodic x = true ↔ Periodic s x := by
  let e := (read s x).extra
  have hpos (w : ℤ) (hw : w ∈ e) : 0 ≤ w := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    have := h.normal.2 z hz
    omega
  have hvalid : validExtra e := by
    refine ⟨h.normal.1.map (fun a b hab => by omega), ?_, hpos⟩
    simpa only [e, read, List.pairwise_map] using
      h.sorted.imp (fun {a b} hab => show a-s.p ≤ b-s.p by omega)
  have hmask : t.visited / 2^t.p = markList e := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.testBit_add, ← visitedAt_eq, ← visitedAt_eq]
    apply Bool.eq_iff_iff.mpr
    rw [h.visited, markList_spec hpos]
    simp only [Side.occupied, Nat.cast_add, e, read, List.mem_map]
    rw [or_iff_right (by have := h.p; omega : ¬ (i : ℤ) + (t.p : ℤ) < s.p)]
    constructor
    · intro hi
      exact ⟨(i : ℤ) + (t.p : ℤ), hi, by have := h.p; omega⟩
    · rintro ⟨w, hw, he⟩
      convert hw using 1
      have := h.p
      omega
  simp only [LowState.maybePeriodic, Nat.shiftRight_eq_div_pow, List.any_eq_true, hmask, Bool.and_eq_true,
    beq_iff_eq, h.p, Periodic]
  constructor
  · rintro ⟨u, hu, hv, he⟩
    have hup := all_mem (P := fun u : Mode => validExtra u.extra) validModeExtras hu
    have heq : e = u.extra := markList_injective hvalid hup he
    have hur : read s x = u := by
      cases u
      simp only [e, read] at hv heq ⊢
      congr
    exact hur ▸ hu
  · intro hu
    exact ⟨read s x, hu, rfl, rfl⟩

private theorem lowRun_sound {ceiling discrepancy : ℤ} {fuel fuel' : ℕ}
    {t : LowState} {s : Side} {x : ℤ} (ht : t.Agrees s) (hfu : fuel < fuel')
    (h : lowRun ceiling discrepancy fuel t x = true) :
    (oneSide ceiling discrepancy fuel' s x).isSome = true := by
  induction fuel generalizing fuel' t s x with
  | zero =>
    cases fuel' with
    | zero => omega
    | succ k =>
      have hp := (ht.periodic_iff x).mp (show t.maybePeriodic x = true from h)
      simp [oneSide, hp]
  | succ fuel ih =>
    cases fuel' with
    | zero => omega
    | succ k =>
      by_cases hp : Periodic s x
      · simp [oneSide, hp]
      · cases hc : t.candidate x with
        | none => simp [lowRun, hc] at h
        | some z =>
          have hc' : s.candidate x = some z := (ht.candidate_eq x).symm.trans hc
          by_cases hz : z ≤ ceiling ∧ |(t.mass : ℤ)-z| ≤ discrepancy
          · cases ha : t.add z with
            | none => simp [lowRun, hc, hz, ha] at h
            | some u =>
              have hh : lowRun ceiling discrepancy fuel u z = true := by
                simpa [lowRun, hc, hz, ha] using h
              have ht' := ht.add (Side.candidate_spec hc').1 ha
              have hz' : z ≤ ceiling ∧ |s.mass-z| ≤ discrepancy := ht.mass ▸ hz
              simpa [oneSide, hp, hc', hz'] using
                ih (fuel' := k) ht' (by omega) hh
          · simp [lowRun, hc, hz] at h

private theorem lowFast_sound {e : List ℤ} {z word : ℕ}
    (he : (⟨0,e⟩ : Side).Normal) (hs : e.Pairwise (· ≤ ·))
    (hz : z < 64)
    (h : lowFast e z word = true) : lowCheck e z = true := by
  by_cases hm : (z : ℤ) ∈ e
  · simp [lowCheck, hm]
  · cases ha : (⟨0,e.length,markList e⟩ : LowState).add (z : ℤ) with
    | none => simp [lowFast, hm, ha] at h
    | some t =>
      have hf : ¬ (⟨0,e⟩ : Side).occupied z := by simp [Side.occupied, hm]
      have ht := (lowInitial he hs).add hf ha
      have hh : lowRun ((z : ℤ)+40) 35 (lowLength word z) t z = true := by
        simpa [lowFast, hm, ha] using h
      have hlen : lowLength word z < 300 :=
        (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)
      simpa [lowCheck, hm, hz] using lowRun_sound ht hlen hh

private theorem profile_limits : profiles.all (fun e =>
    decide (e.length ≤ 12) && e.all (fun w => decide (w ≤ (e.length : ℤ) + 7))) = true := by
  decide +kernel

/-- In the upper part of the small catalogue, one downward square suffices
unless its remainder is in the profile. The second remainder exceeds every
profile entry. -/
private theorem lowLarge {e : List ℤ} (he : e ∈ profiles) {z : ℕ}
    (hlo : 64 ≤ z) (hhi : z < 256) : lowCheck e z = true := by
  by_cases hf : (z : ℤ) ∈ e
  · simp [lowCheck, hf]
  let s : Side := ⟨0,e⟩
  let r := z.sqrt
  let w := Side.lower (z : ℤ) r
  let v := Side.lower (z : ℤ) (r-1)
  let test := fun i : ℕ => !decide (s.occupied (Side.lower (z : ℤ) (r-i)))
  have hrmin : 8 ≤ r := Nat.le_sqrt.mpr (by simpa using hlo)
  have hrmax : r < 16 := Nat.sqrt_lt.mpr (by simpa using hhi)
  have hr : r = (r-2)+2 := by omega
  have hstart : s.downStart (z : ℤ) = r := by
    simp [s, r, Side.downStart, rootFast_eq]
  have hlimit := Bool.and_eq_true_iff.mp (List.all_eq_true.mp profile_limits e he)
  have hlen : e.length ≤ 12 := of_decide_eq_true hlimit.1
  have hsquare : (r : ℤ)^2 ≤ (z : ℤ) := by
    exact_mod_cast (show r^2 ≤ z from Nat.sqrt_le' z)
  have hupper : (z : ℤ) ≤ (r : ℤ)*(r : ℤ)+(r : ℤ)+(r : ℤ) := by
    exact_mod_cast (show z ≤ r*r+r+r from Nat.sqrt_le_add z)
  have hwlo : 0 ≤ w := by
    simpa only [w, Side.lower, sub_nonneg] using hsquare
  have hwhi : w ≤ 2*(r : ℤ) := by
    dsimp only [w, Side.lower]
    rw [pow_two]
    omega
  have hw0 : Side.lower (z : ℤ) (r-0) = w := by simp only [Nat.sub_zero, w]
  have finish {i : ℕ} (h : seek test r 0 = some i)
      (hw : let y := Side.lower (z : ℤ) (r-i)
            0 ≤ y ∧ y < 64 ∧ y+40 < (z : ℤ) ∧ |s.mass-y| ≤ 36) :
      lowCheck e z = true := by
    have hc : s.candidate (z : ℤ) = some (Side.lower (z : ℤ) (r-i)) := by
      simp only [Side.candidate, Side.down, hstart]
      change (match seek test r 0 with
        | some j => some (Side.lower (z : ℤ) (r-j))
        | none => (s.up (z : ℤ)).map (Side.upper (z : ℤ))) = _
      rw [h]
    simp only [lowCheck, if_neg hf, if_neg (show ¬ z < 64 by omega)]
    change (match s.candidate (z : ℤ) with
      | none => false
      | some y => decide (0 ≤ y ∧ y < 64 ∧ y+40 < (z : ℤ) ∧ |s.mass-y| ≤ 36)) = true
    rw [hc]
    exact decide_eq_true hw
  by_cases hw : w ∈ e
  · have hsmall := profile_range he hw
    have hd : w ≤ (e.length : ℤ)+7 :=
      of_decide_eq_true (List.all_eq_true.mp hlimit.2 w hw)
    have hdif : v = w + 2*(r : ℤ)-1 := by
      have hcast : ((r-1 : ℕ) : ℤ) = (r : ℤ)-1 := by omega
      dsimp only [v, w, Side.lower]
      rw [hcast]
      ring
    have hv : ¬ s.occupied v := by
      rintro (hv | hv)
      · change v < 0 at hv
        omega
      · change v ∈ e at hv
        have := (profile_range he hv).2
        omega
    have ht0 : test 0 = false := by
      have ho : s.occupied w := .inr hw
      change (!decide (s.occupied (Side.lower (z : ℤ) (r-0)))) = false
      rw [hw0]
      simp [ho]
    have ht1 : test 1 = true := by
      change (!decide (s.occupied v)) = true
      simp [hv]
    have h49 : (49 : ℤ) ≤ ((r-1 : ℕ) : ℤ)^2 := by
      calc
        (49 : ℤ) = ((7 : ℕ) : ℤ)^2 := by norm_num
        _ ≤ _ := Side.sq_le_sq (by omega)
    apply finish (i := 1)
    · conv_lhs => arg 2; rw [hr]
      simp [seek, ht0, ht1]
    · change 0 ≤ v ∧ v < 64 ∧ v+40 < (z : ℤ) ∧ |s.mass-v| ≤ 36
      refine ⟨by omega, by omega, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · dsimp only [v, Side.lower]
        omega
      · simp only [s, Side.mass]
        omega
      · simp only [s, Side.mass]
        omega
  · have ho : ¬ s.occupied w := by
      exact fun h => h.elim (not_lt_of_ge hwlo) hw
    have ht0 : test 0 = true := by
      change (!decide (s.occupied (Side.lower (z : ℤ) (r-0)))) = true
      rw [hw0]
      simp [ho]
    have h64 : (64 : ℤ) ≤ (r : ℤ)^2 := by
      calc
        (64 : ℤ) = ((8 : ℕ) : ℤ)^2 := by norm_num
        _ ≤ _ := Side.sq_le_sq hrmin
    apply finish (i := 0)
    · conv_lhs => arg 2; rw [hr]
      simp [seek, ht0]
    · change 0 ≤ w ∧ w < 64 ∧ w+40 < (z : ℤ) ∧ |s.mass-w| ≤ 36
      refine ⟨hwlo, by omega, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · dsimp only [w, Side.lower]
        omega
      · simp only [s, Side.mass]
        omega
      · simp only [s, Side.mass]
        omega

private def validProfile (e : List ℤ) : Prop :=
  (⟨0,e⟩ : Side).Normal ∧ e.Pairwise (· ≤ ·)

private instance (e : List ℤ) : Decidable (validProfile e) := by
  unfold validProfile Side.Normal
  infer_instance

private theorem profiles_valid : profiles.all (fun e => decide (validProfile e)) = true := by
  decide +kernel

/-- Each profile gives 64 lengths in a word, seven bits per starting value. -/
private def lowLengths : List (List ℤ × ℕ) :=
  [
   ([], 366191499685828789637332070364972209353631387215012740594590018178643853050914290287634173821515252308414159255255888318179182657929216),
   ([1], 360470786210427193412142005421068735941161491398108954210974074317000496595161437365608547320861941748319120816306603544337615687909376),
   ([1, 2], 343388365664850724784721999232883563291674410580522903976611421062413996782166713075403317788715080247976209659328260849652785116872704),
   ([1, 2, 3], 349024507087661730726453589938518345827487368861819252675681287995259608448503111869064478401045078802292846816859604393439115719213057),
   ([1, 2, 3, 4], 332163569610784393618653699036358542030483493160727724700299087363109798063629560355321551076499803276139623809348002514830286303264773),
   ([1, 2, 3, 4, 5, 6], 331807953018713482454366586243218206746076773965970938633274911346416862283356028605663967176119068210392483402276162455063972051681281),
   ([1, 2, 3, 4, 5, 6, 7], 314772321274555831026917404720462924844783350402810152693993761703342876945431466128253276599141458720515921964348159099472820108787713),
   ([1, 2, 3, 4, 6], 326443240901688470201062726350211581945975278760451676415539348951472401103470801500640222552069592741468624747995362476456818503581705),
   ([1, 2, 3, 6], 343257004811180812862156859486285894963137725024564207243720064117404559409230345160096328266368884151551071075127645037880864975880194),
   ([1, 2, 3, 6, 7], 326440760556232176010618799025224520937983665781027900674810225217369620473736274325390852804055475108081076248496873536410237263675394),
   ([1, 2, 3, 6, 7, 8, 11], 326353762523437101221776402262119139141040469130814397604123760632097585197728983184620607725991949797024074456162992312058955159306244),
   ([1, 2, 4], 349022081170910923382681621010987493409831765411677748132522582375750732463467134147319562979388294450241298769274639221344919017750542),
   ([1, 2, 4, 5, 6], 326218600397314827685780967083307073329166987356374578296229358308818900072234907159673178133535879050639431400164955964542297843957765),
   ([1, 2, 4, 11], 343520755290495064136137916367634064059240726189503112613630273955044939792905017108677796404820534125822202036709078919279528170749975),
   ([1, 2, 6], 337887055925439676001287101640440588640121997574075770605219882910532427303070689467579717882198898052565595013481481630408413781426187),
   ([1, 3, 7], 337667652295542085320364228750726580994807873559611565816751811648332702563535696562686183995381189286236198328596876484120316697722889),
   ([1, 4, 5], 349021734417968830271136188724199616717674368165363202048486621292178495898779363151249536726355202595361074950071993441284740652187655),
   ([1, 4, 6], 337889520024454003258734692686552129656702014661173556612288671399143886808883100464522243777029322246262358404815029101785323030478859),
   ([1, 5], 354789588693539756318492965956932713431484823087792551524880023984840885764662229942534333139058749345171394757973114885067019894521860),
   ([1, 6], 354700858122632675497623535863311111737123926932672271498141851335643710153908598238480713989703763670773552514372852454225499453063185),
   ([1, 6, 10], 349024512503032226898562087767120215721837830613781810521657595445314591587972818219364164444343875829547508662093590770319906436218889),
   ([2], 349466409654759713127363123152169010980329826936604823785194444263955099825066913790048234381975009099216339470225882537135312356769793),
   ([2, 3, 4, 7], 331942102640113738123065724172742435519913501634714512590284926138533887801920650478759799412339307893175158641335348842517101627311747),
   ([2, 3, 4, 7, 8, 12], 354922676774400664577178188766697720645086856264186415392106228622774640295718944812135961654178754116015938093269079159843930031260430),
   ([2, 4], 343388365516784516775247519593180693024948399782191634696552595459808038953196024264303664889835184388734717571769410740816664328144778),
   ([2, 4, 8], 337665228811477313966435772516435175857143308039915595794785000682182904465684691606921206582607585403840467177385290052231548423373706),
   ([3], 400172648955916694817282855420770975819293251981016159990266504697038791953742042936311499657513408581311689788570282494963998573774082)
  ]

private theorem lowLengths_profiles : lowLengths.map Prod.fst = profiles := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem low_catalogue_fast : lowLengths.all (fun entry =>
    (List.range 64).all (fun z => lowFast entry.1 z entry.2)) = true := by
  simp only [lowLengths, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem all_low : profiles.all (fun e => (List.range 256).all (lowCheck e)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply List.all_eq_true.mpr
  intro z hz
  by_cases hlo : z < 64
  · have hv := all_mem (P := validProfile) profiles_valid he
    have hm : e ∈ lowLengths.map Prod.fst := by rwa [lowLengths_profiles]
    obtain ⟨⟨e',word⟩, hmem, hEq⟩ := List.mem_map.mp hm
    change e' = e at hEq
    subst e'
    have hchecked := List.all_eq_true.mp low_catalogue_fast (e,word) hmem
    exact lowFast_sound hv.1 hv.2 hlo (List.all_eq_true.mp hchecked z (List.mem_range.mpr hlo))
  · exact lowLarge he (by omega) (List.mem_range.mp hz)

end A379059.Mode

/- CalcoliLocali.lean -/

namespace A379059

private theorem seek_first {f : ℕ → Bool} {fuel start j : ℕ}
    (hl : start ≤ j) (hu : j < start+fuel) (hj : f j = true)
    (hprev : ∀ k, start ≤ k → k < j → f k = false) :
    seek f fuel start = some j := by
  induction fuel generalizing start with
  | zero => omega
  | succ n ih =>
    by_cases h : start = j
    · subst start
      simp [seek, hj]
    · have hfalse := hprev start le_rfl (by omega)
      rw [seek, hfalse]
      exact ih (by omega) (by omega) (fun k hk => hprev k (by omega))

/-- Marking a greater modulus as visited leaves the least candidate unchanged. -/
private theorem candidate_before_extra {s : Side} {x z b : ℤ}
    (hc : s.candidate x = some z) (hzb : z < b) :
    (s.withExtras [b]).candidate x = some z := by
  let t := s.withExtras [b]
  have hfree (w : ℤ) :
      (!decide (t.occupied w)) = ((!decide (s.occupied w)) && w != b) := by
    by_cases hw : s.occupied w <;> by_cases he : w = b <;>
      simp [t, Side.occupied_withExtras, hw, he]
  have hl : t.extra.length = s.extra.length + 1 := by simp [t, Side.withExtras]
  have hd : t.downStart x = s.downStart x := rfl
  have hu : t.upStart x = s.upStart x := rfl
  have preserve {f : ℕ → ℤ} {n m k j : ℕ}
      (h : seek (fun i => !decide (s.occupied (f i))) n k = some j)
      (hm : n ≤ m) (hj : f j = z) :
      seek (fun i => !decide (t.occupied (f i))) m k = some j := by
    obtain ⟨hl, hh, hf, hp⟩ := seek_spec h
    exact seek_first hl (by omega) (by rw [hfree, hf, hj]; simp [ne_of_lt hzb])
      (fun i hi hi' => by simp [hfree, hp i hi hi'])
  change t.candidate x = some z
  cases hdown : s.down x with
  | some i =>
    have hz : Side.lower x (s.downStart x-i) = z := by
      simpa [Side.candidate, hdown] using hc
    have hh : t.down x = some i := by
      unfold Side.down at hdown ⊢
      rw [hd]
      exact preserve hdown le_rfl hz
    simpa [Side.candidate, hh, hd] using hz
  | none =>
    have hh : t.down x = none := by
      unfold Side.down at hdown ⊢
      rw [hd]
      cases he : seek (fun i => !decide (t.occupied (Side.lower x (s.downStart x-i))))
          (s.downStart x) 0 with
      | none => rfl
      | some i =>
        obtain ⟨h₁, h₂, h₃, _⟩ := seek_spec he
        simp [hfree, seek_none hdown i h₁ h₂] at h₃
    cases hup : s.up x with
    | none => simp [Side.candidate, hdown, hup] at hc
    | some i =>
      have hz : Side.upper x i = z := by
        simpa [Side.candidate, hdown, hup] using hc
      have hh' : t.up x = some i := by
        unfold Side.up at hup ⊢
        rw [hl, hu]
        exact preserve hup (by omega) hz
      simpa [Side.candidate, hh, hh'] using hz

namespace Mode

/-- Follow the periodic side to a cut before any local obstacle can affect it. -/
private def approach : ℕ → Side → ℤ → Option (ℕ × (ℤ × Mode))
  | 0, _, _ => none
  | fuel+1, s, x =>
    if -18 ≤ s.p then some (0, s.p, read s x)
    else if -64 ≤ s.p then do
      let z ← s.candidate x
      let (n,i) ← approach fuel (s.add z) z
      return (n+1,i)
    else none

private def reducedCut : List (ℤ × Mode) :=
  [(-18, ⟨-1, []⟩), (-18, ⟨-2, []⟩), (-17, ⟨-2, []⟩),
   (-18, ⟨-3, []⟩), (-17, ⟨-3, []⟩), (-16, ⟨-3, []⟩)] ++
  [-18, -17, -16, -15, -14].map (fun p => (p, ⟨-5, [1,2,3,4,6]⟩))

private def approachCheck (i : ℤ × Mode) : Bool :=
  match approach 51 (i.2.atBase i.1) (i.2.v+i.1) with
  | none => false
  | some (n,j) => decide (n ≤ 50 ∧ j ∈ reducedCut)

private theorem approach_result (ha : cut.all approachCheck = true) {i : ℤ × Mode} (hi : i ∈ cut) :
    ∃ n j, approach 51 (i.2.atBase i.1) (i.2.v+i.1) = some (n,j) ∧
      n ≤ 50 ∧ j ∈ reducedCut := by
  have h := List.all_eq_true.mp ha i hi
  unfold approachCheck at h
  split at h
  · exact (Bool.false_ne_true h).elim
  · rename_i n j he
    exact ⟨n,j,he,of_decide_eq_true h⟩

private theorem cut_periodic {i : ℤ × Mode} (hi : i ∈ cut) :
    Periodic (i.2.atBase i.1) (i.2.v+i.1) := by
  obtain ⟨p, _, hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
  subst i
  simpa [Periodic] using hu

private def localState (d : Departure) (s : Side) (x : ℤ) : Local :=
  ⟨!d.positive, s.withExtras [d.y], d.u.atBase d.p, x⟩

private theorem localState_atBase (d : Departure) (i : ℤ × Mode) :
    localState d (i.2.atBase i.1) (i.2.v+i.1) = localStart d i := rfl

private theorem approach_local {d : Departure}
    (heta : 0 ≤ d.eta) (hp : d.p ≤ 2) (hy : -7 ≤ d.y)
    {fuel n k : ℕ} {s : Side} {x : ℤ} {i : ℤ × Mode}
    (hper : Periodic s x) (h : approach fuel s x = some (n,i)) :
    localRun d.eta (n+k) (localState d s x) = localRun d.eta k (localStart d i) := by
  induction fuel generalizing n s x i with
  | zero => simp [approach] at h
  | succ fuel ih =>
    by_cases hcut : -18 ≤ s.p
    · simp [approach, hcut] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Nat.zero_add, ← localState_atBase]
      have hside := atBase_read s x
      have hx : (read s x).v + s.p = x := by simp [read]
      change localRun d.eta k (localState d s x) =
        localRun d.eta k (localState d ((read s x).atBase s.p) ((read s x).v+s.p))
      rw [hside, hx]
    · by_cases hlo : -64 ≤ s.p
      · obtain ⟨hx₁,hx₂,_,z,hc,hz₁,hz₂,hadd,hnext,_⟩ := hper.step
        simp only [approach, if_neg hcut, if_pos hlo, hc] at h
        cases hh : approach fuel (s.add z) z with
        | none => simp [hh] at h
        | some res =>
          obtain ⟨m,j⟩ := res
          simp [hh] at h
          obtain ⟨rfl,rfl⟩ := h
          have hfinish : ¬ localFinish d.eta (localState d s x) := by
            intro hf
            have he := hf.2
            have hmu : (read (s.withExtras [d.y]) x).mu ≤ 0 := min_le_right _ _
            change d.eta - (d.u.atBase d.p).p <
              s.p + (read (s.withExtras [d.y]) x).mu at he
            rw [atBase_p] at he
            omega
          have hc' := candidate_before_extra hc (show z < d.y by omega)
          have hcross : (localState d s x).cross d.eta z = false := by
            have hne : ¬ d.eta - x = z := by omega
            simp [Local.cross, localState, prefersCross, show ¬ d.eta-x < z by omega, hne]
          have hstep : (localState d s x).step d.eta z = localState d (s.add z) z := by
            unfold Local.step
            rw [hcross]
            simp only [Bool.false_eq_true, if_false, localState]
            rw [Side.add_withExtras (l := [d.y]) (by simpa using (show z ≤ d.y by omega))
              (by simpa using (show (s.add z).p < d.y by omega))]
          have hw : -69 ≤ (localState d s x).x ∧ (localState d s x).x ≤ 36 ∧
              -64 ≤ (localState d s x).choice d.eta z ∧
              (localState d s x).choice d.eta z ≤ 36 := by
            simp only [Local.choice, hcross, Bool.false_eq_true, if_false]
            change -69 ≤ x ∧ x ≤ 36 ∧ -64 ≤ z ∧ z ≤ 36
            omega
          rw [show m+1+k = m+k+1 by omega, localRun, if_neg hfinish]
          change (do
            let w ← (s.withExtras [d.y]).candidate x
            if -69 ≤ (localState d s x).x ∧ (localState d s x).x ≤ 36 ∧
                -64 ≤ (localState d s x).choice d.eta w ∧
                (localState d s x).choice d.eta w ≤ 36 then
              localRun d.eta (m+k) ((localState d s x).step d.eta w)
            else none) = _
          simpa [hc', hw, hstep] using ih hnext hh
      · simp [approach, hcut, hlo] at h

private theorem local_more {eta : ℤ} {s t : Local} {n m : ℕ}
    (hnm : n ≤ m) (h : localRun eta n s = some t) : localRun eta m s = some t := by
  induction n generalizing s m with
  | zero => simp [localRun] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hf : localFinish eta s
      · simpa only [localRun, if_pos hf] using h
      · cases hc : s.active.candidate s.x with
        | none => simp [localRun, hf, hc] at h
        | some z =>
          by_cases hw : -69 ≤ s.x ∧ s.x ≤ 36 ∧ -64 ≤ s.choice eta z ∧ s.choice eta z ≤ 36
          · simp [localRun, hf, hc, hw] at h ⊢
            exact ih (m := m) (by omega) h
          · simp [localRun, hf, hc, hw] at h

private def departureInBounds (d : Departure) : Prop :=
  0 ≤ d.eta ∧ d.p ≤ 2 ∧ -7 ≤ d.y

private instance (d : Departure) : Decidable (departureInBounds d) := by
  unfold departureInBounds
  infer_instance

private theorem departure_bounds : departures.all (fun d => decide (departureInBounds d)) = true := by
  decide +kernel

private def localTailCheck (d : Departure) (i : ℤ × Mode) : Bool :=
  (localRun d.eta 70 (localStart d i)).isSome

private theorem local_routes
    (ha : cut.all approachCheck = true)
    (h : departures.all (fun d => reducedCut.all (localTailCheck d)) = true) :
    departures.all (fun d => cut.all (localCheck d)) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨n,j,happroach,hn,hj⟩ := approach_result ha hi
  obtain ⟨he,hp,hy⟩ := all_mem departure_bounds hd
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h d hd) j hj
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ht
  have hs := local_more (show 70 ≤ 120-n by omega) ht
  have hr := approach_local he hp hy (k := 120-n) (cut_periodic hi) happroach
  rw [localState_atBase, show n + (120-n) = 120 by omega, hs] at hr
  simp [localCheck, hr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem approach_catalogue : cut.all approachCheck = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem local_tails : departures.all (fun d => reducedCut.all (localTailCheck d)) = true := by
  simp only [departures, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem all_local : departures.all (fun d => cut.all (localCheck d)) = true :=
  local_routes approach_catalogue local_tails

end Mode
end A379059

/- Calcoli.lean -/

namespace A379059.Mode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem all_firstCross :
    ([0,1] : List ℤ).all (fun eta =>
      [false,true].all (fun sign => cut.all (firstCrossCheck eta sign))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem count_departures : departures.length = 44 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem all_obstacles : modes.all obstacleCheck = true := by
  decide +kernel

theorem certificates : Certificates :=
  ⟨all_firstCross, all_obstacles, all_low, all_local⟩

end A379059.Mode


namespace A379059.PositiveFrontier

open A379059.Sequence Mode

private theorem z_eq (m : ℕ) : OMA.S_oeis_a379067.z m = dec m := by
  by_cases hm : m = 0
  · subst m
    rfl
  · unfold OMA.S_oeis_a379067.z dec
    have he : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases he with he | he <;> simp [hm, he]

private theorem natAbs_sub_swap (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by
  rw [show x-y = -(y-x) by omega, Int.natAbs_neg]

private theorem tab_eq (n : ℕ) : OMA.S_oeis_a379067.tab n = (terms n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_oeis_a379067.tab, ih, terms, List.reverse_cons]
    simp only [OMA.S_oeis_a379067.next, next, z_eq, List.mem_reverse,
      List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD, natAbs_sub_swap]

private theorem min_free {n : ℕ} {w : Walk} (hw : Represents w n) :
    OMA.S_oeis_a379067.a n = w.pos.p.toNat := by
  let S := {m : ℕ | 0 < m ∧ (m : ℤ) ∉ OMA.S_oeis_a379067.tab n}
  have hp : 1 ≤ w.pos.p := hw.normal.2.2.1
  have hcast : (w.pos.p.toNat : ℤ) = w.pos.p := Int.toNat_of_nonneg (by omega)
  have hfree : ¬ w.pos.occupied w.pos.p := by
    rintro (h | h)
    · omega
    · exact (lt_irrefl _) (hw.normal.1.2 _ h)
  have hmem : w.pos.p.toNat ∈ S := by
    refine ⟨by omega, ?_⟩
    intro ht
    rw [tab_eq, List.mem_reverse, hcast, ← hw.used] at ht
    exact hfree (by simpa [Walk.used, show 0 < w.pos.p by omega] using ht)
  change sInf S = w.pos.p.toNat
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨hn, hu⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hmem⟩)
  by_contra! hlt
  apply hu
  rw [tab_eq, List.mem_reverse, ← hw.used]
  have hpos : (0 : ℤ) < ((sInf S : ℕ) : ℤ) := by omega
  simp only [Walk.used, hpos, if_true]
  exact Or.inl (by omega)

/-- The state just after the first crossing still has the old positive frontier. -/
private theorem first_crossing_frontier {r k : ℕ} {s : Walk}
    (hr : 1000 ≤ r) (hb : Band r s) (hs : Represents s k) :
    ∃ n : ℕ, |(n : ℤ) - ((r : ℤ)^2 + r)| ≤ 40 ∧
      (|2 * (OMA.S_oeis_a379067.a n : ℤ) - (r : ℤ)^2| ≤ 44 ∨
       |2 * (OMA.S_oeis_a379067.a n : ℤ) - ((r : ℤ) + 1)^2| ≤ 44) := by
  obtain ⟨b,w,t,x,rfl,hper,hw,hwB,ht,htB,_,hguard⟩ := hb
  let B := centre (r+1)
  have hg := centre_gap r
  have hwN : w.Normal := by cases b <;> first | exact hs.normal.1 | exact hs.normal.2.1
  have htN : t.Normal := by cases b <;> first | exact hs.normal.1 | exact hs.normal.2.1
  have ht₁ : centre r-2 ≤ t.mass := by unfold Side.mass; omega
  have ht₂ := htB.mass_le htN
  have hwb : w.p ≤ B-60 := by have := hwB.1; omega
  have hwb' : SideBelow w (B+20) := hwB.mono (by omega)
  obtain ⟨n,u,y,hu,huN,huP,hu₁,hu₂,huB,huG,huK⟩ :=
    initial_to_cut hr hwN hper hw hwb hwb' ht₁ ht₂ hguard hs.size
  let v := u.shift (-B)
  let z := y + (-B)
  have hvp : v.p = u.p-B := by change u.p + (-B) = u.p-B; omega
  have hv : v.shift B = u := by simp [v,Side.shift,List.map_map,Function.comp_def]
  have hz : z+B = y := by dsimp [z]; omega
  have hvN := Side.normal_shift (-B) huN
  have hvB : SideBelow v 20 := by
    have h := huB.shift (-B)
    change SideBelow v (B+20 + -B) at h
    rwa [show B+20 + -B = 20 by omega] at h
  have hzp : Periodic v z := by simpa only [v,z,Periodic,read_shift] using huP
  have hc : (v.p,Mode.read v z) ∈ cut := mem_cut (by omega) (by omega) hzp
  obtain ⟨d,_,hf⟩ := first_catalogue certificates (parity_cases (r+1)) hc
  rw [atBase_read, show (Mode.read v z).v+v.p = z by simp [Mode.read]] at hf
  have hvA : centre r ≤ v.p+B := by omega
  have hvg : (r : ℤ)^2 - t.p < v.p+B+(Mode.read v z).mu := by
    have hread : Mode.read v z = Mode.read u y := read_shift _ _ _
    rw [hread]
    omega
  have huK' : (oriented b (v.shift B) t (z+B)).size = ((k+n : ℕ) : ℤ) := by
    rw [hv,hz]
    exact huK
  obtain ⟨j,m,q,Y,hj,_,hqN,hqB,hq₁,hY,hm,hfY,hy₁,_,_,_⟩ :=
    first_lift hr htN ht htB hvN hzp hvA hvB hvg huK' hf
  change Segment IndexBound (k+n) (oriented b (v.shift B) t (z+B)) (j+1)
    (oriented (!b) m q (d.y+B)) at hj
  rw [hv,hz] at hj
  have hre := ((hu.append hj).represents hs).1
  have he := hre.size
  rw [oriented_size] at he
  have hq₂ := hqB.mass_le hqN
  have hqP := hqB.1
  have hq₃ : q.p ≤ q.mass := by simp [Side.mass]
  have htp := htB.1
  have had := Side.add_spec htN hfY
  have hm_mass : m.mass = t.mass + 1 := by rw [hm]; exact had.2.2.1
  have hYp : t.p < Y := by omega
  have hm_base : m.p = t.p := by
    rw [hm]
    apply le_antisymm ?_ had.1
    by_contra! h
    have hh := (had.2.2.2 t.p).mp (.inl h)
    rcases hh with hh | hh
    · omega
    · rcases hh with hh | hh
      · omega
      · exact (lt_irrefl _) (htN.2 _ hh)
  have hmin := min_free hre
  have hpos : 1 ≤ (oriented (!b) m q (d.y+B)).pos.p := hre.normal.2.2.1
  have hmin' : (OMA.S_oeis_a379067.a (k+(n+(j+1))) : ℤ) =
      (oriented (!b) m q (d.y+B)).pos.p := by rw [hmin, Int.toNat_of_nonneg (by omega)]
  have hA := centre_parity r
  have hB := centre_parity (r+1)
  have hrp : 0 ≤ parity r ∧ parity r ≤ 1 := by rcases parity_cases r with h | h <;> omega
  have hrp' : 0 ≤ parity (r+1) ∧ parity (r+1) ≤ 1 := by
    rcases parity_cases (r+1) with h | h <;> omega
  have hB' : ((r : ℤ)+1)^2 = 2*B + parity (r+1) := by exact_mod_cast hB
  have hsum : (r : ℤ)^2+r-1 ≤ centre r+B ∧ centre r+B ≤ (r : ℤ)^2+r+1 := by
    rw [show ((r : ℤ)+1)^2 = (r : ℤ)^2+2*r+1 by ring] at hB'
    omega
  refine ⟨k+(n+(j+1)), abs_le.mpr ⟨by omega,by omega⟩, ?_⟩
  cases b
  · simp [oriented] at hmin'
    exact Or.inl (abs_le.mpr ⟨by omega,by omega⟩)
  · simp [oriented] at hmin'
    exact Or.inr (abs_le.mpr ⟨by omega,by omega⟩)

private theorem base_represents : Represents baseEnd 1000001 := by
  simpa using (base_segment.represents initial_represents).1

private theorem stage (i : ℕ) :
    ∃ d w, i ≤ d ∧ Segment IndexBound 1000001 baseEnd d w ∧ Band (1000+i) w := by
  induction i with
  | zero => exact ⟨0,baseEnd,le_rfl,.nil _ _,base_band⟩
  | succ i ih =>
    obtain ⟨d,w,hd,hseg,hb⟩ := ih
    have hw := (hseg.represents base_represents).1
    obtain ⟨e,v,he,ht,hv⟩ := advance_band certificates (1000+i) (1000001+d) w (by omega) hb hw
    exact ⟨d+e,v,by omega,hseg.append ht,by simpa only [Nat.add_assoc] using hv⟩

theorem crossing_witnesses : A379059.FrontierEstimate.H2 := by
  intro R
  obtain ⟨d,w,_,hseg,hb⟩ := stage R
  obtain ⟨n,hn,hm⟩ := first_crossing_frontier (by omega) hb (hseg.represents base_represents).1
  exact ⟨1000+R,n,by omega,hn,hm⟩


private theorem first_visit (x : ℕ) (hx : 0 < x) :
    ∃ k, (x : ℤ) ∈ OMA.S_oeis_a379067.tab k ∧
      ∀ j < k, (x : ℤ) ∉ OMA.S_oeis_a379067.tab j := by
  classical
  have hex : ∃ k, (x : ℤ) ∈ OMA.S_oeis_a379067.tab k := by
    obtain ⟨d,w,_,hseg,hb⟩ := stage x
    have hsq : 2*(x : ℤ)+5 < ((1000+x : ℕ) : ℤ)^2 := by
      push_cast
      nlinarith only [sq_nonneg ((x : ℤ)-2), Nat.cast_nonneg (α := ℤ) x]
    have hc : (x : ℤ) < centre (1000+x)-2 := by unfold centre; omega
    have hrep := (hseg.represents base_represents).1
    refine ⟨1000001+d,?_⟩
    rw [tab_eq, List.mem_reverse, ← hrep.used]
    obtain ⟨b,s,t,y,rfl,_,hs,_,ht,_,_,_⟩ := hb
    have hp : (0 : ℤ) < x := by omega
    cases b <;> simp only [Walk.used,hp,if_true,oriented,Bool.false_eq_true,if_false] <;>
      exact Or.inl (by omega)
  exact ⟨Nat.find hex,Nat.find_spec hex,fun _ hj => Nat.find_min hex hj⟩

private theorem index_error_after_base {x k : ℕ}
    (hk : 1000001 < k)
    (hfirst : (x : ℤ) ∈ OMA.S_oeis_a379067.tab k ∧
      ∀ j < k, (x : ℤ) ∉ OMA.S_oeis_a379067.tab j) :
    IndexBound k (x : ℤ) := by
  have hxk : Sequence.a k = x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hmem := hfirst.1
    rw [tab_eq,List.mem_reverse,terms,List.mem_cons] at hmem
    rcases hmem with he | he
    · exact he.symm
    · exact (hfirst.2 j (by omega) (by rwa [tab_eq,List.mem_reverse])).elim
  obtain ⟨d,w,hd,hseg,_⟩ := stage k
  rw [← hxk]
  exact (hseg.represents base_represents).2 k hk (by omega)

private theorem analytic_error {x k : ℕ} (ht : 6 ≤ Real.sqrt (2*(x : ℝ)))
    (hb : IndexBound k (x : ℤ)) (hx : 0 < x) :
    let t := Real.sqrt (2*(x : ℝ))
    |(k : ℝ)-2*x| ≤ t+61+2*Real.sqrt (t+6) := by
  let t := Real.sqrt (2*(x : ℝ))
  obtain ⟨r,q,hx',hq,hquota,he⟩ := hb (by exact_mod_cast hx)
  have hrs : (r : ℝ)^2 ≤ 2*(x : ℝ)+5 := by
    have hc := centre_parity r
    have hp := parity_cases r
    have h : (r : ℤ)^2 ≤ 2*(x : ℤ)+5 := by omega
    exact_mod_cast h
  have hts : t^2 = 2*(x : ℝ) := Real.sq_sqrt (by positivity)
  have hrt : (r : ℝ) ≤ t+1 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < (r : ℝ)+(t+1) by positivity)
    change 6 ≤ t at ht
    nlinarith only [hp,hrs,hts,ht]
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hqSq : (q : ℝ)^2 ≤ 4*((r : ℝ)+5) := by exact_mod_cast hquota
  have hqT : (q : ℝ) ≤ 2*Real.sqrt (t+6) := by
    have hle := Real.sqrt_le_sqrt (show (q : ℝ)^2 ≤ 4*(t+6) by linarith)
    rw [Real.sqrt_sq hqR, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num] at hle
    exact hle
  have heR : |(k : ℝ)-2*x| ≤ (r : ℝ)+60+q := by exact_mod_cast he
  change |(k : ℝ)-2*x| ≤ t+61+2*Real.sqrt (t+6)
  linarith

theorem sharp_indices : A379059.FrontierEstimate.H1 := by
  refine ⟨first_visit,?_⟩
  intro c hc
  let δ : ℝ := c-1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max 6 (max (122/δ) (32/δ^2)))
  obtain ⟨B,hB⟩ := A379059.FrontierEstimate.list_bound (OMA.S_oeis_a379067.tab 1000001)
  refine ⟨max (M^2) (B+1),?_⟩
  intro x hx k hk
  have hxM : M^2 ≤ x := (le_max_left _ _).trans hx
  have hxB : B+1 ≤ x := (le_max_right _ _).trans hx
  have hk' : 1000001 < k := by
    by_contra! h
    have hb := hB _ (A379059.FrontierEstimate.tab_mono h hk.1)
    rw [Int.natAbs_natCast] at hb
    omega
  let t := Real.sqrt (2*(x : ℝ))
  have hMt : (M : ℝ) ≤ t := by
    have hh : (M : ℝ)^2 ≤ (x : ℝ) := by exact_mod_cast hxM
    have h := Real.sqrt_le_sqrt (show (M : ℝ)^2 ≤ 2*(x : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) x])
    simpa only [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) M),t] using h
  have h6 : 6 ≤ t := (le_max_left _ _).trans (hM.le.trans hMt)
  have h122 : 122 ≤ δ*t := by
    have hh : 122/δ ≤ t :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hM.le.trans hMt))
    have := (div_le_iff₀ hδ).mp hh
    rwa [mul_comm] at this
  have h32 : 32 ≤ δ^2*t := by
    have hh : 32/δ^2 ≤ t :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hM.le.trans hMt))
    have := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hh
    rwa [mul_comm] at this
  have hroot : 2*Real.sqrt (t+6) ≤ δ*t/2 := by
    have hprod := mul_le_mul_of_nonneg_right h32 (show 0 ≤ t by positivity)
    have hsq : t+6 ≤ (δ*t/4)^2 := by nlinarith only [hprod,h6]
    have hh := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity : 0 ≤ δ*t/4)] at hh
    linarith
  have hb := index_error_after_base hk' hk
  have he := analytic_error h6 hb (by omega)
  change |(k : ℝ)-2*x| ≤ t+61+2*Real.sqrt (t+6) at he
  change |(k : ℝ)-2*x| ≤ c*t
  have hd : δ*t = c*t-t := by dsimp [δ]; ring
  linarith only [he,h122,hroot,hd]

end A379059.PositiveFrontier


theorem OMA.solution : type_of% @OMA.S_oeis_a379067.main :=
  A379059.FrontierEstimate.combine A379059.PositiveFrontier.sharp_indices
    A379059.PositiveFrontier.crossing_witnesses
