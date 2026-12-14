import OMAStatements.S_oeis_a277141

namespace Proof_S_oeis_a277141

open OMA.S_oeis_a277141 (AvoidsGe Avoids43 LexLeast)

def q0 (w : ℕ → ℕ) (i j r : ℕ) : Prop :=
  ∀ t < r, w (i + t) = w (j + t)

def q1 (w : ℕ → ℕ) (k v i p r : ℕ) : Prop :=
  i + p + r = k + 1 ∧ w (k - p) = v ∧ q0 w i (i + p) (r - 1)

lemma q2 (w : ℕ → ℕ) (ha : AvoidsGe w)
    (hw : ∀ k v, v < w k → ∃ i p r, 0 < p ∧ 0 < r ∧ p ≤ 3 * r ∧ q1 w k v i p r) :
    LexLeast AvoidsGe w := by
  refine ⟨ha, ?_⟩
  intro h hh ⟨k, he, hl⟩
  obtain ⟨i, p, r, hp, hr, hpr, hk, hv, hm⟩ := hw k (h k) hl
  refine hh ⟨i, p, r, hp, hr, hpr, ?_⟩
  intro t ht
  have h₁ := he (i + t) (by omega)
  by_cases h₂ : t < r - 1
  · have h₃ := he (i + t + p) (by omega)
    rw [h₁, h₃]
    simpa [Nat.add_right_comm] using hm t h₂
  · have h₃ : i + t = k - p := by omega
    have h₄ : i + t + p = k := by omega
    rw [h₄, h₁, h₃, hv]

lemma q3 (w : ℕ → ℕ) (ha : Avoids43 w)
    (hw : ∀ k v, v < w k → ∃ i r, 0 < r ∧ q1 w k v i (3 * r) r) :
    LexLeast Avoids43 w := by
  refine ⟨ha, ?_⟩
  intro h hh ⟨k, he, hl⟩
  obtain ⟨i, r, hr, hk, hv, hm⟩ := hw k (h k) hl
  refine hh ⟨i, r, hr, ?_⟩
  intro t ht
  have h₁ := he (i + t) (by omega)
  by_cases h₂ : t < r - 1
  · have h₃ := he (i + t + 3 * r) (by omega)
    rw [h₁, h₃]
    simpa [Nat.add_right_comm] using hm t h₂
  · have h₃ : i + t = k - 3 * r := by omega
    have h₄ : i + t + 3 * r = k := by omega
    rw [h₄, h₁, h₃, hv]

lemma q4 {P : (ℕ → ℕ) → Prop} {f g : ℕ → ℕ}
    (hf : LexLeast P f) (hg : LexLeast P g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (f n) (g n) with h | h | h
    · exact False.elim (hg.2 f hf.1 ⟨n, ih, h⟩)
    · exact h
    · exact False.elim (hf.2 g hg.1 ⟨n, fun m hm => (ih m hm).symm, h⟩)

def q5 (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

lemma q6 {n i : ℕ} {f : ℕ → Bool} (h : q5 n f = true) (hi : i < n) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def q7 (w : ℕ → ℕ) (i j r : ℕ) : Bool :=
  q5 r (fun t => w (i + t) == w (j + t))

lemma q8 {w : ℕ → ℕ} {i j r : ℕ}
    (h : q7 w i j r = true) : q0 w i j r :=
  by
    intro t ht
    exact beq_iff_eq.mp (q6 (f := fun u => w (i+u) == w (j+u)) h ht)

lemma q9 {w : ℕ → ℕ} {i j r : ℕ}
    (h : q7 w i j r = false) : ¬ q0 w i j r := by
  intro he
  have ht : q7 w i j r = true :=
    List.all_eq_true.mpr fun t hm => beq_iff_eq.mpr (he t (List.mem_range.mp hm))
  simp [h] at ht

def q10 (w : ℕ → ℕ) (k v p r : ℕ) : Bool :=
  decide (0 < p ∧ 0 < r ∧ p + r ≤ k + 1) &&
  (w (k - p) == v) &&
  q7 w (k + 1 - (p + r)) (k + 1 - r) (r - 1)

lemma q11 {w : ℕ → ℕ} {k v p r : ℕ}
    (h : q10 w k v p r = true) :
    0 < p ∧ 0 < r ∧ q1 w k v (k + 1 - (p + r)) p r := by
  simp only [q10, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, hr, hs⟩, hv⟩, hm⟩ := h
  refine ⟨hp, hr, by omega, hv, ?_⟩
  convert q8 hm using 1
  omega

def q12 (p : ℕ) : ℕ := (p + 2) / 3

def q13 (width data n : ℕ) : ℕ := (data >>> (width * n)) % (2 ^ width)

lemma q14 (width data n : ℕ) : q13 width data n < 2 ^ width :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

lemma q15 {w : ℕ → ℕ} (f : ℕ → ℕ) {i j r : ℕ}
    (h : q0 w i j r) : q0 (f ∘ w) i j r :=
  fun t ht => congrArg f (h t ht)

def q16 (w : ℕ → ℕ) (cap k v p r : ℕ) : Bool :=
  q10 w k v p r && (v < cap) &&
  q5 (r - 1) (fun t => w (k + 1 - (p + r) + t) < cap)

lemma q17 {w w' : ℕ → ℕ} {cap k v p r d : ℕ}
    (h : q16 w cap k v p r = true)
    (he : ∀ x, k + 1 - (p + r) ≤ x → x < k → w x < cap → w' (d + x) = w x) :
    0 < p ∧ 0 < r ∧ q1 w' (d + k) v (d + (k + 1 - (p + r))) p r := by
  simp only [q16, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hcap⟩, ht⟩ := h
  obtain ⟨hp, hr, hk, hv, hm⟩ := q11 hb
  refine ⟨hp, hr, by omega, ?_, ?_⟩
  · rw [show d + k - p = d + (k - p) by omega, he _ (by omega) (by omega) (by rwa [hv]), hv]
  · intro t ht'
    have hw : w (k + 1 - (p + r) + t) < cap := of_decide_eq_true (q6 ht ht')
    have hm' := hm t ht'
    rw [show d + (k + 1 - (p + r)) + t = d + (k + 1 - (p + r) + t) by omega,
      show d + (k + 1 - (p + r)) + p + t = d + (k + 1 - (p + r) + p + t) by omega,
      he _ (by omega) (by omega) hw, he _ (by omega) (by omega) (by rwa [← hm']), hm']

/- The 18-letter prefix and 56-letter blocks for exact avoidance come from
   Pudwell and Rowland, Theorem 7. The block q13 3 marks the recursive position. -/
def q18 (n : ℕ) : ℕ := q13 2 0x805488540 n
def q19 (n : ℕ) : ℕ := q13 2 0xc058884448990158844488940589 n

def q20 (n : ℕ) : ℕ :=
  if n < 18 then q18 n else q19 ((n - 18) % 56)

def q21 (v : ℕ) : ℕ := if v = 0 then 1 else v + 2

def q22 (n : ℕ) : ℕ :=
  if hn : 18 ≤ n then
    if (n - 18) % 56 = 55 then q21 (q22 ((n - 18) / 56))
    else q20 n
  else q20 n
termination_by n
decreasing_by omega

lemma q23 (q : ℕ) : q22 (18 + 56*q + 55) = q21 (q22 q) := by
  rw [q22]
  simp only [show 18 ≤ 18 + 56*q + 55 by omega, dite_true,
    show (18 + 56*q + 55 - 18) % 56 = 55 by omega, if_true,
    show (18 + 56*q + 55 - 18) / 56 = q by omega]

lemma q24 :
    q5 56 (fun s => (q19 s == 3) == (s == 55)) = true := by decide

lemma q25 (n : ℕ) : q20 n < 4 := by
  unfold q20 q18 q19
  split <;> exact q14 _ _ _

lemma q26 : q5 18 (fun n => q18 n < 3) = true := by decide

lemma q27 (n : ℕ) :
    q20 n = 3 ↔ 18 ≤ n ∧ (n - 18) % 56 = 55 := by
  unfold q20
  split
  · rename_i h
    have hb := of_decide_eq_true (q6 q26 h)
    omega
  · rename_i h
    have he := q6 q24 (Nat.mod_lt (n-18) (by decide : 0 < 56))
    have hf := congrArg (fun b : Bool => b = true) (beq_iff_eq.mp he)
    simp only [beq_iff_eq] at hf
    rw [hf]
    omega

lemma q28 {n : ℕ} (h : q20 n < 3) : q22 n = q20 n := by
  rw [q22]
  split
  · rename_i hn
    split
    · rename_i hm
      have := (q27 n).2 ⟨hn, hm⟩
      omega
    · rfl
  · rfl

lemma q29 {i j : ℕ} (hi : 18 ≤ i) (hj : 18 ≤ j)
    (hm : i % 56 = j % 56) : q20 i = q20 j := by
  unfold q20
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

/- Both possible forms of q49 recursive letter project to 1.
   The resulting word is periodic from position 18. -/
def q30 (v : ℕ) : ℕ := if 3 ≤ v then 1 else v
def q31 (n : ℕ) : ℕ := q30 (q20 n)

lemma q32 (n : ℕ) : q30 (q22 n) = q31 n := by
  by_cases h : q20 n < 3
  · rw [q28 h, q31]
  · have hm := (q27 n).1 (by have := q25 n; omega)
    have hn : n = 18 + 56*((n-18)/56) + 55 := by omega
    conv_lhs => rw [hn, q23]
    simp only [q31, (q27 n).2 hm, q30, le_refl, if_true]
    unfold q21
    split
    · decide
    · rw [if_pos (by omega)]

lemma q33 {i j : ℕ} (hi : 18 ≤ i) (hj : 18 ≤ j)
    (hm : i % 56 = j % 56) : q31 i = q31 j := by
  simp only [q31, q29 hi hj hm]

lemma q34 {i j r : ℕ} (h : q0 q22 i j r) : q0 q31 i j r := by
  intro t ht
  rw [← q32, ← q32, h t ht]

set_option maxHeartbeats 20000000 in
lemma q35 :
    q5 74 (fun i => q5 14 (fun r =>
      if 0 < r then !(q7 q31 i (i + 3*r) r) else true)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
lemma q36 :
    q5 18 (fun i => q5 74 (fun j =>
      if i < j then !(q7 q31 i j 7) else true)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
lemma q37 :
    q5 56 (fun i => q5 56 (fun p =>
      if 0 < p then !(q7 q31 (18+i) (18+i+p) 14) else true)) = true := by
  decide +kernel

lemma q38 : Avoids43 q22 := by
  intro ⟨i, r, hr, he⟩
  replace he : q0 q22 i (i + 3*r) r := fun t ht => by
    simpa only [Nat.add_right_comm] using he t ht
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
    have ht := q34 he
    by_cases hs : r < 14
    · let q49 := if i < 18 then i else 18 + (i-18)%56
      have ha : q49 < 74 := by dsimp [q49]; split <;> omega
      have hb := q6 (q6 q35 ha) hs
      simp only [if_pos hr, Bool.not_eq_true'] at hb
      refine q9 hb fun t htr => ?_
      by_cases hi : i < 18
      · simpa [q49, hi] using ht t htr
      · have ha' : 18 ≤ q49 := by simp [q49, hi]
        have hm : q49 % 56 = i % 56 := by simp only [q49, if_neg hi]; omega
        rw [q33 (i := q49+t) (j := i+t) (by omega) (by omega) (by omega),
          q33 (i := q49+3*r+t) (j := i+3*r+t) (by omega) (by omega) (by omega)]
        exact ht t htr
    · by_cases hi : i < 18
      · let j := i + 3*r
        let b := 18 + (j-18)%56
        have hb : b < 74 := by dsimp [b]; omega
        have hj : 18 ≤ j := by dsimp [j]; omega
        have h₁ := q6 (q6 q36 hi) hb
        simp only [if_pos (show i < b by dsimp [b]; omega), Bool.not_eq_true'] at h₁
        refine q9 h₁ fun t htr => ?_
        rw [q33 (i := b+t) (j := j+t) (by dsimp [b]; omega) (by omega) (by dsimp [b]; omega)]
        exact ht t (by omega)
      · have hd : (3*r)%56 = 0 := by
          by_contra h
          let q49 := (i-18)%56
          let p := (3*r)%56
          have h₁ := q6 (q6 q37 (i := q49) (by dsimp [q49]; omega))
            (i := p) (by dsimp [p]; omega)
          simp only [if_pos (show 0 < p by dsimp [p]; omega), Bool.not_eq_true'] at h₁
          refine q9 h₁ fun t htr => ?_
          rw [q33 (i := 18+q49+t) (j := i+t) (by omega) (by omega) (by dsimp [q49]; omega),
            q33 (i := 18+q49+p+t) (j := i+3*r+t) (by omega) (by omega) (by dsimp [q49, p]; omega)]
          exact ht t (by omega)
        let s := r / 56
        have hrs : r = 56*s := by dsimp [s]; omega
        let q := (i - 18) / 56
        have hq : i ≤ 18 + 56*q + 55 := by dsimp [q]; omega
        have hq' : 18 + 56*q + 55 < i+56 := by dsimp [q]; omega
        refine ih s (by omega) q (by omega) ?_
        intro t htr
        have hh := he (18 + 56*(q+t) + 55 - i) (by omega)
        rw [show i + (18 + 56*(q+t)+55-i) = 18+56*(q+t)+55 by omega,
          show i + 3*r + (18+56*(q+t)+55-i) = 18+56*(q+t+3*s)+55 by omega,
          q23, q23] at hh
        rw [Nat.add_right_comm q t (3*s)] at hh
        unfold q21 at hh
        split at hh <;> split at hh <;> omega
def q39 : ℕ := 0x60300000000000300c06300006300006300000300000300000300003600003600306300300000000000600300c06300006300000300000300000300006300003600006300300300000000000300c03600006300360300000000000300c06300006300006300000300000300000300003600003600306300300000000000600300c06300006300000300000300000300006300003600006300300300000000000300c036000063003063000000000003006003000063000036000003003003000000000

def q40 (k v : ℕ) : Prop :=
  if q20 k = 3 then v = 0 ∨ v = 2 else v < q20 k

instance (k v : ℕ) : Decidable (q40 k v) := by
  unfold q40
  infer_instance

def q41 (k v : ℕ) : ℕ := q13 4 q39 (3*k+v)

set_option maxHeartbeats 20000000 in
lemma q42 :
    q5 130 (fun k => q5 3 (fun v =>
      if q40 k v then
        let p := q41 k v
        (p % 3 == 0) && (k < 74 || 18 + p + p / 3 ≤ k + 1) &&
          q16 q20 3 k v p (p / 3)
      else true)) = true := by
  decide +kernel

lemma q43 {k v : ℕ} (hv : v < 3) (hn : q40 k v) :
    ∃ i r, 0 < r ∧ q1 q22 k v i (3*r) r := by
  let k₀ := if k < 74 then k else 74 + (k - 74) % 56
  let d := k - k₀
  have hk₀ : k₀ < 130 := by dsimp [k₀]; split <;> omega
  have hk : k = d + k₀ := by dsimp [d, k₀]; split <;> omega
  have hn₀ : q40 k₀ v := by
    by_cases h : k < 74
    · simpa [k₀, h] using hn
    · have he : q20 k₀ = q20 k :=
        q29 (by simp only [k₀, if_neg h]; omega) (by omega) (by simp only [k₀, if_neg h]; omega)
      simpa only [q40, he] using hn
  have h := q6 (q6 q42 hk₀) hv
  simp only [if_pos hn₀, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hb⟩, hw⟩ := h
  let p := q41 k₀ v
  let r := p / 3
  obtain ⟨_, hr, hw'⟩ := q17 (d := d) (w' := q22) hw
    (fun x hx _ hl => by
      by_cases hk' : k < 74
      · have hd : d = 0 := by simp [d, k₀, hk']
        simpa [hd] using q28 hl
      · have hk'' : 74 ≤ k₀ := by simp [k₀, hk']
        have hb' : 18 + p + r ≤ k₀ + 1 := by
          simpa [show ¬ k₀ < 74 by omega, p, r] using hb
        have hx' : 18 ≤ x := by change k₀+1-(p+r) ≤ x at hx; omega
        have he : q20 (d+x) = q20 x :=
          q29 (by omega) hx' (by simp only [d, k₀, if_neg hk']; omega)
        rw [q28 (by rwa [he]), he])
  have hp' : p = 3*r := by change p%3=0 at hp; dsimp [r]; omega
  change q1 q22 (d+k₀) v (d+(k₀+1-(p+r))) p r at hw'
  rw [← hk, hp'] at hw'
  exact ⟨_, r, hr, hw'⟩

lemma q44 (k v : ℕ) (hv : v < q22 k) :
    ∃ i r, 0 < r ∧ q1 q22 k v i (3*r) r := by
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hfixed : q20 k < 3
    · have h := q28 hfixed
      exact q43 (by omega) (by simp [q40, show q20 k ≠ 3 by omega, show v < q20 k by omega])
    · have htag : q20 k = 3 := by have := q25 k; omega
      obtain ⟨hk, hmod⟩ := (q27 k).1 htag
      let q := (k-18)/56
      have hq : q < k := by dsimp [q]; omega
      have he : k = 18+56*q+55 := by dsimp [q]; omega
      have hv' : v < q21 (q22 q) := by rwa [he, q23] at hv
      by_cases hs : v = 0 ∨ v = 2
      · exact q43 (by omega) (by simpa [q40, htag] using hs)
      · let u := if v = 1 then 0 else v - 2
        have hu : u < q22 q ∧ q21 u = v := by
          unfold q21 at hv'
          split at hv'
          · omega
          · rename_i hq'
            have hv0 : v ≠ 0 := fun h => hs (Or.inl h)
            have hv2 : v ≠ 2 := fun h => hs (Or.inr h)
            by_cases hv1 : v = 1
            · simp [u, hv1, q21, Nat.pos_of_ne_zero hq']
            · have hu0 : v-2 ≠ 0 := by omega
              simp [u, hv1, q21, hu0]
              omega
        obtain ⟨i, r, hr, hi, hi', hmatch⟩ := ih q hq u hu.1
        refine ⟨18+56*i, 56*r, by omega, ?_, ?_, ?_⟩
        · omega
        · rw [show k - 3*(56*r) = 18+56*(q-3*r)+55 by omega, q23, hi', hu.2]
        · intro t ht
          have h₁ : 18 ≤ 18+56*i+t := by omega
          have h₂ : 18 ≤ 18+56*i+3*(56*r)+t := by omega
          by_cases hm : t % 56 = 55
          · have htr : t/56 < r-1 := by omega
            rw [show 18+56*i+t = 18+56*(i+t/56)+55 by omega,
              show 18+56*i+3*(56*r)+t = 18+56*(i+3*r+t/56)+55 by omega,
              q23, q23, hmatch _ htr]
          · have hf₁ : q20 (18+56*i+t) < 3 := by
              have := q25 (18+56*i+t)
              have he' := (q27 (18+56*i+t)).1
              by_contra h
              obtain ⟨_, hb⟩ := he' (by omega)
              omega
            have hf := q29 h₁ h₂ (by omega)
            rw [q28 hf₁, q28 (by rwa [← hf]), hf]

lemma q45 : LexLeast Avoids43 q22 := q3 q22 q38 q44

/- The tail starts one position before the first block containing q49 letter of q22.
   Every sixth position holds q49 letter of q22 increased by four. -/
/- The initial word is stored as three-bit letters,
   beginning with the least significant q13. -/
def q46 : ℕ :=
  0x19161522234264546054868d0a11516152223828434684c888b0a119181322a2c2a4446850868c09911161422b3034444cd08c0ca10b08d0d42133034444c52842c23032852c444350b08d10a60c6842c54c888b0a10d1813223468660458850668460a508584686a109981a2226684606508584688990a162221a80a6216818c284388b0a911a30264445850868c14b08d10b40c4c42852c23032842c54c888b0a10d1813223468660458850668460a508584688990a162222a60a81a222629421611a1a842660688899a11819421611a226428588886a029885a06308d0ca14c0d11542c23435084cc0d111314a10b08d0ca14c09911a3032862c284388b10d08c0ca10b08d0d42133034444cd08c0ca14b08d10b40c4c42833022c44c854c0ca14b0a10e22c43423032842c23435484cc0d11133423032852c23435084cc0d1159421611a19501710660458a50708519421611a1aa426606888982a066205aa19421611a1a842660688899a11819421611c232838888d0a58850668463053811621429813223460650a58508711621a11819421611a1aa42660688899a11819429611a1a842660688b0b08d1132142c44435014c42d03185087116152226684606508584688990a162222a60a81a222629421611a1a842660688899a11819421611a232838888d0a58850668463053811621429813223460650a58508711621a11819421611a1a842660688899a11819429611a216818988506604588990a981942962221a85846065085aa0a81a22260aa21611a1aa42660688899a11819421611a1a842660688
def q47 (n : ℕ) : ℕ := q13 3 0x3a2c2e434784c8 (n % 18)

def q48 (n : ℕ) : ℕ :=
  if n < 1559 then q13 3 q46 n else q47 (n - 1559)

def q49 (n : ℕ) : ℕ :=
  if 1559 ≤ n ∧ (n-1559)%6 = 5 then q22 ((n-1559)/6) + 4 else q48 n

lemma q50 (q : ℕ) : q49 (1559 + 6*q + 5) = q22 q + 4 := by
  simp only [q49, if_pos (show 1559 ≤ 1559+6*q+5 ∧ (1559+6*q+5-1559)%6=5 by omega),
    show (1559+6*q+5-1559)/6=q by omega]

lemma q51 :
    q5 18 (fun s => (q47 s == 7) == (s % 6 == 5)) = true := by decide

lemma q52 (n : ℕ) : q47 n = 7 ↔ n % 6 = 5 := by
  have h := q6 q51 (Nat.mod_lt n (by decide : 0 < 18))
  have he := congrArg (fun b : Bool => b = true) (beq_iff_eq.mp h)
  simp only [beq_iff_eq] at he
  have hm : q47 (n%18) = q47 n := by simp [q47]
  rw [hm] at he
  rw [he, show n%18%6=n%6 by omega]

lemma q53 (n : ℕ) : q48 n < 8 := by
  unfold q48
  split
  · exact q14 _ _ _
  · exact q14 _ _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
lemma q54 : q5 1559 (fun n => q48 n < 7) = true := by
  decide +kernel

lemma q55 {n : ℕ} (hh : ¬ (1559 ≤ n ∧ (n-1559)%6=5)) : q48 n < 7 := by
  by_cases h : n < 1559
  · exact of_decide_eq_true (q6 q54 h)
  · have hb : q48 n ≠ 7 := by
      rw [q48, if_neg h]
      intro he
      exact hh ⟨by omega, (q52 _).1 he⟩
    have hb' := q53 n
    omega

lemma q56 {n : ℕ} (h : q48 n < 7) : q49 n = q48 n := by
  unfold q49
  split
  · rename_i hm
    have hh : q48 n = 7 := by
      simp [q48, not_lt.mpr hm.1, (q52 _).mpr hm.2]
    omega
  · rfl

lemma q57 {i j : ℕ} (hi : 1559 ≤ i) (hj : 1559 ≤ j)
    (hm : i % 18 = j % 18) : q48 i = q48 j := by
  simp only [q48, if_neg (not_lt.mpr hi), if_neg (not_lt.mpr hj), q47,
    show (i-1559)%18=(j-1559)%18 by omega]

def q58 (v : ℕ) : ℕ := if 7 ≤ v then 5 else v

def q59 (n : ℕ) : ℕ :=
  if 1559 ≤ n ∧ (n-1559)%6 = 5 then q31 ((n-1559)/6) + 4 else q58 (q48 n)

lemma q60 (n : ℕ) : q58 (q49 n) = q59 n := by
  unfold q49 q59
  split
  · rw [← q32]
    unfold q58 q30
    by_cases h : 3 ≤ q22 ((n-1559)/6)
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rfl

lemma q61 {i j : ℕ} (hi : 1667 ≤ i) (hj : 1667 ≤ j)
    (hm : i % 1008 = j % 1008) : q59 i = q59 j := by
  have h₁ : (i-1559)%6=(j-1559)%6 := by omega
  unfold q59
  by_cases hh : (i-1559)%6=5
  · rw [if_pos ⟨by omega, hh⟩, if_pos ⟨by omega, h₁ ▸ hh⟩,
        q33 (i := (i-1559)/6) (j := (j-1559)/6)
          (by omega) (by omega) (by omega)]
  · rw [if_neg (show ¬ (1559 ≤ i ∧ (i-1559)%6=5) by omega),
        if_neg (show ¬ (1559 ≤ j ∧ (j-1559)%6=5) by omega),
        q57 (i := i) (j := j) (by omega) (by omega) (by omega)]

def q62 (n : ℕ) : ℕ := min (q47 n) 4

lemma q63 {n : ℕ} (hn : 1559 ≤ n) : min (q49 n) 4 = q62 (n-1559) := by
  unfold q49 q62
  split
  · rename_i hm
    rw [(q52 _).mpr hm.2]
    omega
  · simp [q48, not_lt.mpr hn]

lemma q64 {i j : ℕ} (hm : i%18=j%18) : q62 i = q62 j := by
  simp [q62, q47, hm]

set_option maxHeartbeats 12000000 in
lemma q65 :
    q5 18 (fun i => q5 18 (fun p =>
      if 0 < p then !(q7 q62 i (i+p) (min 3 (q12 p))) else true)) = true := by
  decide +kernel

lemma q66 {i p r : ℕ} (hi : 1559 ≤ i) (hp : 0 < p) (hr : p ≤ 3*r)
    (h : q0 q49 i (i+p) r) : False := by
  have hmod : p%18=0 := by
    by_contra hne
    let x := (i-1559)%18
    let y := p%18
    let row := fun u v => if 0 < v then
      !(q7 q62 u (u+v) (min 3 (q12 v))) else true
    have hx₀ : x < 18 := Nat.mod_lt _ (by decide)
    have hy₀ : y < 18 := Nat.mod_lt _ (by decide)
    have h₀ : q5 18 (row x) = true :=
      q6 (f := fun u => q5 18 (row u)) q65 hx₀
    have h₁ : row x y = true := q6 (f := row x) h₀ hy₀
    dsimp only [row] at h₁
    simp only [if_pos (show 0 < y by dsimp [y]; omega), Bool.not_eq_true'] at h₁
    refine q9 h₁ fun t ht => ?_
    have hx : (x+t)%18 = (i+t-1559)%18 := by dsimp [x]; omega
    have hy : (x+y+t)%18 = (i+p+t-1559)%18 := by dsimp [x, y]; omega
    have hh := h t (by unfold q12 at ht; dsimp [y] at ht; omega)
    rw [q64 hx, q64 hy,
      ← q63 (n := i+t) (by omega), ← q63 (n := i+p+t) (by omega), hh]
  let s := p/18
  let q := (i-1559)/6
  have hp' : p = 18*s := by dsimp [s]; omega
  have hs : 0 < s := by omega
  have hq : i ≤ 1559+6*q+5 := by dsimp [q]; omega
  have hq' : 1559+6*q+5 < i+6 := by dsimp [q]; omega
  refine q38 ⟨q, s, hs, ?_⟩
  intro t ht
  have hh := h (1559+6*(q+t)+5-i) (by omega)
  rw [show i + (1559+6*(q+t)+5-i) = 1559+6*(q+t)+5 by omega,
      show i+p+(1559+6*(q+t)+5-i) = 1559+6*(q+t+3*s)+5 by omega,
      q50, q50] at hh
  omega


/- Shift and combine q72 bits. A set bit in the result certifies q49
   q72 at some offset smaller than the proposed overlap length. -/
def q67 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 0 else x
  | fuel+1, r =>
    let h := r / 2
    let u := q67 x fuel h
    (u ||| (u >>> h)) ||| (if r % 2 = 0 then 0 else x >>> (2*h))

lemma q68 (x fuel r i : ℕ) (h : (q67 x fuel r).testBit i = true) :
    ∃ t < r, x.testBit (i+t) = true := by
  induction fuel generalizing r i with
  | zero =>
    by_cases hr : r = 0
    · simp [q67, hr] at h
    · exact ⟨0, by omega, by simpa [q67, hr] using h⟩
  | succ fuel ih =>
    simp only [q67, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨t, ht, he⟩ := ih _ _ h
      exact ⟨t, by omega, he⟩
    · obtain ⟨t, ht, he⟩ := ih _ _ h
      exact ⟨r/2+t, by omega, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he⟩
    · split at h
      · simp at h
      · exact ⟨2*(r/2), by omega, by simpa [Nat.add_comm] using h⟩
/- The three bit planes encode the projected letters used in the finite
   prefix check. The equality with the projected word is checked below. -/
def q69 : ℕ :=
  0xcc66a318a8d62b318a8d66b318a8c66a358acc62a318a8d66a318acd62a319acc62a359a8c62a318acc66a358a8c62b319a8c62b359a8c62a358acc66a318a8c62b358a8c66b318a8d66a318acd62a318a8c66a358acc62a319a8d62a319acd62a318acc66a358a8c62a319acc62a359a8c62b358a8c66b318a8c62a358acc66a318a8d62b318a8d66b318a8c66a358acc62a318a8d66a318acd62a319acc62a359a8c62a318acc66a358a8c62b319a8c62b359a8c62a358acc66a318a8c62b358a8c66b318a8d66a318acd62a318a8c66a358acc62a319a8d62a319acd62a318acc66a358a8c62a319acc62a359a8c62b318a8c66b358a8c62a359acc62a3198cd46b159885663111acc62a318b9472633499458c99c5332a8d6315196c64e4c669328e4c66318a299453328c62a733249c98d6315196c64e4c66318aa28b19a4ca393198c628a6536654cd2651633663298c533263349947267332498c666714cc98cd6651c99cd265719b18c6ca319acca28c6b19a4ca393191924e4e55193194ce2999319acca39339a4cab318c514ca2998e4c66318aa28b19a4ca393199924e4e55193194ce2999319a4ca393399924c633338a64c6a28a99acca39319a4ca
def q70 : ℕ :=
  0x18a8c66a358acc62a318a8c66a358a8c62a318acc66a358a8c62a318acc66a318a8c62a358acc66a318a8c62a358acc66a318a8c62a358acc62a318a8c66a358acc62a318a8c66a358a8c62a318acc66a358a8c62a318acc66a358a8c62a318acc66a318a8c62a358acc66a318a8c62a358acc62a318a8c66a358acc62a318a8c66a358acc62a318a8c66a358a8c62a318acc66a358a8c62a318acc66a318a8c62a358acc66a318a8c62a358acc66a318a8c62a358acc62a318a8c66a358acc62a318a8c66a358a8c62a318acc66a358a8c62a318acc66a358a8c62a318acc66a318a8c62a358acc66a318a8c62a358acc66a318a8c62a358acc62a318a8c66a11888c42a1518c546315088c62a118c45146318c4514499418c4c5463188a288228c63188a28649318c5154318a8c1418c45144c5463188a288228649193188a318c6228a1924c63145062518c63114506315515045146318c451418c514c851454114518c63114518c628a28a8a28a8a318c649328a318c6228a954622893288318a28a8228a318c6228a318c1432498c628aa188a28649193188a318c6228a154622893288318a28a8228a318c6228a0c628a64289328a313190a318c6228a318c
def q71 : ℕ :=
  0x4104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104124124124124820824820924104124111041104111041104141110820822208228822082220828220820888244104141411104110820822208228828222082220882088820a08820821050504410444105044108851041104111041411041050422144104410444104410420844208442088208220820882088820a088882208228220844288208820888208820c1411041044412220828222082220882088820a08888220822822084428820882088820a0882082822082088820a08820888208820

def q72 (p : ℕ) : ℕ :=
  (q69 ^^^ (q69 >>> p)) ||| (q70 ^^^ (q70 >>> p)) |||
    (q71 ^^^ (q71 >>> p))

def q73 (p : ℕ) : Bool :=
  let mask := 2 ^ min 1559 (2675-p) - 1
  (q67 (q72 p) 10 (q12 p) &&& mask) == mask

set_option maxRecDepth 10000 in
set_option maxHeartbeats 200000000 in
lemma q74 : q5 2674 (fun u => q73 (u+1)) = true := by
  decide +kernel

def q75 (u v w : Bool) : ℕ := u.toNat + 2*v.toNat + 4*w.toNat

lemma q76 {u v w u' v' w' : Bool}
    (h : q75 u v w = q75 u' v' w') : u = u' ∧ v = v' ∧ w = w' := by
  cases u <;> cases v <;> cases w <;> cases u' <;> cases v' <;> cases w' <;>
    simp_all [q75]

def q77 (n : ℕ) : ℕ :=
  q75 (q69.testBit n) (q70.testBit n) (q71.testBit n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 60000000 in
lemma q78 : q5 3600 (fun n => q77 n == q59 n) = true := by
  decide +kernel

lemma q79 {p i : ℕ} (hi : i < 3600) (hj : i+p < 3600)
    (he : q59 i = q59 (i+p)) : (q72 p).testBit i = false := by
  have hw₁ : q77 i = q59 i :=
    beq_iff_eq.mp (q6 (f := fun n => q77 n == q59 n) q78 hi)
  have hw₂ : q77 (i+p) = q59 (i+p) :=
    beq_iff_eq.mp (q6 (f := fun n => q77 n == q59 n) q78 hj)
  rw [← hw₁, ← hw₂] at he
  obtain ⟨h₀, h₁, h₂⟩ := q76 (show q75 _ _ _ = q75 _ _ _ from he)
  simp only [q72, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm p i,
    h₀, h₁, h₂, Bool.xor_self, Bool.or_self]

lemma q80 {i p : ℕ} (hi : i < 1559) (hp : 0 < p)
    (hj : i+p < 2675) (h : q0 q59 i (i+p) (q12 p)) : False := by
  have hc : q73 (p-1+1) = true :=
    q6 (f := fun u => q73 (u+1)) q74 (i := p-1) (by omega)
  rw [show p-1+1=p by omega] at hc
  unfold q73 at hc
  have hh := beq_iff_eq.mp hc
  have hm := congrArg (fun x : ℕ => x.testBit i) hh
  have hi' : i < min 1559 (2675-p) := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi',
    Bool.and_true] at hm
  obtain ⟨t, ht, hd⟩ := q68 _ _ _ _ hm
  have ht' := h t ht
  have he' : q59 (i+t) = q59 (i+t+p) := by simpa [Nat.add_right_comm] using ht'
  unfold q12 at ht
  have hf := q79 (by omega) (by omega) he'
  simp [hd] at hf

lemma q81 : AvoidsGe q49 := by
  intro ⟨i, p, r, hp, _, hr, he⟩
  have h : q0 q49 i (i+p) r := fun t ht => by
    simpa [Nat.add_right_comm] using he t ht
  by_cases hi : 1559 ≤ i
  · exact q66 hi hp hr h
  · let j := i+p
    let j₀ := if j < 1667 then j else 1667+(j-1667)%1008
    let p₀ := j₀-i
    have hj₀ : j₀ < 2675 ∧ i < j₀ ∧ j₀ ≤ j := by
      dsimp [j₀, j]
      split <;> omega
    apply q80 (i := i) (p := p₀) (by omega) (by dsimp [p₀]; omega)
      (by dsimp [p₀]; omega)
    intro t ht
    have ht' : t < r := by unfold q12 at ht; dsimp [p₀, j] at *; omega
    have hh := q15 q58 h t ht'
    simp only [Function.comp_apply, q60] at hh
    rw [show i+p₀+t = j₀+t by dsimp [p₀]; omega]
    by_cases hj : j < 1667
    · simpa [j₀, hj, j] using hh
    · rw [q61 (i := j₀+t) (j := j+t) (by simp [j₀, hj]; omega) (by omega)
        (by simp only [j₀, if_neg hj]; omega)]
      exact hh

/- Periods witnessing that each smaller fixed letter would create q49 repetition.
   Each entry is validated against the corresponding letters below. -/
def q82 : ℕ :=
  0x611100000001180000000200000110200000000000000021800019022000000002000000000000002220000000230000000040000622040000000000000004300000204400000000400000000000018444000000046000000008000004408000000000000000860000640880000000080000000000000088800000008c0000000100001888100000000000000010c00000811000000001000000000099c6111000000011800000002000001102000000000000000218003390220000000020000000000002c222000000023000000004001c6220400000000000000043000002044000000004000000000003384440000000460000000080002c440800000000000000086001c640880000000080000000000000088800000008c0000000100033888100000000000000010c0005c811000000001000000000001c6111000000011800000002000001102000000000000000218003590220000000020000000000001c222000000023000000004038d6220400000000000000043000032044000000004000000000000004440000000460000000080058c4408000000000000000860000040880000000080000000000003088800000008c0000000100000088100000000000000010c0001c811000000001000000000038e2111000000011800000002000031102000000000000000218000010220000000020000000000038c222000000023000000004000002204000000000000000430006b204400000000400000000000038444000000046000000008001ac4408000000000000000860000640880000000080000000000000088800000008c0000000100001888100000000000000010c000008110000000010000000000000611100000001180000000200000110200000000000000021800021c2200000000200000000000186622000001423000000004000043204000000000000004430000000440000000040000000000001046500000008c00000408c0000000100044886100000000000000008c0000000100001106100000000000000208c0000000100000006100000000000004408c0000000100000086100000000000000008c00000001000810ca100000000000000119000000021800020c220000000020000000000000002200000142300000000400004320400000000000000443000000044000000004000000000000104a30000001840000041840000000000044882300000000400000018400000000000011023000000004000002184000000000000000230000000040000441840000000000000082300000000400000018400000000000811423000000004000003204000000000000204430000000440000000040000000000000046500000008c00004408c0000000100000086100000000000000008c0000000100022a06100000000000006209000000001800000062000002882000000000000000020000088a3000000ec4000000184000000000000120230000000040000032840000000000051046b0000000860000040880000000080000000000003088800000008c0000000100000088100000000000000010c0000c8110000000010000000000000011100000001180000000200003110200000000000000021800001422000000002000000000000044328000004460000000460000000080020923080000000000000204600000000800010430800000000000000046000000008000008308000000000000410460000000080000003080000000000000204600000000800224430800000000000000046000000008000708308000000000009310460000000080000003080000000000002204600000000800000430800000000000000046000000008004086508000000000000008c800000010c0001061100000000100000000000000011000000a11800000002000021902000000000000002218000000220000000020000000000000823280000004600000204600000000800224430800000000000000046000000008000088308000000000000010460000000080000003080000000000002204600000000800000430800000000000000046000000008001206508000000000000208c800000010c0000061100000000100000000000000011000008a118000000020000019020000000000001022180000002200000000200000000000000241800000062000041882000000000000000018000000820000028c2000000000000086120000000030000008c400000010400000000000000003000011a04000002204000000000000000430000328440000000040000000000000086c00003088800000008c0000000100000088100000000000000010c001a0a110000000010000000000000221ac000002220000000230000000040000622040000000000000004300000204400000000400000000000018444000000046000000008000004408000000000000000860000640880000000080000000000000088c00000008c0000000100002346100000000000184408c0000000100000086100000000000000008c0000000100024146100000000000004309000000001800000462000000082000000000000000020000104a300000018400000418400000000000048823000000004000000184000000000009110230000000040000021840000000000000002300000000400004418400000000000000823000000004000000184000000000000120230000000040000032840000000000051046b0000000860000040880000000080000000000003088800000008c0000000100000088100000000000000010c0000c8110000000010000000000000011100000001180000000200003110200000000000000021800001422000000002000000000000044328000004460000000460000000080020923080000000000000204600000000800010430800000000000000046000000008000008308000000000000410460000000080000003080000000000000204600000000800224430800000000000000046000000008000548308000000000009910460000000080000003080000000000002204600000000800000430800000000000000046000000008001206508000000000000208c800000010c0000061100000000100000000000000011000008a1180000000200000190200000000000024221800000022000000002000000000004882418000000620000018820000000000000000180000024200002190200000000000000221800000022000000002000000000000082518000000c20000020c20000000000024c4118000000020000000c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430000418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002000481942000000000000082320000000430000018440000000040000000000000004400002284600000000800000640800000000000040886000000088000000008000000000000009060000001880001062080000000000000000600000020800000a3080000000000002184800000000c0000023100000004100000000000000000c000046d100000086100000000000000008c0000000100061106100000000000000208c000000010000000610000000000009e508c00000001000010c8100000000000000110c000000110000000010000000000009011940000002900001102300000000400000218400000000000000023000000004002043284000000000000004640000000860000830880000000080000000000000008800000508c00000001000010c8100000000000000110c0000001100000000100000000000004128c0000006100000106100000000000112208c0000000100000006100000000000004408c0000000100000086100000000000000008c00000001000b1106100000000000000208c000000010000000610000000000008a808c0000000100001888100000000000000010c00000a11000000001000000000000022194000002280000000230000000040000441840000000000000082300000000400000018400000000034512023000000004000002204000000000000000430000328440000000040000000000000086500003088c00000008c0000000100000246100000000000026408c0000000100044886100000000000000008c0000000100001106100000000000000208c0000000100000006100000000000004408c0000000100000086100000000000000008c00000001000810ca100000000000000119000000021800020c2200000000200000000000000022000001423000000004000043204000000000000004430000000440000000040000000000001046500000008c00000408c0000000100044886100000000000000008c0000000100001106100000000000000208c0000000100000006100000000000184408c0000000100000086100000000000000008c0000000100024146100000000000004309000000001800000462000000082000000000000000020000104a3000000244000004184000000000000208230000000040000001840000000000000102300000000400008218400000000000000023000000004000003284000000000000104640000000860000030880000000080000000000000008c00089d08c0000000100001106100000000000000208c0000000100000006100000000000144808c0000000100000088100000000000000010c0000ca110000000010000000000000021940000c223000000023000000004000009184000000000000990230000000040011221840000000000000002300000000400004418400000000000000823000000004000000184000000000000110230000000040000021840000000000000002300000000400204328400000000000000464000000086004c830880000000080000000000000008800000508c00000001000010c8100000000000000110c000000110000000010000000000000411940000002300000102300000000400112218400000000000000023000000004000044184000000000000008230000000040000001840000000000111102300000000400000218400000000000000023000000004002043284000000000000004640000000860000830880000000080000000000000008800000508c00000001000010c8100000000000000110c00000011000000001000000000005023124000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002000a240c2000000000000004120000000030000000c400006510400000000000000004000001146000061488000000308000000000000020460000000080001043080000000000000004600000000800000830800000000000a81046000000008000000408000000000000020860000a3088000000008000000000000000ca000023158000004118000000020000000c2000000000000088118000000020000010c20000000000000001180000000200102194200000000000000232000000043002c418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000209060000001880000062080000000000000000600000020800008a3080000000000000184800000000c00010231000000041000000000000000010000002518000001220026220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430000418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002078432a020000000000000462200000082300000000400000028400000000000000864000050886000000088000000008000000000000111460000013080000003080000000000082684600000000800000830800000000000041046000000008000000308000000000000020460000000080041443080000000000000004800000000c00004831000000c4100000000000000001000000051800000d220000410c2000000000000000118000000020000020c20000000000002c4118000000020000000c20000000000011501180000000200003110200000000000000021800001422000000002000000000000044328000004500000000460000000080000883080000000000000104600000000800000030800000000000a2404600000000800000440800000000000000086000065088000000008000000000000010ca000061118000000118000000020000048c20000000000004c8118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430026418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000007088118000000020000010c200000000000000011800000002001021942000000000000002320000000430000418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000002350b000004408c0000000100000086100000000000000008c00000001000240ca100000000000004119000000021800000c220000000020000000000000002200001142300000000400000320400000000000020443000000044000000004000000000000004830000000c40000831040000000000000000300000010400000518400000000000010c240000000060000011880000002080000000000000000600002340800000440800000000000000086000065088000000008000000000000010ce000061110000000118000000020000011020000000000000002180032e4220000000020000000000000823280000004600000204600000000800224430800000000000000046000000008000088308000000000000010460000000080000003080000000000002204600000000800000430800000000000000046000000008001206508000000000000208c800000010c0000061100000000100000000000000011000008a1180000000200000190200000000000024221800000022000000002000000000004882418000000620000018820000000000000000180000024200002190200000000000000221800000022000000002000000000000082518000000c20000020c20000000000024c4118000000020000000c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430000418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002000432a020000000000000462200000082300000000400000028400000000000000864000050886000000088000000008000000000000111460000013080000003080000000000082684600000000800000830800000000000041046000000008000000308000000000000020460000000080041443080000000000000004800000000c00004831000000c4100000000000000001000000051800000d220000410c2000000000000000118000000020000020c20000000000002c4118000000020000000c20000000000011501180000000200003110200000000000000021800001422000000002000000000000044328000004500000000460000000080000883080000000000000104600000000800000030800000000000a2404600000000800000440800000000000000086000065088000000008000000000000010ca000061118000000118000000020000048c20000000000004c8118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430000418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000003088118000000020000010c2000000000000000118000000020004828c2000000000000086120000000030000008c400000010400000000000000004000020946000000488000008308000000000000410460000000080000003080000000000000204600000000800010430800000000000000046000000008000006508000000000000208c800000010c0000061100000000100000000000000011800111a118000000020000220c2000000000000004118000000020000000c200000000000408a11800000002000001902000000000000102218000000220000000020000000000000023280000004900002204600000000800000430800000000000000046000000008000088308000000000000010460000000080000003080000000000002184a00000001800000241800000062000891882000000000000000018000002420000219020000000000000022180000002200000000200000000000008241800000062000001882000000000000000018000000c20004498c2000000000000088118000000020000010c200000000000000011800000002001021942000000000000002320000000430026418440000000040000000000000004400000284600000000800008640800000000000000886000000088000000008000000000000208ca000000118000008118000000020008910c2000000000000000118000000020000220c2000000000000004118000000020000000c2000000000000088118000000020000010c20000000000000001180000000200102194200000000000000232000000043000041844000000004000000000000000440000028460000000080000864080000000000000088600000008800000000800000000

def q83 : ℕ := 0x4b22ef6661a89c43168b0542812078361a0c05c2c1309038180a048200a04018080200

def q84 (k v : ℕ) : Prop :=
  if q48 k = 7 then v < 4 else v < q48 k

instance (k v : ℕ) : Decidable (q84 k v) := by
  unfold q84
  infer_instance

def q85 (k v : ℕ) : ℕ :=
  q13 9 q83 (q13 5 q82 (7*k+v))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 200000000 in
lemma q86 :
    q5 1595 (fun k => q5 7 (fun v =>
      if q84 k v then
        let p := q85 k v
        let r := q12 p
        (k < 1577 || 1559 + p + r ≤ k + 1) && q16 q48 7 k v p r
      else true)) = true := by
  decide +kernel

lemma q87 {k v : ℕ} (hv : v < 7) (hn : q84 k v) :
    ∃ i p r, 0 < p ∧ 0 < r ∧ p ≤ 3*r ∧ q1 q49 k v i p r := by
  let k₀ := if k < 1577 then k else 1577 + (k-1577)%18
  let d := k-k₀
  have hk₀ : k₀ < 1595 := by dsimp [k₀]; split <;> omega
  have hk : k = d+k₀ := by dsimp [d, k₀]; split <;> omega
  have hn₀ : q84 k₀ v := by
    by_cases h : k < 1577
    · simpa [k₀, h] using hn
    · have he : q48 k₀ = q48 k :=
        q57 (by simp [k₀, h]; omega) (by omega)
          (by simp only [k₀, if_neg h]; omega)
      simpa only [q84, he] using hn
  have h := q6 (q6 q86 hk₀) hv
  simp only [if_pos hn₀, Bool.and_eq_true] at h
  obtain ⟨hb, hw⟩ := h
  let p := q85 k₀ v
  let r := q12 p
  obtain ⟨hp, hr, hw'⟩ := q17 (d := d) (w' := q49) hw
    (fun x hx _ hl => by
      by_cases hk' : k < 1577
      · have hd : d = 0 := by simp [d, k₀, hk']
        simpa [hd] using q56 hl
      · have hk'' : 1577 ≤ k₀ := by simp [k₀, hk']
        have hb' : 1559 + p + r ≤ k₀ + 1 := by
          simpa [show ¬ k₀ < 1577 by omega, p, r] using hb
        have hx' : 1559 ≤ x := by change k₀+1-(p+r) ≤ x at hx; omega
        have he : q48 (d+x) = q48 x :=
          q57 (by omega) hx' (by simp only [d, k₀, if_neg hk']; omega)
        rw [q56 (by rwa [he]), he])
  rw [← hk] at hw'
  exact ⟨_, p, r, hp, hr, by dsimp [r, q12]; omega, hw'⟩

lemma q88 (k v : ℕ) (hv : v < q49 k) :
    ∃ i p r, 0 < p ∧ 0 < r ∧ p ≤ 3*r ∧ q1 q49 k v i p r := by
  by_cases hmark : 1559 ≤ k ∧ (k-1559)%6=5
  · have hknown : q48 k = 7 := by
      simp [q48, not_lt.mpr hmark.1, (q52 _).mpr hmark.2]
    by_cases hv' : v < 4
    · exact q87 (by omega) (by simpa [q84, hknown] using hv')
    · let q := (k-1559)/6
      have hk : k = 1559+6*q+5 := by dsimp [q]; omega
      have hv'' : v-4 < q22 q := by rw [hk, q50] at hv; omega
      obtain ⟨i, r, hr, hi, he, hm⟩ := q44 q (v-4) hv''
      refine ⟨1559+6*i, 18*r, 6*r, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · omega
      · rw [show k-18*r=1559+6*(q-3*r)+5 by omega, q50, he]
        omega
      · intro t ht
        by_cases h : t%6=5
        · have ht' : t/6 < r-1 := by omega
          rw [show 1559+6*i+t=1559+6*(i+t/6)+5 by omega,
            show 1559+6*i+18*r+t=1559+6*(i+3*r+t/6)+5 by omega,
            q50, q50, hm _ ht']
        · have he' := q57 (i := 1559+6*i+t) (j := 1559+6*i+18*r+t)
            (by omega) (by omega) (by omega)
          simp only [q49, if_neg (show ¬ (1559 ≤ 1559+6*i+t ∧
              (1559+6*i+t-1559)%6=5) by omega),
            if_neg (show ¬ (1559 ≤ 1559+6*i+18*r+t ∧
              (1559+6*i+18*r+t-1559)%6=5) by omega)]
          exact he'
  · have he : q49 k = q48 k := by simp [q49, hmark]
    have hlt : q48 k < 7 := q55 hmark
    have hv' : v < q48 k := by omega
    exact q87 (by omega) (by unfold q84; split <;> omega)

lemma q89 : LexLeast AvoidsGe q49 := q2 q49 q81 q88

end Proof_S_oeis_a277141

theorem OMA.solution : type_of% @OMA.S_oeis_a277141.main := by
  intro f g hf hg n
  rw [Proof_S_oeis_a277141.q4 hf Proof_S_oeis_a277141.q89,
    Proof_S_oeis_a277141.q4 hg Proof_S_oeis_a277141.q45,
    show 336*n+1666 = 1559+6*(56*n+17)+5 by omega,
    Proof_S_oeis_a277141.q50]
