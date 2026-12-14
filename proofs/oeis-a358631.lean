import OMAStatements.S_oeis_a358631

namespace Kurkov
open OMA.S_oeis_a358631

/-- Count a weakly increasing tuple with successive increments in its upper bounds. -/
def W : List ℕ → ℕ → ℕ
  | [], m => m + 1
  | e :: es, m => ∑ j ∈ Finset.range (m + 1), W es (e + j)

lemma W_zeros (q m : ℕ) :
    W (List.replicate q 0) m = (m + (q+1)).choose (q+1) := by
  induction q generalizing m with
  | zero => simp [W]
  | succ q ih =>
    simp only [List.replicate_succ, W, zero_add, ih, Nat.sum_range_add_choose]
    congr 1

lemma sum_shifted (m k : ℕ) :
    ∑ j ∈ Finset.range (m+1), (j+k).choose (k+1) = (m+k+1).choose (k+2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m+1+k = m+k+1 by omega,
      Nat.choose_succ_succ (m+k+1) (k+1)]
    exact Nat.add_comm _ _

lemma W_last_zero_prefix (q d m : ℕ) :
    W (List.replicate q 0 ++ [d]) m =
    (d+1) * W (List.replicate q 0) m + (m+(q+1)).choose (q+2) := by
  induction q generalizing m with
  | zero =>
    change (∑ j ∈ Finset.range (m+1), (d+j+1)) = (d+1)*(m+1) + (m+1).choose 2
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rw [Nat.choose_succ_succ (m+1) 1, Nat.choose_one_right]
      ring
  | succ q ih =>
    simp only [List.replicate_succ, List.cons_append, W, zero_add, ih,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simpa only [Nat.add_assoc] using sum_shifted m (q+1)

/-- Fill the last positive gap, leaving each later zero gap in place. -/
lemma W_fill (front : List ℕ) (p q d m : ℕ) :
    W (front ++ [p+1] ++ List.replicate q 0 ++ [d]) m =
      (d+1) * W (front ++ [p+1] ++ List.replicate q 0) m +
      W (front ++ [p,0] ++ List.replicate q 0) m := by
  induction front generalizing m with
  | nil =>
    simp only [List.nil_append, List.cons_append, W, W_last_zero_prefix,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [zero_add, W_zeros, Nat.sum_range_add_choose]
    congr 1
    omega
  | cons e es ih =>
    simp only [List.cons_append, W, ih, Finset.sum_add_distrib, ← Finset.mul_sum]

def enc : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2^d * (2 * enc ds + 1)

def span : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 1 + span ds

lemma enc_surjective : Function.Surjective enc := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨[],hz.symm⟩
    obtain ⟨d,_,⟨q,rfl⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hz
    have hn : q < n := by
      have hpos : 0 < (2:ℕ)^d := by positivity
      have hmul := Nat.mul_le_mul_right (2*q+1) hpos
      nlinarith
    obtain ⟨ds,rfl⟩ := ih q hn
    exact ⟨d::ds,he.symm⟩

lemma wt_enc (ds : List ℕ) : wt (enc ds) = ds.length := by
  unfold wt
  induction ds with
  | nil => simp [enc]
  | cons d ds ih =>
    rw [enc, Nat.digits_base_pow_mul (by decide) (by positivity),
      Nat.add_comm (2 * enc ds) 1, Nat.digits_add 2 (by decide) 1 _ (by decide) (by simp)]
    simp [ih, Nat.add_comm]

lemma span_append (as bs : List ℕ) : span (as ++ bs) = span as + span bs := by
  induction as with
  | nil => simp [span]
  | cons d ds ih => simp [span, ih, Nat.add_assoc]

lemma enc_append (as bs : List ℕ) : enc (as ++ bs) = enc as + 2^span as * enc bs := by
  induction as with
  | nil => simp [span, enc]
  | cons d ds ih =>
    simp only [List.cons_append, enc, span, ih, pow_add, pow_one]
    ring

lemma enc_lt_pow (ds : List ℕ) : enc ds < 2^span ds := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    simp only [enc, span, pow_add, pow_one]
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

lemma enc_snoc (ds : List ℕ) (d : ℕ) :
    enc (ds ++ [d]) = 2^(span ds+d) + enc ds := by
  simp [enc_append,enc,pow_add,Nat.add_comm,Nat.mul_comm]

lemma log_enc_snoc (ds : List ℕ) (d : ℕ) :
    Nat.log 2 (enc (ds ++ [d])) = span ds+d := by
  rw [enc_snoc]
  apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
  have h := enc_lt_pow ds
  have hpow : (2:ℕ)^span ds ≤ 2^(span ds+d) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

lemma af_agree (n f g : ℕ) (hf : n < f) (hg : n < g) : af f n = af g n := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        by_cases h0 : n = 0
        · simp [af,h0]
        have hdiv : n/2 < n := by omega
        have hsub : n/2-2^padicValNat 2 (n/2) < n := lt_of_le_of_lt (Nat.sub_le ..) hdiv
        simp only [af,if_neg h0, ih _ hdiv (f:=f) (g:=g) (by omega) (by omega),
          ih _ hsub (f:=f) (g:=g) (by omega) (by omega)]

lemma A_odd (n : ℕ) : A347205 (2*n+1) = A347205 n := by
  unfold A347205
  rw [af]
  simp only [show 2*n+1 ≠ 0 by omega, if_false, show (2*n+1)%2=1 by omega, if_true,
    show (2*n+1)/2=n by omega]
  exact af_agree _ _ _ (by omega) (by omega)

lemma A_double {n : ℕ} (hn : 0 < n) :
    A347205 (2*n) = A347205 n + A347205 (n-2^padicValNat 2 n) := by
  unfold A347205
  rw [af]
  simp only [show 2*n≠0 by omega,if_false,show ¬(2*n)%2=1 by omega,
    show (2*n)/2=n by omega]
  have hs : n - 2^padicValNat 2 n ≤ n := Nat.sub_le ..
  congr 1 <;> apply af_agree <;> omega

lemma val_two (m k : ℕ) : padicValNat 2 (2^m*(2*k+1)) = m := by
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), Nat.add_zero]

def V (k m : ℕ) := A347205 (2^m*(2*k+1))

lemma V_succ (k m : ℕ) : V k (m+1) = V k m + A347205 (2^(m+1)*k) := by
  unfold V
  rw [show 2^(m+1)*(2*k+1) = 2*(2^m*(2*k+1)) by ring,
    A_double (by positivity),val_two]
  congr 2
  rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  ring

lemma V_zero (m : ℕ) : V 0 m = m+1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [V_succ, ih, Nat.mul_zero]
    rfl

lemma V_enc (ds : List ℕ) (m : ℕ) : V (enc ds) m = W ds m := by
  induction ds generalizing m with
  | nil => exact V_zero m
  | cons d ds ih =>
    induction m with
    | zero =>
      simp only [V, pow_zero, one_mul,A_odd, enc, W]
      exact ih d
    | succ m hm =>
      rw [V_succ,hm]
      change _ + A347205 (2^(m+1) * (2^d * (2*enc ds+1))) =
        ∑ j ∈ Finset.range (m+1+1), W ds (d+j)
      rw [Finset.sum_range_succ]
      congr 1
      rw [← ih, V, pow_add 2 d (m+1)]
      congr 1
      ring

lemma log_add_low {L x : ℕ} (hx : x < 2^L) : Nat.log 2 (2^L+x) = L := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
  rw [pow_succ]
  omega

lemma b1_add_low {L x : ℕ} (hx : x < 2^L) :
    b1 (2^L+x) = if 0 < x then Nat.log 2 x + 1 else 0 := by
  simp only [b1, log_add_low hx, Nat.add_sub_cancel_left]
  have hpos : 0 < (2:ℕ)^L + x := by positivity
  simp [hpos]

lemma b2_add_low {L x : ℕ} (hx : x < 2^L) :
    b2 (2^L+x) = 2^L+x +
      (if 0 < 2^L-1-x then 2^(Nat.log 2 (2^L-1-x)) else 0) := by
  have hpos : 0 < (2:ℕ)^L + x := by positivity
  have hpow : 0 < (2:ℕ)^L := by positivity
  have hc : 3*2^L-(2^L+x)-1 = 2^L+(2^L-1-x) := by omega
  have hclt : 2^L-1-x < 2^L := by omega
  simp only [b2,if_pos hpos,log_add_low hx,hc,b1_add_low hclt]
  split <;> simp

lemma pow_log_bounds {n : ℕ} (hn : n ≠ 0) :
    2^Nat.log 2 n ≤ n ∧ n < 2^(Nat.log 2 n+1) :=
  ⟨Nat.pow_log_le_self _ hn, Nat.lt_pow_succ_log_self (by decide) _⟩

lemma b2_lt {n L : ℕ} (hn : n < 2^L) : b2 n < 2^L := by
  by_cases hz : n = 0
  · simp [hz,b2]
  let v := Nat.log 2 n
  obtain ⟨hlo,hhi⟩ := pow_log_bounds hz
  change 2^v ≤ n at hlo
  change n < 2^(v+1) at hhi
  have hx : n-2^v < 2^v := by rw [pow_succ] at hhi; omega
  have hs : 2^v+(n-2^v) = n := by omega
  have hb := b2_add_low hx
  rw [hs] at hb
  rw [hb]
  have hv : v < L := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show v+1 ≤ L by omega)
  rw [pow_succ] at hh
  split
  · rename_i h
    have := (pow_log_bounds (Nat.ne_zero_of_lt h)).1
    omega
  · omega

lemma span_zeros (q : ℕ) : span (List.replicate q 0) = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ,span,ih,Nat.add_comm]

lemma enc_zeros (q : ℕ) : enc (List.replicate q 0)+1 = 2^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [List.replicate_succ,enc,pow_zero,one_mul,pow_succ,← ih]
    ring

lemma b2_zeros (q : ℕ) : b2 (enc (List.replicate q 0)) = enc (List.replicate q 0) := by
  cases q with
  | zero => decide
  | succ q =>
    have h : 0 < (2:ℕ)^q := by positivity
    have he := enc_zeros (q+1)
    rw [pow_succ] at he
    have heq : enc (List.replicate (q+1) 0) = 2^q + (2^q-1) := by omega
    rw [heq,b2_add_low (show 2^q-1 < 2^q by omega)]
    simp

lemma span_log {ds : List ℕ} (h : ds ≠ []) : Nat.log 2 (enc ds)+1 = span ds := by
  induction ds using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ds d ih =>
    simp [log_enc_snoc,span_append,span,Nat.add_assoc]

lemma b1_snoc (ds : List ℕ) (d : ℕ) : b1 (enc (ds++[d])) = span ds := by
  rw [enc_snoc]
  have he : enc ds < 2^(span ds+d) := lt_of_lt_of_le (enc_lt_pow ds)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [b1_add_low he]
  cases ds with
  | nil => rfl
  | cons e es =>
    rw [if_pos (show 0 < enc (e::es) by simp [enc])]
    exact span_log (by simp)

def up (ds : List ℕ) (p q : ℕ) := ds ++ [p+1] ++ List.replicate q 0
def filled (ds : List ℕ) (p q : ℕ) := ds ++ [p,0] ++ List.replicate q 0

lemma b2_fill (ds : List ℕ) (p q : ℕ) : b2 (enc (up ds p q)) = enc (filled ds p q) := by
  let z : ℕ := 2^(span ds+p)
  let t : ℕ := 2^(span ds+p+1+q)
  let u := enc (up ds p q)
  have hz : 0 < z := by dsimp [z]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hzt : z ≤ t := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : enc ds < z := lt_of_lt_of_le (enc_lt_pow ds)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have zq := enc_zeros q
  have hu : u + 2*z = 2*t + enc ds := by
    dsimp [u,up,t,z]
    simp only [enc_append, span_append, span, enc, Nat.add_zero, Nat.mul_zero,
      Nat.zero_add, Nat.mul_one, pow_add,pow_one]
    rw [← zq]
    ring
  have hfill : enc (filled ds p q) = u + z := by
    dsimp [u, filled, up,z]
    simp only [enc_append,span_append,span,enc,Nat.add_zero,Nat.mul_zero,Nat.zero_add,
      Nat.mul_one,pow_add,pow_one,pow_zero,one_mul]
    ring
  have hu0 : t ≤ u := by
    have h2 : 2*z ≤ t := by
      dsimp [z,t]
      rw [pow_add _ (span ds+p+1) q,pow_succ]
      have hq : 0 < (2:ℕ)^q := by positivity
      simpa [Nat.mul_comm 2 (2^(span ds+p))] using
        Nat.le_mul_of_pos_right (2^(span ds+p)*2) hq
    omega
  have hul : u-t < t := by omega
  have hb := b2_add_low (L:=span ds+p+1+q) (x:=u-t) hul
  change b2 (t+(u-t)) = t+(u-t) + (if 0 < t-1-(u-t) then 2^Nat.log 2 (t-1-(u-t)) else 0) at hb
  rw [show t+(u-t)=u by omega,if_pos (by omega)] at hb
  have hlog : Nat.log 2 (t-1-(u-t)) = span ds+p := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · change z ≤ _
      omega
    · rw [pow_succ]
      change _ < z*2
      omega
  rw [hlog] at hb
  exact hb.trans hfill.symm

lemma gap_cases (ds : List ℕ) :
    (∃ q, ds = List.replicate q 0) ∨ ∃ front p q, ds = up front p q := by
  induction ds with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons d ds ih =>
    rcases ih with ⟨q,rfl⟩ | ⟨front,p,q,rfl⟩
    · cases d with
      | zero => exact Or.inl ⟨q+1,by simp [List.replicate_succ]⟩
      | succ d => exact Or.inr ⟨[],d,q,rfl⟩
    · exact Or.inr ⟨d::front,p,q,rfl⟩

lemma wt_b2 (n : ℕ) : wt (b2 n) ≤ wt n + 1 := by
  obtain ⟨ds,rfl⟩ := enc_surjective n
  rcases gap_cases ds with ⟨q,rfl⟩ | ⟨front,p,q,rfl⟩
  · rw [b2_zeros]; omega
  · rw [b2_fill,wt_enc,wt_enc]
    simp [filled,up]
    omega

lemma smaller {n : ℕ} (hn : 0 < n) :
    n-2^Nat.log 2 n < n ∧ b2 (n-2^Nat.log 2 n) < n := by
  obtain ⟨hlo,hhi⟩ := pow_log_bounds hn.ne'
  rw [pow_succ] at hhi
  have hp : 0 < (2:ℕ)^Nat.log 2 n := by positivity
  exact ⟨by omega,lt_of_lt_of_le (b2_lt (by omega)) hlo⟩

lemma pf_agree (n k f g : ℕ) (hf : n < f) (hg : n < g) : Pf f n k = Pf g n k := by
  induction n using Nat.strong_induction_on generalizing k f g with
  | h n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        by_cases h : n=0 ∨ k=1
        · simp [Pf,h]
        obtain ⟨ha,hb⟩ := smaller (n:=n) (by rcases not_or.mp h with ⟨hpp,_⟩; omega)
        simp only [Pf,if_neg h,ih _ ha (k-1) f g (by omega) (by omega),
          ih _ hb k f g (by omega) (by omega)]

lemma P_zero (k : ℕ) : P 0 k = if k<3 then 1 else 0 := by simp [P,Pf]
lemma P_one (n : ℕ) : P n 1 = 1 := by
  cases n <;> simp [P,Pf]

lemma snoc_children (ds : List ℕ) (d : ℕ) :
    enc ds < enc (ds++[d]) ∧ b2 (enc ds) < enc (ds++[d]) := by
  rw [enc_snoc]
  have he : enc ds < 2^(span ds+d) := lt_of_lt_of_le (enc_lt_pow ds)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb := b2_lt he
  omega

lemma P_snoc (ds : List ℕ) (d j : ℕ) : P (enc (ds++[d])) (j+2) =
    (ds.length+2)*(d+1)*P (enc ds) (j+1) + P (b2 (enc ds)) (j+2) := by
  let n := enc (ds++[d])
  have h0 : n ≠ 0 := by have := (snoc_children ds d).1; omega
  have hlow : n - 2^Nat.log 2 n = enc ds := by
    dsimp [n]; rw [log_enc_snoc,enc_snoc]; omega
  have hgap : Nat.log 2 n - b1 n + 1 = d+1 := by
    dsimp [n]; rw [log_enc_snoc,b1_snoc]; omega
  change Pf (n+1) n (j+2) = _
  rw [Pf,if_neg (by omega),hlow,hgap, wt_enc, show j+2-1=j+1 by omega]
  obtain ⟨ha,hb⟩ := snoc_children ds d
  rw [pf_agree (enc ds) (j+1) n (enc ds + 1) ha (by omega),
    pf_agree (b2 (enc ds)) (j+2) n (b2 (enc ds) + 1) hb (by omega)]
  unfold P
  ring

lemma P_vanish (n j : ℕ) (hj : wt n+2 < j) : P n j = 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    obtain ⟨ds,rfl⟩ := enc_surjective n
    cases ds using List.reverseRecOn with
    | nil =>
      change P 0 j = 0
      rw [P_zero,if_neg (by omega)]
    | append_singleton ds d =>
      obtain ⟨ha,hb⟩ := snoc_children ds d
      rw [wt_enc, List.length_append] at hj
      simp only [List.length_cons,List.length_nil] at hj
      have hw := wt_b2 (enc ds)
      rw [wt_enc] at hw
      obtain ⟨j,rfl⟩ : ∃ q, j=q+2 := ⟨j-2,by omega⟩
      rw [P_snoc,ih _ ha (j+1) (by rw [wt_enc]; omega),ih _ hb (j+2) (by omega)]
      simp

def horner {R : Type*} [CommSemiring R] (n : ℕ) (z : R) : ℕ → R
  | 0 => 0
  | k+1 => horner n z k*z + (P n (k+1) : R)

lemma horner_succ {R : Type*} [CommSemiring R] (n : ℕ) (z : R) (j : ℕ) :
    horner n z (j+1) = horner n z j*z + (P n (j+1) : R) := rfl

def row {R : Type*} [CommSemiring R] (n : ℕ) (z : R) : R := horner n z (wt n+2)

lemma horner_snoc {R : Type*} [CommSemiring R] (ds : List ℕ) (d L : ℕ) (z : R) :
    horner (enc (ds++[d])) z (L+1) =
      (((ds.length+2)*(d+1) : ℕ) : R) * horner (enc ds) z L +
      horner (b2 (enc ds)) z (L+1) := by
  induction L with
  | zero => simp [horner,P_one]
  | succ L ih =>
    rw [horner,ih,horner_succ (enc ds) z L,horner_succ (b2 (enc ds)) z (L+1),P_snoc]
    push_cast
    ring

lemma row_zero {R : Type*} [CommSemiring R] (z : R) : row 0 z = 1+z := by
  simp [row,horner,wt,P_zero,add_comm]

lemma row_snoc_zeros {R : Type*} [CommSemiring R] (q d : ℕ) (z : R) :
    row (enc (List.replicate q 0 ++ [d])) z =
      (((q+2)*(d+1) : ℕ) : R) * row (enc (List.replicate q 0)) z +
      row (enc (List.replicate q 0)) z * z := by
  let ds := List.replicate q 0
  have he : wt (enc ds) = q := by simp [ds,wt_enc]
  have hz : wt (enc (ds++[d])) = q+1 := by simp [ds,wt_enc]
  have hv := P_vanish (enc ds) (q+3) (by omega)
  change row (enc (ds++[d])) z = _ * row (enc ds) z + row (enc ds) z * z
  unfold row
  rw [hz,he,show q+1+2=q+2+1 by omega,horner_snoc]
  simp only [ds,List.length_replicate,b2_zeros]
  rw [horner_succ (enc (List.replicate q 0)) z (q+2),hv]
  simp

lemma row_snoc_fill {R : Type*} [CommSemiring R] (front : List ℕ) (p q d : ℕ) (z : R) :
    row (enc (up front p q ++ [d])) z =
      ((((up front p q).length+2)*(d+1) : ℕ) : R) * row (enc (up front p q)) z +
      row (enc (filled front p q)) z := by
  unfold row
  simp only [wt_enc,List.length_append,List.length_singleton]
  rw [show (up front p q).length+1+2 = (up front p q).length+2+1 by omega,
    horner_snoc,b2_fill]
  simp [up,filled,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma horner_sum {R : Type*} [CommSemiring R] (k L : ℕ) (z : R) :
    horner k z L = ∑ i ∈ Finset.range L, z^i*(P k (L-i) : R) := by
  induction L with
  | zero => simp [horner]
  | succ L ih =>
    rw [horner_succ,ih,Finset.sum_range_succ', Finset.sum_mul]
    simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul,Nat.sub_zero,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro _ _
    ring

lemma sum_one_to {R : Type*} [AddCommMonoid R] (f : ℕ → R) (L : ℕ) :
    ∑ i ∈ Finset.Icc 1 L, f i = ∑ i ∈ Finset.range L, f (i+1) := by
  have he : Finset.Icc 1 L = (Finset.range L).image (fun i : ℕ => i+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h
      exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,Finset.sum_image]
  intro i hi j hj he
  exact Nat.add_right_cancel he

lemma original_row {R : Type*} [CommSemiring R] (k : ℕ) (z : R) :
    ∑ i ∈ Finset.Icc 1 (wt k+2), z^(i-1)*(T k i : R) = row k z := by
  rw [sum_one_to,row,horner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.add_sub_cancel,T,show wt k+3-(i+1)=wt k+2-i by omega]

lemma scaled_zero_tail (q d m : ℕ) :
    ((q+2)*(d+1))*((q+1).factorial * W (List.replicate q 0) m) +
    ((q+1).factorial*W (List.replicate q 0) m)*m =
    (q+2).factorial * W (List.replicate q 0 ++ [d]) m := by
  rw [W_last_zero_prefix,W_zeros,Nat.factorial_succ (q+1)]
  have hc := Nat.choose_succ_right_eq (m+(q+1)) (q+1)
  rw [show m+(q+1)-(q+1)=m by omega] at hc
  let f := (q+1).factorial
  let w := (m+(q+1)).choose (q+1)
  let c := (m+(q+1)).choose (q+2)
  change c*(q+2) = w*m at hc
  change _ = (q+2)*f*((d+1)*w+c)
  calc
    _ = (q+2)*f*((d+1)*w) + f*(w*m) := by dsimp [f,w]; ring
    _ = _ := by rw [← hc]; ring

theorem row_count (n m : ℕ) : row n m = (wt n+1).factorial * V n m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨ds,rfl⟩ := enc_surjective n
    cases ds using List.reverseRecOn with
    | nil => simp [enc,row_zero,wt,V_zero,Nat.add_comm]
    | append_singleton ds d =>
      obtain ⟨ha,hb⟩ := snoc_children ds d
      rcases gap_cases ds with ⟨q,rfl⟩ | ⟨f,p,q,rfl⟩
      · rw [row_snoc_zeros,ih _ ha, V_enc,V_enc,wt_enc, wt_enc]
        simp only [List.length_append,List.length_replicate,List.length_singleton,Nat.cast_id]
        exact scaled_zero_tail q d m
      · rw [b2_fill] at hb
        rw [row_snoc_fill, ih _ ha, ih _ hb, V_enc,V_enc,V_enc, wt_enc,wt_enc,wt_enc]
        have hlen : (filled f p q).length = (up f p q).length+1 := by
          simp [up,filled]; omega
        rw [hlen,List.length_append,List.length_singleton, show W (up f p q++[d]) m =
          (d+1)*W (up f p q) m+W (filled f p q) m from W_fill f p q d m]
        rw [Nat.factorial_succ ((up f p q).length + 1)]
        simp only [Nat.cast_id]
        ring

theorem row_neg_one (n : ℕ) : row n (-1 : ℤ) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨ds,rfl⟩ := enc_surjective n
    cases ds using List.reverseRecOn with
    | nil => simp [enc,row_zero]
    | append_singleton ds d =>
      obtain ⟨ha,hb⟩ := snoc_children ds d
      rcases gap_cases ds with ⟨q,rfl⟩ | ⟨f,p,q,rfl⟩
      · simp [row_snoc_zeros, ih _ ha]
      · rw [b2_fill] at hb
        simp [row_snoc_fill, ih _ ha, ih _ hb]

theorem fourth (m k : ℕ) : ∑ i ∈ Finset.Icc 1 (wt k + 2), m ^ (i - 1) * T k i =
      (wt k + 1).factorial * A347205 (2 ^ m * (2 * k + 1)) := by
  simpa [V] using (original_row k m).trans (row_count k m)

theorem first (k : ℕ) : T k 1 = (wt k + 1).factorial * A347205 k := by
  have hh := fourth 0 k
  rw [sum_one_to] at hh
  simp only [Nat.add_sub_cancel,Finset.sum_range_succ',pow_zero,one_mul,zero_pow (Nat.succ_ne_zero _),
    zero_mul,Finset.sum_const_zero,zero_add,A_odd] at hh
  exact hh

theorem second (k : ℕ) : ∑ i ∈ Finset.Icc 1 (wt k + 2), (-1 : ℤ)^i*(T k i : ℤ) = 0 := by
  have hh := (original_row k (-1 : ℤ)).trans (row_neg_one k)
  calc
    _ = -∑ i ∈ Finset.Icc 1 (wt k + 2), (-1 : ℤ)^(i-1)*(T k i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
      rw [pow_succ,Nat.add_sub_cancel]
      ring
    _ = 0 := by rw [hh,neg_zero]

lemma wt_odd (k : ℕ) : wt (2*k+1) = wt k + 1 := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  have h := wt_enc (0::ds)
  simpa [enc,wt_enc] using h

lemma wt_even (k : ℕ) : wt (2*k) = wt k := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  cases ds with
  | nil => simp [enc]
  | cons d ds =>
    change wt (2*(2^d*(2*enc ds+1))) = wt (enc (d::ds))
    rw [show 2*(2^d*(2*enc ds+1)) = enc ((d+1)::ds) by simp [enc,pow_succ']; ring,
      wt_enc,wt_enc]
    rfl

lemma V_odd (k m : ℕ) : V (2*k+1) m = ∑ j ∈ Finset.range (m+1), V k j := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  have h := V_enc (0::ds) m
  simpa [enc,W,V_enc] using h

lemma V_even (k m : ℕ) : V (2*k) m + V k 0 = V k (m+1) := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  cases ds with
  | nil => simp [enc,V_zero]
  | cons d ds =>
    have he : 2*enc (d::ds) = enc ((d+1)::ds) := by simp [enc,pow_succ']; ring
    rw [he,V_enc,V_enc,V_enc]
    simp only [W]
    rw [Finset.sum_range_succ' (fun j => W ds (d+j)) (m+1)]
    simp [Nat.add_comm,Nat.add_left_comm]

lemma sum_pairs (N : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (2*N), f k =
    ∑ k ∈ Finset.range N, (f (2*k) + f (2*k+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

def S (n h m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2^n), if wt k = h then (V k m : ℤ) else 0

lemma S_step (n h m : ℕ) : S (n+1) (h+1) m =
    S n (h+1) (m+1) - S n (h+1) 0 + ∑ j ∈ Finset.range (m+1), S n h j := by
  unfold S
  rw [pow_succ',sum_pairs,← Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.range (m+1)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [wt_odd, wt_even, V_odd, Nat.cast_sum, Nat.add_right_cancel_iff]
  have ev : (V (2*k) m : ℤ) + V k 0 = V k (m+1) := by exact_mod_cast V_even k m
  by_cases hh : wt k = h <;> by_cases hs : wt k = h+1 <;> simp [hh, hs] <;> omega

lemma wt_zero_iff (k : ℕ) : wt k = 0 ↔ k = 0 := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  rw [wt_enc]
  cases ds <;> simp [enc]

lemma S_zero_weight (n m : ℕ) : S n 0 m = m+1 := by
  simp [S,wt_zero_iff,V_zero]

lemma sum_offset_choose (n h m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (((n+j+1).choose h : ℕ) : ℤ) =
    ((n+m+2).choose (h+1) : ℤ) - ((n+1).choose (h+1) : ℤ) := by
  induction m with
  | zero => simp [Nat.choose_succ_succ (n+1) h]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,show n+(m+1)+2=(n+m+2)+1 by omega,
      show n+(m+1)+1=n+m+2 by omega,Nat.choose_succ_succ (n+m+2) h]
    push_cast
    ring

def determinant (n h m : ℕ) : ℤ :=
  (n.choose h : ℤ) * (n+m+1).choose (h+1) -
  (n.choose (h+1) : ℤ) * (n+m+1).choose h

lemma determinant_step (n h m : ℕ) : determinant (n+1) (h+1) m =
    determinant n (h+1) (m+1) - determinant n (h+1) 0 +
    ∑ j ∈ Finset.range (m+1), determinant n h j := by
  unfold determinant
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_offset_choose, sum_offset_choose]
  rw [Nat.choose_succ_succ n (h+1),Nat.choose_succ_succ n h]
  simp only [show n+1+m+1=n+m+2 by omega,show n+(m+1)+1=n+m+2 by omega]
  push_cast
  ring

theorem weight_total (n h m : ℕ) : S n h m = determinant n h m := by
  induction n generalizing h m with
  | zero =>
    cases h <;> simp [S,determinant,wt,V_zero]
  | succ n ih =>
    cases h with
    | zero =>
      rw [S_zero_weight]
      simp [determinant]
      omega
    | succ h =>
      rw [S_step, determinant_step, ih, ih]
      simp_rw [ih]

def term (r s h : ℕ) : ℤ := (h.factorial : ℤ) * r.choose h * s.choose h

def cut (r s N : ℕ) : ℤ := ∑ h ∈ Finset.range N, term r s h

def matchings (r s : ℕ) : ℤ := cut r s (r+1)

lemma cut_eq {r s N : ℕ} (h : r+1 ≤ N) : cut r s N = matchings r s := by
  symm
  unfold matchings cut
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  simp only [Finset.mem_range,not_lt] at hi
  have hri : r < i := by omega
  simp [term,Nat.choose_eq_zero_of_lt hri]

lemma matchings_comm (r s : ℕ) : matchings r s = matchings s r := by
  rw [← cut_eq (s:=s) (N:=r+s+1) (by omega),← cut_eq (s:=r) (N:=r+s+1) (by omega)]
  apply Finset.sum_congr rfl
  intro h _
  simp [term,mul_right_comm]

lemma term_pascal (r s h : ℕ) : term (r+1) (s+1) (h+1) =
    term r (s+1) (h+1) + (s+1 : ℕ) * term r s h := by
  have hc := Nat.add_one_mul_choose_eq s h
  have hz : ((s+1 : ℕ) : ℤ) * (s.choose h : ℤ) =
      (((s+1).choose (h+1) : ℕ) : ℤ) * ((h+1 : ℕ) : ℤ) := by exact_mod_cast hc
  unfold term
  rw [Nat.choose_succ_succ r h,Nat.factorial_succ]
  push_cast at *
  linear_combination -(h.factorial : ℤ) * r.choose h * hz

lemma cut_step (r s N : ℕ) : cut (r+1) (s+1) (N+1) =
    cut r (s+1) (N+1) + ((s+1 : ℕ) : ℤ)*cut r s N := by
  unfold cut
  rw [Finset.sum_range_succ' (term (r+1) (s+1)),Finset.sum_range_succ' (term r (s+1))]
  simp_rw [term_pascal]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [term]
  ring

lemma matchings_step (r s : ℕ) : matchings (r+1) (s+1) =
    matchings r (s+1) + ((s+1 : ℕ) : ℤ) * matchings r s := by
  unfold matchings
  rw [cut_step,cut_eq (r:=r) (s:=s+1) (by omega)]
  rfl

lemma matchings_step_right (r s : ℕ) : matchings (r+1) (s+1) =
    matchings (r+1) s + ((r+1 : ℕ) : ℤ)*matchings r s := by
  rw [matchings_comm,matchings_step,matchings_comm s (r+1),matchings_comm s r]

lemma matchings_diagonal (n : ℕ) :
    matchings (n+2) (n+4) =
      (2*(n:ℤ)+6)*matchings (n+1) (n+3) - ((n:ℤ)+1)*(n+3)*matchings n (n+2) := by
  have h1 := matchings_step (n+1) (n+3)
  have h2 := matchings_step_right n (n+3)
  have h3 := matchings_step n (n+2)
  push_cast at *
  linear_combination h1 + h2 - ((n:ℤ)+1)*h3

theorem diagonal_eq (n : ℕ) : matchings n (n+2) = A052852 (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [show n+2+2=n+4 by omega,matchings_diagonal,h0,h1]
    conv_rhs => rw [show n+2+1=(n+1)+2 by omega, A052852]
    push_cast
    ring

lemma length_le_span (ds : List ℕ) : ds.length ≤ span ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [span]; omega

lemma wt_le_of_lt {n k : ℕ} (hk : k < 2^n) : wt k ≤ n := by
  obtain ⟨ds,rfl⟩ := enc_surjective k
  rw [wt_enc]
  cases ds using List.reverseRecOn with
  | nil => simp
  | append_singleton ds d =>
    rw [enc_snoc] at hk
    have hb : (2:ℕ)^(span ds+d) < 2^n := by omega
    have hv : span ds+d < n := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    have := length_le_span ds
    simp
    omega

lemma determinant_at_one {n h : ℕ} (hh : h ≤ n) :
    ((h+1 : ℕ) : ℤ)*determinant n h 1 =
      2*(n.choose h : ℤ)*((n+2).choose h : ℤ) := by
  have h1 := Nat.choose_succ_right_eq n h
  have h2 := Nat.choose_succ_right_eq (n+2) h
  zify [hh,show h≤n+2 by omega] at h1 h2
  unfold determinant
  push_cast
  linear_combination (n.choose h : ℤ)*h2 - ((n+2).choose h : ℤ)*h1

lemma scaled_weight {n h : ℕ} (hh : h ≤ n) :
    ((h+1).factorial : ℤ)* S n h 1 = 2*term n (n+2) h := by
  rw [weight_total,Nat.factorial_succ]
  unfold term
  push_cast
  have he := determinant_at_one hh
  push_cast at he
  linear_combination (h.factorial : ℤ) * he

lemma one_row (k : ℕ) : ∑ j ∈ Finset.Icc 1 (wt k+2), (T k j : ℤ) =
    ((wt k+1).factorial : ℤ)*(V k 1 : ℤ) := by
  have h := fourth 1 k
  simp only [one_pow, one_mul] at h
  exact_mod_cast h

theorem third (n : ℕ) :
    ∑ k ∈ Finset.range (2^n), ∑ j ∈ Finset.Icc 1 (wt k+2), (T k j : ℤ) =
      2*A052852 (n+1) := by
  simp_rw [one_row]
  calc
    _ = ∑ k ∈ Finset.range (2^n), ∑ h ∈ Finset.range (n+1),
        (if wt k=h then ((h+1).factorial : ℤ)*V k 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.mem_range,show wt k < n+1 from Nat.lt_succ_of_le
        (wt_le_of_lt (Finset.mem_range.mp hk))]
    _ = ∑ h ∈ Finset.range (n+1), ((h+1).factorial : ℤ)*S n h 1 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      simp only [S,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ = 2 * matchings n (n+2) := by
      unfold matchings cut
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      exact scaled_weight (by have := Finset.mem_range.mp hh; omega)
    _ = _ := by rw [diagonal_eq]

end Kurkov

theorem OMA.solution : type_of% @OMA.S_oeis_a358631.main :=
  ⟨Kurkov.first, Kurkov.second, Kurkov.third, Kurkov.fourth⟩
