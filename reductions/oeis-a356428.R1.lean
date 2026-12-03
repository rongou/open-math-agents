import OMAStatements.S_oeis_a356428

/-!
# Admissible prime tuples and distinct greatest prime factors

For a prescribed K the sequence of coefficients satisfies
`(K+1-j) * a j = (K-j) * a (j+2)`. All coefficients are positive and strictly
increasing up to K+1. The proof constructs them by clearing the denominators with
powers of K factorial. If the terms `p i = 1 + a i * t` for 1 ≤ i ≤ K+1 are prime,
the integers `(K+1-j) * p j * p (j+1)` make K+1 consecutive orbit states with
strictly increasing greatest prime factors. At t=0 all the linear forms equal one,
so Dickson's conjecture for these admissible families supplies the required tuples.
The finite hypothesis stops at the independently certified 22-phase orbit.
-/

namespace OMA.R_oeis_a356428_R1
open OMA.S_oeis_a356428

private lemma all_factors_le {p r : ℕ} (hr : r.Prime) (cs : List ℕ)
    (hs : ∀ c ∈ cs, 0 < c ∧ c ≤ p) (hd : r ∣ cs.prod) : r ≤ p := by
  induction cs with
  | nil => exact (hr.not_dvd_one (by simpa using hd)).elim
  | cons c cs ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with hc|hc
    · have h := hs c (by simp)
      exact (Nat.le_of_dvd h.1 hc).trans h.2
    · exact ih (fun d hm => hs d (by simp [hm])) hc

lemma gpf_cert (p : ℕ) (cs : List ℕ) (hp : p.Prime)
    (hs : ∀ c ∈ cs, 0 < c ∧ c ≤ p) : gpf (p * cs.prod) = p := by
  have hpos : 0 < cs.prod := List.prod_pos (fun c hc => (hs c hc).1)
  have hn := (Nat.mul_pos hp.pos hpos).ne'
  unfold gpf
  apply le_antisymm
  · apply List.max_le_of_forall_le
    intro r hr
    obtain ⟨hrp, hd⟩ := (Nat.mem_primeFactorsList hn).mp hr
    rcases hrp.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd hp.pos h
    · exact all_factors_le hrp cs hs h
  · apply List.le_max_of_le _ (le_refl p)
    exact (Nat.mem_primeFactorsList hn).mpr ⟨hp,dvd_mul_right _ _⟩

private lemma two_step_order {c a b d e : ℕ} (hc : 0 < c) (hab : a < b)
    (first : (c+1)*d = (c+2)*a) (second : c*e = (c+1)*b) : d < e := by
  have lt : c*(c+1)*d < c*(c+1)*e := calc
    c*(c+1)*d = c*((c+2)*a) := by rw [←first]; ring
    _ = (c*(c+2))*a := by ring
    _ ≤ (c+1)^2*a := Nat.mul_le_mul_right a (by nlinarith)
    _ < (c+1)^2*b := Nat.mul_lt_mul_of_pos_left hab (by positivity)
    _ = (c+1)*((c+1)*b) := by ring
    _ = c*(c+1)*e := by rw [←second]; ring
  exact Nat.lt_of_mul_lt_mul_left lt

lemma increasing_slopes (K : ℕ) (hK : 1 ≤ K) :
    ∃ a : ℕ → ℕ, 0 < a 0 ∧ (∀ j ≤ K, a j < a (j+1)) ∧
      ∀ j < K, (K+1-j)*a j = (K-j)*a (j+2) := by
  let D := K.factorial
  let W := D^(K+1)
  let d : ℕ → ℕ := Nat.twoStepInduction (motive := fun _ => ℕ) (K+1) (D*(K+2))
    (fun j u _ => u*(K+1-j)*(D^2/(K-j)))
  let a (j : ℕ) := d j*D^(K+1-j)
  have hD : 0 < D := Nat.factorial_pos K
  have hW : 0 < W := pow_pos hD _
  have a0 : a 0 = (K+1)*W := by rfl
  have a1 : a 1 = (K+2)*W := by
    change D*(K+2)*D^K=(K+2)*D^(K+1)
    rw [pow_succ]; ring
  have hrec (j : ℕ) (hj : j<K) : (K+1-j)*a j = (K-j)*a (j+2) := by
    have hdiv : K-j ∣ D := Nat.dvd_factorial (by omega) (by omega)
    have hdiv' : K-j ∣ D^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hdiv _
    have de : d (j+2)=d j*(K+1-j)*(D^2/(K-j)) := rfl
    have ex : K+1-j=K+1-(j+2)+2 := by omega
    change (K+1-j)*(d j*D^(K+1-j))=(K-j)*(d (j+2)*D^(K+1-(j+2)))
    conv_lhs => arg 2; arg 2; rw [ex,pow_add]
    rw [de]
    calc (K+1-j)*(d j*(D^(K+1-(j+2))*D^2)) =
        (K+1-j)*(d j*(D^(K+1-(j+2))*((D^2/(K-j))*(K-j)))) := by rw [Nat.div_mul_cancel hdiv']
      _ = _ := by ring
  have grow (j : ℕ) : j ≤ K → a j < a (j+1) := by
    induction j using Nat.twoStepInduction with
    | zero => intro _; rw [a0,a1]; nlinarith
    | one =>
      intro _
      have hr := hrec 0 (by omega)
      simp only [Nat.sub_zero, zero_add, a0] at hr
      rw [a1]
      apply Nat.lt_of_mul_lt_mul_left (a := K)
      rw [←hr]
      nlinarith
    | more j ih _ =>
      intro hb
      apply two_step_order (c := K-(j+1)) (a := a j) (b := a (j+1)) (by omega) (ih (by omega))
      · have e1 : K-(j+1)+1=K-j := by omega
        have e2 : K-(j+1)+2=K+1-j := by omega
        rw [e1,e2]; exact (hrec j (by omega)).symm
      · have e1 : K-(j+1)+1=K+1-(j+1) := by omega
        rw [e1]; exact (hrec (j+1) (by omega)).symm
  exact ⟨a,by rw [a0]; positivity,grow,hrec⟩

private lemma order_until (a : ℕ → ℕ) (K : ℕ) (h : ∀ j ≤ K, a j < a (j+1))
    (i j : ℕ) (hij : i < j) (hj : j ≤ K+1) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := h j (by omega)
    by_cases he : i=j
    · simpa [he] using step
    · exact (ih (by omega) (by omega)).trans step

private lemma member_at (i f : ℕ) (u q : ℕ → ℕ) (hf : i < f)
    (hp : ∀ j ≤ i, 1 < u j ∧ gpf (u j) = q j)
    (hs : ∀ j < i, u j - q j = u (j+1)) : q i ∈ gpfs f (u 0) := by
  induction i generalizing f u q with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨he,hg⟩ := hp 0 (by omega)
      rw [gpfs,if_neg (not_le_of_gt he),hg]
      exact List.mem_cons_self
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨he,hg⟩ := hp 0 (by omega)
      rw [gpfs,if_neg (not_le_of_gt he),hg,hs 0 (by omega)]
      apply List.mem_cons_of_mem
      exact ih f (fun j => u (j+1)) (fun j => q (j+1)) (by omega)
        (fun j hj => hp (j+1) (by omega)) (fun j hj => hs (j+1) (by omega))

private lemma lift_row (K : ℕ) (a : ℕ → ℕ) (t : ℕ)
    (ht : K+1 ≤ t) (h0 : 0 < a 0) (hinc : ∀ j ≤ K, a j < a (j+1))
    (hrec : ∀ j < K, (K+1-j)*a j = (K-j)*a (j+2))
    (hpr : ∀ j ≤ K, (1+a (j+1)*t).Prime) : ∃ n : ℕ, K < OMA.S_oeis_a356428.a n := by
  let p (j : ℕ) := 1+a j*t
  let u (j : ℕ) := (K+1-j)*p j*p (j+1)
  have hpos (j : ℕ) : 0<p j := by dsimp [p]; omega
  have hmono (j : ℕ) (hj : j≤K) : p j < p (j+1) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (hinc j hj) (by omega)) 1
  have base : K+1 ≤ p 0 := by
    have le := Nat.mul_le_mul_right t h0
    dsimp [p]; nlinarith
  have factors (j : ℕ) (hj : j≤K) : 1 < u j ∧ gpf (u j)=p (j+1) := by
    have h1 := hmono j hj
    have h2 := order_until p K hmono 0 (j+1) (by omega) (by omega)
    have h3 : K+1-j ≤ p (j+1) := by omega
    have hs : ∀ d ∈ ([K+1-j,p j] : List ℕ), 0<d ∧ d≤p (j+1) := by
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with h|h <;> subst d
      · exact ⟨by omega,h3⟩
      · exact ⟨hpos j,by omega⟩
    constructor
    · have hm := Nat.mul_pos (show 0<K+1-j by omega) (hpos j)
      have hq := (hpr j hj).two_le
      change 2 ≤ (K+1-j)*p j*p (j+1)
      have hle : p (j+1) ≤ (K+1-j)*p j*p (j+1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (p (j+1)) (show 1 ≤ (K+1-j)*p j from hm)
      exact le_trans hq hle
    · simpa [u,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using gpf_cert (p (j+1)) _ (hpr j hj) hs
  have step (j : ℕ) (hj : j<K) : u j - p (j+1) = u (j+1) := by
    have he : (K+1-j)*p j = (K-j)*p (j+2)+1 := calc
      (K+1-j)*p j = (K+1-j)+((K+1-j)*a j)*t := by dsimp [p]; ring
      _ = ((K-j)+1)+((K-j)*a (j+2))*t := by rw [hrec j hj]; omega
      _ = (K-j)*p (j+2)+1 := by dsimp [p]; ring
    have he' : u j = u (j+1)+p (j+1) := calc
      u j = ((K-j)*p (j+2)+1)*p (j+1) := by change ((K+1-j)*p j)*p (j+1) = _; rw [he]
      _ = u (j+1)+p (j+1) := by dsimp [u]; rw [show K+1-(j+1)=K-j by omega]; ring
    omega
  have hu : K < u 0 := by
    have hp0 := hpos 0
    have ho := hpos 1
    change K < (K+1-0)*p 0*p 1
    simp only [Nat.sub_zero]
    have ha := Nat.mul_le_mul_left (K+1) (show 1 ≤ p 0 from hp0)
    have hb := Nat.mul_le_mul_left ((K+1)*p 0) (show 1 ≤ p 1 from ho)
    simp only [mul_one] at ha hb
    omega
  let e : Fin (K+1) → ℕ := fun i => p (i.val+1)
  have einj : Function.Injective e := by
    apply StrictMono.injective
    intro i j hij
    exact order_until p K hmono (i.val+1) (j.val+1) (by exact Nat.succ_lt_succ hij) (by omega)
  have sub : Finset.univ.image e ⊆ (gpfs (u 0) (u 0)).toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    apply List.mem_toFinset.mpr
    exact member_at i.val (u 0) u (fun j=>p (j+1)) (by omega)
      (fun j hj=>factors j (by omega)) (fun j hj=>step j (by omega))
  refine ⟨u 0,?_⟩
  simpa [OMA.S_oeis_a356428.a,Finset.card_image_of_injective _ einj] using Finset.card_le_card sub

/-- The finite starting range, including an orbit with 22 phases. -/
def H1 : Prop := ∀ B : ℕ, B ≤ 21 → ∃ n : ℕ, B < OMA.S_oeis_a356428.a n

/-- In the larger range only a family of linear prime tuples is required. The coefficients
are increasing and satisfy a two-step balance relation. Each form has constant term one. -/
def H2 : Prop := ∀ K : ℕ, 21 < K → ∃ a : ℕ → ℕ, ∃ t : ℕ, K+1 ≤ t ∧ 0 < a 0 ∧
    (∀ j ≤ K, a j < a (j+1)) ∧ (∀ j < K, (K+1-j)*a j = (K-j)*a (j+2)) ∧
    (∀ j ≤ K, (1+a (j+1)*t).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356428.main := by
  intro finite tuples B
  by_cases h : B ≤ 21
  · exact finite B h
  · obtain ⟨a,t,ht,h0,hi,hr,hp⟩ := tuples B (by omega)
    exact lift_row B a t ht h0 hi hr hp

/-- The homogeneous-slope special case of Dickson's conjecture suffices: any finite
collection of positive linear forms `1+s*t` is admissible at every prime (take t=0). -/
lemma of_dickson (hd : ∀ S : Finset ℕ, (∀ s ∈ S, 0<s) → ∀ T : ℕ,
    ∃ t : ℕ, T ≤ t ∧ ∀ s ∈ S, (1+s*t).Prime) : H2 := by
  intro K hk
  obtain ⟨a,h0,hi,hr⟩ := increasing_slopes K (by omega)
  let S := (Finset.range (K+1)).image (fun j=>a (j+1))
  have spos : ∀ s ∈ S, 0<s := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have h := order_until a K hi 0 (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)
    omega
  obtain ⟨t,ht,hp⟩ := hd S spos (K+1)
  exact ⟨a,t,ht,h0,hi,hr,fun j hj => hp _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)⟩

end OMA.R_oeis_a356428_R1
