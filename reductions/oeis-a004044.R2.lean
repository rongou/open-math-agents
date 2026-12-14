import OMAStatements.S_oeis_a004044
import Mathlib

/-! Spectral obstruction for the ternary radius-one covering problem. The
disjoint description of the ball is adapted from the ball cardinality proof in
@mushfique-dgist, PR #185163. The Hamming upper construction and length
estimate are reproduced from @ZedingZhang, PR #9141. The weighted identity, the tensor spectral certificate, and the
multiplicity estimates below use it for the ball operator. -/
namespace OMA.R_oeis_a004044_R2
open OMA.S_oeis_a004044

private theorem weightedBall {n : ℕ} (c : Fin n → Fin 3) (f : (Fin n → Fin 3) → ℤ) :
    (∑ x ∈ Finset.univ.filter (fun x => hammingDist x c ≤ 1),f x) =
    f c + ∑ i, ∑ u ∈ Finset.univ.erase (c i), f (Function.update c i u) := by
  classical
  let sides (i : Fin n) : Finset (Fin n → Fin 3) :=
    (Finset.univ.erase (c i)).image (Function.update c i)
  let near : Finset (Fin n → Fin 3) := Finset.univ.biUnion sides
  have heq : Finset.univ.filter (fun x => hammingDist x c ≤ 1) = insert c near := by
    ext x
    rw [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro hdist
      have hdist1 : hammingDist x c ≤ 1 := hdist.2
      by_cases hx : x = c
      · exact Or.inl hx
      · right
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have hone := Finset.card_le_one.mp hdist1
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
          ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩⟩
        funext j
        by_cases hji : j = i
        · simp [hji]
        · rw [Function.update_of_ne hji]
          by_contra hd
          exact hji (hone j (by simp [Ne.symm hd]) i (by simp [hi]))
    · rintro (rfl | hx_near)
      · exact ⟨Finset.mem_univ _, by simp⟩
      · obtain ⟨i, _, hi_sides⟩ := Finset.mem_biUnion.mp hx_near
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi_sides
        refine ⟨Finset.mem_univ _, ?_⟩
        change (Finset.univ.filter (fun j => Function.update c i b j ≠ c j)).card ≤ 1
        calc (Finset.univ.filter (fun j => Function.update c i b j ≠ c j)).card
            ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
              intro j hj
              by_contra hji
              have hne : j ≠ i := by simpa using hji
              exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne hne b c))
          _ = 1 := Finset.card_singleton i
  have hc_not : c ∉ near := by
    intro hc_near
    obtain ⟨i, _, hi_sides⟩ := Finset.mem_biUnion.mp hc_near
    obtain ⟨b, hb_er, heq'⟩ := Finset.mem_image.mp hi_sides
    exact (Finset.mem_erase.mp hb_er).1 (by simpa using congrFun heq' i)
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → Disjoint (sides i) (sides j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨bi, hbi_er, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨bj, _, heq'⟩
    have hci := congrFun heq' i
    rw [Function.update_self, Function.update_of_ne hij] at hci
    exact (Finset.mem_erase.mp hbi_er).1 hci.symm
  rw [heq,Finset.sum_insert hc_not]
  congr 1
  rw [show near=Finset.univ.biUnion sides from rfl,Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_image (fun a _ b _ eq => by simpa using congrFun eq i)

/-- A finite real/integer orthogonal expansion with a common normalization.
This is used with the product of three explicit integer vectors. -/
private theorem bilinear {X S : Type} [Fintype X] [DecidableEq X] [Fintype S]
    (w : S→ℤ) (ch : S→X→ℤ) (K : ℤ)
    (orth : ∀ x y, (∑ s, w s * ch s x * ch s y) = if x=y then K else 0)
    (u v : X→ℤ) :
    (∑ s, w s * (∑ x, u x * ch s x) * (∑ y, v y * ch s y)) = K * ∑ x, u x*v x := by
  calc
    _ = ∑ s, ∑ x, ∑ y, w s * ch s x * ch s y * (u x*v y) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, (∑ s, w s * ch s x * ch s y) * (u x*v y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = K * ∑ x, u x*v x := by
      simp only [orth,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]

set_option maxHeartbeats 1600000 in
/-- The gap between -1 and 2 in the spectrum of the ternary ball operator,
with the constant component retained separately. -/
theorem coveringSpectralGap (n : ℕ) (mod3 : n%3=2) (C : Finset (Fin n → Fin 3)) :
    let b := fun x => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    let f := fun x => if x∈C then (1:ℤ) else 0
    let s : ℤ := 1+2*n
    (s+1)*(s-2)*(C.card:ℤ)^2 ≤ (3:ℤ)^n * ∑ x, (b x + f x)*(b x - 2*f x) := by
  classical
  let basis (i x : Fin 3) : ℤ := if i=0 then 1 else if i=1 then
    (if x=0 then 1 else if x=1 then -1 else 0) else (if x=2 then -2 else 1)
  let weight (i : Fin 3) : ℤ := if i=0 then 2 else if i=1 then 3 else 1
  let digit (i : Fin 3) : ℤ := if i=0 then 2 else -1
  have oneOrth : ∀ x y : Fin 3, (∑ i, weight i*basis i x*basis i y) = if x=y then 6 else 0 := by
    decide +kernel
  have oneSide : ∀ i x : Fin 3, (∑ u ∈ Finset.univ.erase x, basis i u) = digit i*basis i x := by
    decide +kernel
  let ch (i x : Fin n → Fin 3) : ℤ := ∏ j, basis (i j) (x j)
  let w (i : Fin n → Fin 3) : ℤ := ∏ j, weight (i j)
  let lam (i : Fin n → Fin 3) : ℤ := 1+∑ j, digit (i j)
  have orth (x y : Fin n → Fin 3) : (∑ i, w i*ch i x*ch i y) = if x=y then (6:ℤ)^n else 0 := by
    calc
      _ = ∑ i : Fin n → Fin 3, ∏ j, (weight (i j)*basis (i j) (x j)*basis (i j) (y j)) := by
        simp only [w,ch,Finset.prod_mul_distrib]
      _ = ∏ j, ∑ t : Fin 3, weight t*basis t (x j)*basis t (y j) := (Fintype.prod_sum (fun (j : Fin n) (t : Fin 3) => weight t*basis t (x j)*basis t (y j))).symm
      _ = _ := by
        simp only [oneOrth]
        by_cases eq : x=y
        · simp [eq]
        · obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
          rw [if_neg eq]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have ball (i c : Fin n → Fin 3) :
      (∑ x ∈ Finset.univ.filter (fun x => hammingDist x c ≤ 1), ch i x) = lam i * ch i c := by
    rw [weightedBall]
    have side (j : Fin n) : (∑ u ∈ Finset.univ.erase (c j), ch i (Function.update c j u)) = digit (i j)*ch i c := by
      let tail := ∏ k ∈ Finset.univ.erase j, basis (i k) (c k)
      have expand (u : Fin 3) : ch i (Function.update c j u)=basis (i j) u * tail := by
        dsimp only [ch,tail]
        rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have original : ch i c = basis (i j) (c j)*tail := by simpa using expand (c j)
      simp only [expand,←Finset.sum_mul,oneSide,original,mul_assoc]
    simp only [side,lam,Finset.sum_mul,add_mul,one_mul]
  let b := fun x : Fin n→Fin 3 => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
  let f := fun x : Fin n→Fin 3 => if x∈C then (1:ℤ) else 0
  let tx (u : (Fin n→Fin 3)→ℤ) i := ∑ x, u x * ch i x
  have fc (i) : tx f i = ∑ c ∈ C,ch i c := by
    simp [tx,f,ite_mul,Finset.sum_ite_mem]
  have bc (i) : tx b i = lam i * tx f i := by
    rw [fc,Finset.mul_sum]
    change (∑ x, ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ) * ch i x) = _
    calc
      _ = ∑ x, ∑ c ∈ C, if hammingDist x c ≤ 1 then ch i x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [←ball i c,Finset.sum_filter]
  have factor (i) : tx (fun x => b x+f x) i * tx (fun x => b x-2*f x) i =
      (lam i+1)*(lam i-2)*(tx f i)^2 := by
    have plus : tx (fun x => b x+f x) i = tx b i+tx f i := by simp [tx,add_mul,Finset.sum_add_distrib]
    have minus : tx (fun x => b x-2*f x) i = tx b i-2*tx f i := by
      simp [tx,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
    rw [plus,minus,bc]
    ring
  have gap (i) : 0 ≤ (lam i+1)*(lam i-2) := by
    let z := ∑ j, (if i j=0 then (1:ℤ) else 0)
    have digitForm (a : Fin 3) : digit a = (-1:ℤ)+3*(if a=0 then 1 else 0) := by
      by_cases h : a=0 <;> simp [digit,h]
    have eigen : lam i = 1-(n:ℤ)+3*z := by
      simp only [lam,digitForm,z,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    have nrepr : n=3*(n/3)+2 := by omega
    have ncast : (n:ℤ)=3*(n/3 : ℕ)+2 := by exact_mod_cast nrepr
    have alternatives : lam i ≤ -1 ∨ 2 ≤ lam i := by omega
    rcases alternatives with le|ge
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  let zeroWord : Fin n → Fin 3 := fun _ => 0
  let s : ℤ := 1+2*n
  have wzero : w zeroWord = 2^n := by simp [w,zeroWord,weight]
  have lzero : lam zeroWord=s := by simp [lam,zeroWord,digit,s,mul_comm]
  have tzero : tx f zeroWord = C.card := by simp [fc,ch,zeroWord,basis]
  let term (i : Fin n→Fin 3) := w i * ((lam i+1)*(lam i-2)*(tx f i)^2)
  have positive (i) : 0 ≤ term i := by
    have posW : 0 ≤ w i := Finset.prod_nonneg (fun j _ => by dsimp [weight]; split_ifs <;> decide)
    exact mul_nonneg posW (mul_nonneg (gap i) (sq_nonneg _))
  have single : term zeroWord ≤ ∑ i, term i := Finset.single_le_sum (fun i _ => positive i) (Finset.mem_univ _)
  have sumEq : (∑ i, term i) = (6:ℤ)^n * ∑ x, (b x+f x)*(b x-2*f x) := by
    rw [←bilinear w ch _ orth]
    apply Finset.sum_congr rfl
    intro i _
    change w i * _ = w i * tx (fun x => b x+f x) i * tx (fun x => b x-2*f x) i
    rw [mul_assoc (w i),factor]
  rw [sumEq] at single
  change w zeroWord * ((lam zeroWord+1)*(lam zeroWord-2)*(tx f zeroWord)^2) ≤ _ at single
  rw [wzero,lzero,tzero,show (6:ℤ)^n=2^n*3^n by rw [←mul_pow]; norm_num,mul_assoc ((2:ℤ)^n) (3^n)] at single
  exact le_of_mul_le_mul_left single (pow_pos (by decide : (0:ℤ)<2) n)

/-- For any ternary code, the integral multiplicity defect controls the
distance below the putative optimal size. Both sides use signed arithmetic. -/
theorem multiplicityObstruction {m n : ℕ} (hm : 0  <  m) (hlen : 2*n=3^m+1)
    (hmn : m ≤ n) (C : Finset (Fin n → Fin 3)) :
    let b := fun x => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    let D := ∑ x, (b x-1)*(b x-2)
    let A := ∑ x ∈ C, (b x-1)
    let q := (3:ℤ)^m
    let t := (3:ℤ)^(n-m)
    let d := t-(C.card:ℤ)
    t*(D-A) ≥ (q-3)*t*d+(q+3)*d^2 := by
  classical
  let b := fun x : Fin n → Fin 3 => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
  let f := fun x : Fin n → Fin 3 => if x∈C then (1:ℤ) else 0
  let s : ℤ := 1+2*n
  let c : ℤ := C.card
  let N := (3:ℤ)^n
  let D := ∑ x, (b x-1)*(b x-2)
  let A := ∑ x ∈ C, (b x-1)
  let q := (3:ℤ)^m
  let t := (3:ℤ)^(n-m)
  have mod3 : n%3=2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [pow_succ] at hlen
    omega
  have psd := coveringSpectralGap n mod3 C
  change (s+1)*(s-2)*c^2 ≤ N * ∑ x, (b x+f x)*(b x-2*f x) at psd
  have cardball (y : Fin n → Fin 3) : ((Finset.univ.filter (fun x => hammingDist x y ≤ 1)).card:ℤ) = s := by
    have := weightedBall y (fun _ => 1)
    simpa [s,mul_comm] using this
  have bsum : (∑ x, b x) = s*c := by
    calc
      _ = ∑ y ∈ C, ((Finset.univ.filter (fun x => hammingDist x y ≤ 1)).card:ℤ) := by
        simp only [b,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        rw [Finset.sum_comm]
      _ = _ := by simp [cardball,c,mul_comm]
  have fsum : (∑ x, f x)=c := by simp [f,c,Finset.sum_ite_mem]
  have asum : (∑ x, f x*(b x-1))=A := by simp [f,A,ite_mul,Finset.sum_ite_mem]
  have localEq (x) : (b x+f x)*(b x-2*f x) =
      (b x-1)*(b x-2) + 3*b x - 2 - f x*(b x-1) - 3*f x := by
    by_cases h : x∈C <;> simp [f,h] <;> ring
  have total : (∑ x, (b x+f x)*(b x-2*f x)) = D+3*(s*c)-2*N-A-3*c := by
    simp only [localEq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,bsum,asum,fsum]
    simp [D,N,mul_comm]
  rw [total] at psd
  have hcast : 2*(n:ℤ)=(3:ℤ)^m+1 := by exact_mod_cast hlen
  have hs : s=q+2 := by dsimp [s,q]; omega
  have hN : N=q*t := by simp [N,q,t,←pow_add,Nat.add_sub_of_le hmn]
  rw [hs,hN] at psd
  change (q-3)*t*(t-c)+(q+3)*(t-c)^2 ≤ t*(D-A)
  apply le_of_mul_le_mul_left (a := q)
  · nlinarith only [psd]
  · positivity

/-- A deficient covering code must have a word in at least three balls and
strictly more second-order multiplicity defect than the indicated threshold. -/
theorem deficientCover {m n : ℕ} (hm : 0 < m) (hlen : 2*n=3^m+1) (hmn : m≤n)
    (C : Finset (Fin n → Fin 3)) (hc : IsCoveringCode n C) (small : C.card  <  3^(n-m)) :
    let b := fun x => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    (∃ x, 3 ≤ b x) ∧ (∑ x ∈ C, (b x-1)) + ((3:ℤ)^m-3)*((3:ℤ)^(n-m)-C.card)
       <  ∑ x, (b x-1)*(b x-2) := by
  classical
  let b := fun x : Fin n → Fin 3 => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
  let D := ∑ x, (b x-1)*(b x-2)
  let A := ∑ x ∈ C, (b x-1)
  let q := (3:ℤ)^m
  let t := (3:ℤ)^(n-m)
  let d := t-(C.card:ℤ)
  change (∃ x, 3 ≤ b x) ∧ A+(q-3)*d  <  D
  have mult := multiplicityObstruction hm hlen hmn C
  change (q-3)*t*d+(q+3)*d^2 ≤ t*(D-A) at mult
  have tpos : 0 < t := by positivity
  have dpos : 0 < d := by dsimp [d,t]; exact sub_pos.mpr (by exact_mod_cast small)
  have qmin : 3≤q := by
    change (3:ℤ)^1≤3^m
    exact pow_le_pow_right₀ (by decide) hm
  have extra : 0 < (q+3)*d^2 := by positivity
  have strict : A+(q-3)*d  <  D := by
    have : t*(A+(q-3)*d)  <  t*D := by nlinarith only [mult,extra]
    exact lt_of_mul_lt_mul_left this (le_of_lt tpos)
  refine ⟨?_,strict⟩
  have covered (x) : 1 ≤ b x := by
    obtain ⟨y,hy,hd⟩ := hc x
    have := Finset.card_pos.mpr (show (C.filter (fun c => hammingDist x c ≤ 1)).Nonempty from
      ⟨y,Finset.mem_filter.mpr ⟨hy,hd⟩⟩)
    dsimp [b]
    omega
  have anonneg : 0 ≤ A := Finset.sum_nonneg (fun x _ => by have := covered x; omega)
  have nonneg := mul_nonneg (sub_nonneg.mpr qmin) dpos.le
  by_contra! h
  have hz : D=0 := Finset.sum_eq_zero (fun x _ => by
    have lo := covered x
    have hi := h x
    rcases (show b x=1 ∨ b x=2 by omega) with hx|hx <;> simp [hx])
  omega

lemma length_bound (m : ℕ) : m ≤ (3^m+1)/2 := by
  have aux : ∀ k : ℕ, 2*k+1 ≤ 3^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have := aux m
  omega

lemma hamming_upper (m : ℕ) :
    let n := (3^m+1)/2
    ∃ C : Finset (Fin n → Fin 3), C.card ≤ 3^(n-m) ∧ IsCoveringCode n C := by
  classical
  let n := (3^m+1)/2
  let V := Fin m → ZMod 3
  let P := Projectivization (ZMod 3) V
  let _ : Fintype P := Fintype.ofFinite P
  have vc : Fintype.card V = 3^m := by simp [V,ZMod.card]
  have pc : 3^m = Fintype.card P * 2 + 1 := by
    simpa only [Nat.card_eq_fintype_card,vc,ZMod.card,Nat.reduceSub] using
      Projectivization.card' (ZMod 3) V
  let e : Fin n ≃ Option P := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option]
    dsimp [n]
    omega)
  let col (i : Fin n) : V := (e i).elim 0 Projectivization.rep
  let syn (x : Fin n → ZMod 3) : V := ∑ i, x i • col i
  have rep (v : V) (hv : v ≠ 0) : ∃ i : Fin n, ∃ a : ZMod 3, a • col i = v := by
    let L : P := Projectivization.mk (ZMod 3) v hv
    obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) v hv
    refine ⟨e.symm (some L), ↑u⁻¹, ?_⟩
    simp only [col, Equiv.apply_symm_apply, Option.elim_some]
    change u • v = L.rep at hu
    rw [← hu]
    exact inv_smul_smul u v
  have hmn : m ≤ n := length_bound m
  have count : Fintype.card (Fin n → ZMod 3) ≤ Fintype.card V * 3^(n-m) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,vc,←pow_add]
    rw [Nat.add_sub_of_le hmn]
  obtain ⟨b,hb⟩ := Fintype.exists_card_fiber_le_of_card_le_mul syn count
  let C := Finset.univ.filter (fun x => syn x = b)
  refine ⟨C,hb,?_⟩
  change ∀ x : Fin n → ZMod 3, ∃ y ∈ C, hammingDist x y ≤ 1
  intro x
  by_cases hx : syn x = b
  · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,by simp⟩
  · obtain ⟨i,a,hi⟩ := rep (syn x-b) (sub_ne_zero.mpr hx)
    let delta : Fin n → ZMod 3 := Pi.single i a
    let y : Fin n → ZMod 3 := x-delta
    have hdel : syn delta = a • col i := by
      dsimp only [syn,delta]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have hsyn : syn y = b := by
      change (∑ j, (x j - delta j) • col j) = b
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib]
      change syn x-syn delta=b
      rw [hdel, hi]
      abel
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsyn⟩, ?_⟩
    change (Finset.univ.filter (fun j => x j ≠ y j)).card ≤ 1
    calc
      _ ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
        intro j hj
        by_contra hn
        have hji : j ≠ i := by simpa using hn
        have he := (Finset.mem_filter.mp hj).2
        exact he (by simp [y,delta,Pi.single_eq_of_ne hji]))
      _ = 1 := Finset.card_singleton _



/-- For putative undersized covers of maximum multiplicity three, bound the
number of triply covered words by the inside excess and the size deficit. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → let n := (3^m+1)/2
    ∀ C : Finset (Fin n → Fin 3), IsCoveringCode n C → C.card < 3^(n-m) →
    let b := fun x => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    (∃ x, b x=3) → (∀ x, b x≤3) →
    2*((Finset.univ.filter (fun x => b x=3)).card:ℤ) ≤
      (∑ x ∈ C, (b x-1)) + ((3:ℤ)^m-3)*((3:ℤ)^(n-m)-C.card)

/-- For putative undersized covers having a word of multiplicity at least
four, bound the quadratic multiplicity defect by the same threshold. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → let n := (3^m+1)/2
    ∀ C : Finset (Fin n → Fin 3), IsCoveringCode n C → C.card < 3^(n-m) →
    let b := fun x => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    (∃ x, 4≤b x) → (∑ x, (b x-1)*(b x-2)) ≤
      (∑ x ∈ C, (b x-1)) + ((3:ℤ)^m-3)*((3:ℤ)^(n-m)-C.card)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004044.main := by
  intro triple heavy m hm
  classical
  let n := (3^m+1)/2
  have hlen : 2*n=3^m+1 := by
    obtain ⟨k,hk⟩ := (Odd.pow (by decide : Odd (3:ℕ)) : Odd (3^m))
    dsimp [n]
    omega
  have hmn : m ≤ n := length_bound m
  obtain ⟨B,hs,hb⟩ := hamming_upper m
  apply le_antisymm
  · exact (Nat.sInf_le (s := {j : ℕ | ∃ C : Finset (Fin n → Fin 3),
      C.card=j ∧ IsCoveringCode n C}) ⟨B,rfl,hb⟩).trans hs
  · apply le_csInf
    · exact ⟨B.card,B,rfl,hb⟩
    rintro _ ⟨C,rfl,hc⟩
    by_contra! small
    let b := fun x : Fin n → Fin 3 => ((C.filter (fun c => hammingDist x c ≤ 1)).card : ℤ)
    obtain ⟨⟨x,hx⟩,strict⟩ := deficientCover hm hlen hmn C hc small
    by_cases h : ∃ y, 4≤b y
    · exact (not_le_of_gt strict) (heavy m hm C hc small h)
    · push_neg at h
      have upper (y) : b y≤3 := by have := h y; omega
      have eqx : b x=3 := by change 3≤b x at hx; have := upper x; omega
      have point (y) : (b y-1)*(b y-2) = if b y=3 then 2 else 0 := by
        obtain ⟨z,hz,hd⟩ := hc y
        have pos := Finset.card_pos.mpr (show (C.filter (fun c => hammingDist y c ≤ 1)).Nonempty from
          ⟨z,Finset.mem_filter.mpr ⟨hz,hd⟩⟩)
        have lower : 1≤b y := by dsimp [b]; omega
        have := upper y
        rcases (show b y=1 ∨ b y=2 ∨ b y=3 by omega) with he|he|he <;> norm_num [he]
      have count : (∑ y, (b y-1)*(b y-2)) = 2*((Finset.univ.filter (fun y => b y=3)).card:ℤ) := by
        simp_rw [point]
        rw [←Finset.sum_filter]
        simp [mul_comm]
      apply (not_le_of_gt strict)
      exact count.le.trans (triple m hm C hc small ⟨x,eqx⟩ upper)

end OMA.R_oeis_a004044_R2
