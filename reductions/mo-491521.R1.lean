import OMAStatements.S_mo_491521
import Mathlib

/-!
# Binary Hamming balls with bounded variation

Credit: @Rainbows4Blood
Source: https://mathoverflow.net/questions/491521

The first step counts the constant-centered ball for any transition cutoff. It proves
optimality through four transitions, for five when n ≥ 2d+7, and whenever k ≥ 2d−2.
It also proves the comparison for n ≤ 20, for d ≤ 5, for six transitions at
n ≥ 2d+8, and for seven at n ≥ 2d+11.
For every cutoff H1 also covers n ≥ (5d+9)k+6d+10, and for all cutoffs
simultaneously it covers n ≥ 10d²+9d. Thus each radius has a finite remainder.
For larger bounds, a constant-centered ball is already full when k ≥ 2d.
Complementation settles n = 2d+1 and turns the next two lengths into the
single middle-layer comparison in H2. H3 covers the remaining lengths.
-/
namespace OMA.R_mo_491521_R1
open Finset OMA.S_mo_491521

/-- Count the two possible first bits by the number of alternating positive runs.
The constant center attains the indicated maximum in the stated parameter ranges. -/
def H1 : Prop :=
  (∀ (n k d : ℕ), d < n →
    let runs (a b : ℕ) := ∑ i ∈ range k, a.choose ((i+1)/2)*b.choose (i/2)
    volume n k d (fun _ => 1) =
      1+∑ j ∈ range d, (runs j (n-(j+2))+runs (n-(j+2)) j)) ∧
  (∀ (n h d : ℕ) (y : Fin n → Fin 2), jumps y ≤ 1 →
    volume n (2*h+1) d y = volume n (2*h+1) d (fun _ => 1)) ∧
  (∀ (n h d : ℕ) (y : Fin n → Fin 2), 2*d < n → hammingDist (fun _ => 1) y ≤ 1 →
    volume n (2*h) d y ≤ volume n (2*h) d (fun _ => 1)) ∧
  (∀ (n k d : ℕ) (y : Fin n → Fin 2), 2*d < n → 2*d ≤ k+2 →
    volume n k d y ≤ volume n k d (fun _ => 1)) ∧
  (∀ (n k d : ℕ) (y : Fin n → Fin 2), 2*d < n →
    ((5*d+9)*k+6*d+10 ≤ n ∨ 10*d^2+9*d ≤ n ∨ n ≤ 20 ∨ d ≤ 5 ∨ (k=6 ∧ 2*d+8 ≤ n) ∨ (k=7 ∧ 2*d+11 ≤ n)) →
    volume n k d y ≤ volume n k d (fun _ => 1)) ∧
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), (k ≤ 4 ∨ (k=5 ∧ 2*d+7 ≤ n)) → 2*d < n →
  let maximum := if k=0 then 1 else if k=1 then 2*d+1 else if k=2 then n*d+1
    else if k=3 then (3*n*d^2+6*d+3-d*(d+1)*(2*d+1))/3
    else if k=4 then (12+12*n*d+n*d*(d-1)*(3*n-2*d-5))/12
    else 1+∑ j ∈ range d, (let t := j*(n-(j+2)); n+t*(t+3)/2)
  volume n k d y ≤ maximum ∧ volume n k d (fun _ => 1)=maximum

/-- The one middle layer left after pairing words with their complements. -/
def H2 : Prop := ∀ (n k d : ℕ) (y : Fin n → Fin 2), 5 ≤ k → k+2 < 2*d → 21 ≤ n → 6 ≤ d →
  (n=2*d+2 ∨ n=2*d+3) →
  (k%2=1 → 2 ≤ jumps y) → (k%2=0 → 2 ≤ hammingDist (fun _ => 0) y) →
  0 < hammingDist (fun _ => 0) y → hammingDist (fun _ => 0) y ≤ hammingDist (fun _ => 1) y →
  let layer (z : Fin n → Fin 2) :=
    (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x z=d+1)).card
  layer (fun _ => 1) ≤ layer y

/-- The remaining ball comparisons with at least four coordinates beyond 2d. -/
def H3 : Prop := ∀ (n k d : ℕ) (y : Fin n → Fin 2), 5 ≤ k → k+2 < 2*d → 21 ≤ n → 6 ≤ d →
  2*d+4 ≤ n → n < (5*d+9)*k+6*d+10 → n < 10*d^2+9*d → (6 ≤ k ∨ n < 2*d+7) →
  (k=6 → n < 2*d+8) → (k=7 → n < 2*d+11) →
  (k%2=1 → 2 ≤ jumps y) → (k%2=0 → 2 ≤ hammingDist (fun _ => 0) y) →
  0 < hammingDist (fun _ => 0) y → hammingDist (fun _ => 0) y ≤ hammingDist (fun _ => 1) y →
  volume n k d y ≤ volume n k d (fun _ => 1)


section Proof

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491521.main := by
  classical
  let flip {n : ℕ} (x : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1-x i
  let shell {n : ℕ} (k r : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y=r)).card
  have flip_twice {n : ℕ} (x : (Fin n → Fin 2)) : flip (flip x)=x := by
    funext i; dsimp [flip]; abel

  have flip_ne (a b : Fin 2) : 1-a ≠ 1-b ↔ a ≠ b := by simp

  have flip_jumps {n : ℕ} (x : (Fin n → Fin 2)) : jumps (flip x)=jumps x := by
    unfold jumps
    simp only [flip,flip_ne]

  have flip_dist {n : ℕ} (x y : (Fin n → Fin 2)) :
      hammingDist x y+hammingDist (flip x) y=n := by
    have hh (i : Fin n) : flip x i ≠ y i ↔ ¬x i ≠ y i := by
      dsimp [flip]
      generalize x i=a
      generalize y i=b
      fin_cases a <;> fin_cases b <;> decide
    unfold hammingDist
    simp only [hh]
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i≠y i)

  have flip_isometry {n : ℕ} (x y : (Fin n → Fin 2)) : hammingDist (flip x) (flip y)=hammingDist x y :=
    hammingDist_comp (x:=x) (y:=y) (fun _ (a : Fin 2) => 1-a) (by simp [Function.Injective])

  have flip_volume {n : ℕ} (k d : ℕ) (y : (Fin n → Fin 2)) : volume n k d (flip y)=volume n k d y := by
    have le (z : (Fin n → Fin 2)) : volume n k d z ≤ volume n k d (flip z) := by
      apply card_le_card_of_injOn flip
      · intro x hx
        obtain ⟨hj,hd⟩ := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,by rwa [flip_jumps],by rwa [flip_isometry]⟩
      · exact (Function.LeftInverse.injective flip_twice).injOn
    exact le_antisymm (by simpa [flip_twice] using le (flip y)) (le y)

  have shell_step {n : ℕ} (k r : ℕ) (y : (Fin n → Fin 2)) :
      volume n k (r+1) y=volume n k r y + shell k (r+1) y := by
    classical
    let F := univ.filter (fun x : (Fin n → Fin 2) => jumps x ≤ k ∧ hammingDist x y ≤ r+1)
    have low : F.filter (fun x => hammingDist x y ≤ r)=univ.filter (fun x : (Fin n → Fin 2) => jumps x ≤ k ∧ hammingDist x y ≤ r) := by
      ext x; simp only [F,mem_filter,mem_univ,true_and]; omega
    have high : F.filter (fun x => ¬ hammingDist x y ≤ r)=univ.filter (fun x : (Fin n → Fin 2) => jumps x ≤ k ∧ hammingDist x y=r+1) := by
      ext x; simp only [F,mem_filter,mem_univ,true_and]; omega
    have hh := card_filter_add_card_filter_not (s:=F) (fun x => hammingDist x y ≤ r)
    rw [low,high] at hh
    exact hh.symm

  have opposite_balls {n d r : ℕ} (hn : n=d+r+1) (k : ℕ) (y : (Fin n → Fin 2)) :
      volume n k d y + volume n k r y=(univ.filter (fun x : (Fin n → Fin 2) => jumps x ≤ k)).card := by
    let F := univ.filter (fun x : (Fin n → Fin 2) => jumps x ≤ k)
    let A := F.filter (fun x => hammingDist x y ≤ d)
    let B := F.filter (fun x => ¬hammingDist x y ≤ d)
    let C := F.filter (fun x => hammingDist x y ≤ r)
    have eq : C.image flip=B := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨hf,he⟩ := mem_filter.mp hz
        have j := (mem_filter.mp hf).2
        have h := flip_dist z y
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [flip_jumps]⟩,by omega⟩
      · intro hx
        obtain ⟨hf,he⟩ := mem_filter.mp hx
        have j := (mem_filter.mp hf).2
        have h := flip_dist x y
        exact mem_image.mpr ⟨flip x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [flip_jumps]⟩,by omega⟩,flip_twice x⟩
    have h := card_filter_add_card_filter_not (s:=F) (fun x => hammingDist x y ≤ d)
    change A.card+B.card=F.card at h
    rw [←eq,card_image_of_injective _ (Function.LeftInverse.injective (g:=flip) flip_twice)] at h
    simpa only [volume,A,C,F,filter_filter] using h

  have shell_symmetry {n a b : ℕ} (hn : n=a+b) (k : ℕ) (y : (Fin n → Fin 2)) : shell k a y=shell k b y := by
    have le (p q : ℕ) (hp : n=p+q) : shell k p y ≤ shell k q y := by
      apply card_le_card_of_injOn flip
      · intro x hx
        obtain ⟨hj,hh⟩ := (mem_filter.mp hx).2
        have hd := flip_dist x y
        exact mem_filter.mpr ⟨mem_univ _,by rwa [flip_jumps],by omega⟩
      · exact (Function.LeftInverse.injective flip_twice).injOn
    exact le_antisymm (le a b hn) (le b a (by omega))

  have middle_suffices {n d : ℕ} (hn : n=2*d+2 ∨ n=2*d+3) (k : ℕ) (y : (Fin n → Fin 2))
      (hs : shell k (d+1) (fun _ : Fin n => 1) ≤ shell k (d+1) y) :
      volume n k d y ≤ volume n k d (fun _ => 1) := by
    let z : (Fin n → Fin 2) := fun _ => 1
    change shell k (d+1) z ≤ _ at hs
    change volume n k d y ≤ volume n k d z
    have sd := shell_step k d y
    have sz := shell_step k d z
    rcases hn with he|ho
    · have h1 := opposite_balls (d:=d) (r:=d+1) (by omega : n=d+(d+1)+1) k y
      have h2 := opposite_balls (d:=d) (r:=d+1) (by omega : n=d+(d+1)+1) k z
      omega
    · have h1 := opposite_balls (d:=d) (r:=d+2) (by omega : n=d+(d+2)+1) k y
      have h2 := opposite_balls (d:=d) (r:=d+2) (by omega : n=d+(d+2)+1) k z
      have sy := shell_step k (d+1) y
      have sc := shell_step k (d+1) z
      change volume n k (d+2) y=volume n k (d+1) y+shell k (d+2) y at sy
      change volume n k (d+2) z=volume n k (d+1) z+shell k (d+2) z at sc
      have ey := shell_symmetry (a:=d+1) (b:=d+2) (by omega : n=d+1+(d+2)) k y
      have ec := shell_symmetry (a:=d+1) (b:=d+2) (by omega : n=d+1+(d+2)) k z
      omega

  intro small central bulk n k d y _ hd
  by_cases easy : 2*d ≤ k+2
  · exact small.2.2.2.1 n k d y hd easy
  by_cases window : (5*d+9)*k+6*d+10 ≤ n ∨ 10*d^2+9*d ≤ n ∨ n ≤ 20 ∨ d ≤ 5 ∨ (k=6 ∧ 2*d+8 ≤ n) ∨ (k=7 ∧ 2*d+11 ≤ n)
  · exact small.2.2.2.2.1 n k d y hd window
  by_cases hs : k ≤ 4 ∨ (k=5 ∧ 2*d+7 ≤ n)
  · have ⟨le,eq⟩ := small.2.2.2.2.2 n k d y hs hd
    exact le.trans eq.ge
  by_cases hh : n=2*d+1
  · have e := opposite_balls (d:=d) (r:=d) (by omega : n=d+d+1) k y
    have c := opposite_balls (d:=d) (r:=d) (by omega : n=d+d+1) k (fun _ => 1)
    omega
  let Z : Fin n → Fin 2 := fun _ => 0
  let O : Fin n → Fin 2 := fun _ => 1
  have normal (z : Fin n → Fin 2) (light : hammingDist Z z ≤ hammingDist O z) :
      volume n k d z ≤ volume n k d O := by
    by_cases oddEasy : k%2=1 ∧ jumps z ≤ 1
    · have ek : k=2*(k/2)+1 := by omega
      rw [ek]; exact (small.2.1 n (k/2) d z oddEasy.2).le
    by_cases evenEasy : k%2=0 ∧ hammingDist Z z ≤ 1
    · have ek : k=2*(k/2) := by omega
      have near : hammingDist O (flip z) ≤ 1 := by
        have e := flip_isometry Z z
        change hammingDist O (flip z)=hammingDist Z z at e
        omega
      rw [←flip_volume k d z,ek]
      exact small.2.2.1 n (k/2) d (flip z) hd near
    have oddRemaining : k%2=1 → 2 ≤ jumps z := by omega
    have evenRemaining : k%2=0 → 2 ≤ hammingDist Z z := by omega
    by_cases pos : 0 < hammingDist Z z
    · by_cases hb : 2*d+4 ≤ n
      · exact bulk n k d z (by omega) (by omega) (by omega) (by omega) hb (by omega) (by omega) (by omega) (by omega) (by omega) oddRemaining evenRemaining pos light
      · have hn : n=2*d+2 ∨ n=2*d+3 := by omega
        exact middle_suffices hn k z (central n k d z (by omega) (by omega) (by omega) (by omega) hn oddRemaining evenRemaining pos light)
    · have e : Z=z := hammingDist_eq_zero.mp (by omega)
      rw [←e,←flip_volume k d Z]
      rfl
  by_cases light : hammingDist Z y ≤ hammingDist O y
  · exact normal y light
  · rw [←flip_volume k d y]
    apply normal
    have e := flip_isometry Z y
    have c := flip_isometry O y
    change hammingDist O (flip y)=hammingDist Z y at e
    change hammingDist Z (flip y)=hammingDist O y at c
    omega

end Proof

end OMA.R_mo_491521_R1
