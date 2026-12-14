import OMAStatements.S_arxiv_2609_31689
-- Credit: @hjamet
-- Proof of arxiv-2609.31689 (Singh & Parmar, arXiv:2609.31689): no spherical 4-design in R^d (d >= 4) has size d*(d+3)/2 + 2.
private abbrev O := ℝ

open OMA.S_arxiv_2609_31689 Finset
namespace S4D.Base
variable {d:ℕ} {X:Finset (Fin d->O)}
lemma ip_sum (v:Fin d->O) (f:(Fin d->O)->O) :
   ∑ x ∈ X,f x*dotProduct v x=∑ i,v i*∑ x ∈ X,f x*x i:=by
 simp only [dotProduct,Finset.mul_sum]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma ip_self (h:IsSphericalFourDesign X) {x:Fin d->O} (hx:x ∈ X) :
   dotProduct x x=1:=by
 simpa only [dotProduct,sq] using h.2.1 x hx
lemma ip_comm (v w:Fin d->O):dotProduct v w=dotProduct w v :=
 Finset.sum_congr rfl fun _ _=>mul_comm _ _
lemma ip_one (h:IsSphericalFourDesign X) (v:Fin d->O) :
   ∑ x ∈ X,dotProduct v x=0:=by
 simpa only [one_mul,h.2.2.1,mul_zero,Finset.sum_const_zero] using
   ip_sum (X:=X) v (fun _=>1)
lemma ip_coord (h:IsSphericalFourDesign X) (v:Fin d->O) (i:Fin d) :
   ∑ x ∈ X,x i*dotProduct v x=(X.card:O)/d*v i:=by
 rw [ip_sum]
 simp [h.2.2.2.1,kronecker,mul_ite,mul_comm]
lemma ip_two (h:IsSphericalFourDesign X) (v w:Fin d->O) :
   ∑ x ∈ X,dotProduct v x*dotProduct w x=(X.card:O)/d*dotProduct w v:=by
 rw [ip_sum w,dotProduct,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [show ∑ x ∈ X,dotProduct v x*x i=(X.card:O)/d*v i from by
   simpa only [mul_comm (dotProduct v _) _] using ip_coord h v i]
 ring
lemma ip_pair (h:IsSphericalFourDesign X) (v:Fin d->O) (i j:Fin d) :
   ∑ x ∈ X,x i*x j*dotProduct v x=0:=by
 rw [ip_sum]
 simp only [h.2.2.2.2.1,mul_zero,Finset.sum_const_zero]
lemma ip_triple (h:IsSphericalFourDesign X) (v:Fin d->O) (i j k:Fin d) :
   ∑ x ∈ X,x i*x j*x k*dotProduct v x =
     (X.card:O)/((d:O)*(d+2)) *
       (kronecker i j*v k+kronecker i k*v j+kronecker j k*v i):=by
 rw [ip_sum]
 simp only [h.2.2.2.2.2,mul_add,Finset.sum_add_distrib]
 simp [kronecker,mul_ite,ite_mul]
 split_ifs <;> ring
lemma ip_sq_pair (h:IsSphericalFourDesign X) {v:Fin d->O} (hv:v ∈ X) (i j:Fin d) :
   ∑ x ∈ X,x i*x j*dotProduct v x^2 =
     (X.card:O)/((d:O)*(d+2))*(kronecker i j+2*v i*v j):=by
 simp_rw [sq,<- mul_assoc]
 rw [ip_sum]
 have he (l:Fin d) :
     ∑ x ∈ X,x i*x j*dotProduct v x*x l =
     (X.card:O)/((d:O)*(d+2)) *
       (kronecker i j*v l+kronecker i l*v j+kronecker j l*v i):=by
   refine Eq.trans (Finset.sum_congr rfl fun _ _=>mul_right_comm _ _ _) (ip_triple h v i j l)
 simp_rw [he]
 let C:=(X.card:O)/((d:O)*(d+2))
 have hr (l:Fin d) :
     v l*(C*(kronecker i j*v l+kronecker i l*v j+kronecker j l*v i)) =
       C*kronecker i j*v l^2+C*v j*(v l*kronecker i l) +
         C*v i*(v l*kronecker j l):=by ring
 dsimp only [C] at hr
 simp_rw [hr]
 rw [sum_add_distrib,sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,
   <- Finset.mul_sum,h.2.1 v hv]
 simp [kronecker,mul_ite]
 split_ifs <;> ring
lemma ip_sq_coord (h:IsSphericalFourDesign X) (v:Fin d->O) (i:Fin d) :
   ∑ x ∈ X,x i*dotProduct v x^2=0:=by
 simp_rw [sq,<- mul_assoc]
 rw [ip_sum]
 have he (l:Fin d):∑ x ∈ X,x i*dotProduct v x*x l=0 :=
   Eq.trans (Finset.sum_congr rfl fun _ _=>mul_right_comm _ _ _) (ip_pair h v i l)
 simp only [he,mul_zero,sum_const_zero]
lemma card_cast (hc:X.card=d*(d+3)/2+2) :
   (X.card:O)=(d:O)*(d+3)/2+2:=by
 have hv:d*(d+3) % 2=0:=by
   rw [Nat.mul_mod,Nat.add_mod]
   rcases (show d % 2=0\/d % 2=1 by omega) with h | h <;> rw [h]
 have hk:2*X.card=d*(d+3)+4:=by omega
 have hr:(2:O)*X.card=(d:O)*(d+3)+4:=by exact_mod_cast hk
 linarith
lemma ip_three (h:IsSphericalFourDesign X) (v:Fin d->O) :
   ∑ x ∈ X,dotProduct v x^3=0:=by
 simp_rw [pow_succ (dotProduct v _) 2]
 rw [ip_sum]
 have ht (i:Fin d):∑ x ∈ X,dotProduct v x^2*x i=0:=by
   simpa only [mul_comm (dotProduct v _^2) _] using ip_sq_coord h v i
 simp only [ht,mul_zero,sum_const_zero]
lemma ip_four (h:IsSphericalFourDesign X) {v:Fin d->O} (hv:v ∈ X) :
   ∑ x ∈ X,dotProduct v x^4=3*((X.card:O)/((d:O)*(d+2))):=by
 let C:=(X.card:O)/((d:O)*(d+2))
 have ht (i:Fin d):∑ x ∈ X,dotProduct v x^3*x i=3*C*v i:=by
   have hr (x:Fin d->O) :
       dotProduct v x^3*x i=x i*dotProduct v x^2*dotProduct v x:=by ring
   simp_rw [hr]
   rw [ip_sum]
   have hg (j:Fin d) :
       ∑ x ∈ X,x i*dotProduct v x^2*x j=C*(kronecker i j+2*v i*v j) :=
     Eq.trans (Finset.sum_congr rfl fun _ _=>by ring) (ip_sq_pair h hv i j)
   have hh (j:Fin d) :
       v j*(C*(kronecker i j+2*v i*v j)) =
         C*(v j*kronecker i j)+(2*C*v i)*v j^2:=by ring
   simp_rw [hg,hh]
   rw [sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,h.2.1 v hv]
   simp [kronecker,mul_ite]
   ring
 simp_rw [pow_succ (dotProduct v _) 3]
 rw [ip_sum]
 have hf (i:Fin d):v i*(3*C*v i)=(3*C)*v i^2:=by ring
 simp_rw [ht,hf]
 rw [<- Finset.mul_sum,h.2.1 v hv,mul_one]
lemma mixed21 (h:IsSphericalFourDesign X) (v w:Fin d->O) :
   ∑ z ∈ X,dotProduct v z^2*dotProduct w z=0:=by
 rw [ip_sum]
 have hz (i:Fin d):∑ z ∈ X,dotProduct v z^2*z i=0:=by
   simpa only [mul_comm (dotProduct v _^2) _] using ip_sq_coord h v i
 simp only [hz,mul_zero,sum_const_zero]
lemma mixed31 (h:IsSphericalFourDesign X) {v:Fin d->O} (hv:v ∈ X) (w:Fin d->O) :
   ∑ z ∈ X,dotProduct v z^3*dotProduct w z =
     (3*((X.card:O)/((d:O)*(d+2))))*dotProduct w v:=by
 let C:=(X.card:O)/((d:O)*(d+2))
 have ht (i:Fin d):∑ x ∈ X,dotProduct v x^3*x i=3*C*v i:=by
   have hr (x:Fin d->O) :
       dotProduct v x^3*x i=x i*dotProduct v x^2*dotProduct v x:=by ring
   simp_rw [hr]
   rw [ip_sum]
   have hg (j:Fin d) :
       ∑ x ∈ X,x i*dotProduct v x^2*x j=C*(kronecker i j+2*v i*v j) :=
     Eq.trans (Finset.sum_congr rfl fun _ _=>by ring) (ip_sq_pair h hv i j)
   have hh (j:Fin d) :
       v j*(C*(kronecker i j+2*v i*v j)) =
         C*(v j*kronecker i j)+(2*C*v i)*v j^2:=by ring
   simp_rw [hg,hh]
   rw [sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,h.2.1 v hv]
   simp [kronecker,mul_ite]
   ring
 rw [ip_sum,dotProduct,Finset.mul_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [ht]
 dsimp only [C]
 ring
lemma mixed22 (h:IsSphericalFourDesign X) {v w:Fin d->O} (hv:v ∈ X) (hw:w ∈ X) :
   ∑ z ∈ X,dotProduct v z^2*dotProduct w z^2 =
     (X.card:O)/((d:O)*(d+2))*(1+2*dotProduct v w^2):=by
 let C:=(X.card:O)/((d:O)*(d+2))
 have hh (i:Fin d) :
     ∑ x ∈ X,dotProduct v x^2*x i*dotProduct w x =
       C*w i+(2*C*v i)*dotProduct w v:=by
   rw [ip_sum]
   have he (j:Fin d) :
       ∑ x ∈ X,dotProduct v x^2*x i*x j=C*(kronecker i j+2*v i*v j) :=
     Eq.trans (Finset.sum_congr rfl fun _ _=>by ring) (ip_sq_pair h hv i j)
   have hx (j:Fin d) :
       w j*(C*(kronecker i j+2*v i*v j)) =
         C*(w j*kronecker i j)+(2*C*v i)*(w j*v j):=by ring
   simp_rw [he,hx]
   rw [sum_add_distrib,<- mul_sum,<- mul_sum]
   simp [kronecker,mul_ite,dotProduct]
 have ht (x:Fin d->O) :
     dotProduct v x^2*dotProduct w x^2 =
       dotProduct v x^2*dotProduct w x*dotProduct w x:=by ring
 simp_rw [ht]
 rw [ip_sum]
 have hp (i:Fin d) :
     w i*(∑ x ∈ X,dotProduct v x^2*dotProduct w x*x i) =
       C*w i^2+(2*C*dotProduct w v)*(w i*v i):=by
   simp_rw [show ∀ x:Fin d->O,
     dotProduct v x^2*dotProduct w x*x i=dotProduct v x^2*x i*dotProduct w x from
     fun _=>mul_right_comm _ _ _]
   rw [hh]
   ring
 simp_rw [hp]
 rw [sum_add_distrib,<- mul_sum,<- mul_sum,h.2.1 w hw,ip_comm v w]
 change C*1+2*C*dotProduct w v*dotProduct w v=C*(1+2*dotProduct w v^2)
 ring
theorem gram_nonneg (h:IsSphericalFourDesign X)
   {v w z:Fin d->O} (hv:v ∈ X) (hw:w ∈ X) (hz:z ∈ X) :
   0<=1 - dotProduct v w^2 - dotProduct v z^2 - dotProduct w z^2 +
     2*dotProduct v w*dotProduct v z*dotProduct w z:=by
 let P:=fun (a:Fin d->O) i=>a i - dotProduct a z*z i
 have hh (a b:Fin d->O) :
     dotProduct (P a) (P b)=dotProduct a b - dotProduct a z*dotProduct b z:=by
   have eq (i:Fin d) :
       P a i*P b i=a i*b i - dotProduct a z*(b i*z i) -
         dotProduct b z*(a i*z i)+(dotProduct a z*dotProduct b z)*(z i*z i):=by
     dsimp [P];ring
   rw [dotProduct,Finset.sum_congr rfl (fun i _=>eq i),sum_add_distrib,
     sum_sub_distrib,sum_sub_distrib,<- mul_sum,<- mul_sum,<- mul_sum]
   change dotProduct a b - dotProduct a z*dotProduct b z -
     dotProduct b z*dotProduct a z+dotProduct a z*dotProduct b z*dotProduct z z=_
   rw [ip_self h hz]
   ring
 have hh':dotProduct (P v) (P w)^2<=dotProduct (P v) (P v)*dotProduct (P w) (P w):=by
   simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (P v) (P w)
 rw [hh,hh,hh,ip_self h hv,ip_self h hw] at hh'
 linarith only [hh']
lemma rank_one_of_mass {α : Type} {Y:Finset α} {T : α -> α -> O} {b:O}
   (mass:∑ x ∈ Y,T x x=b)
   (mult:∀ x ∈ Y,∀ y ∈ Y,∑ z ∈ Y,T x z*T y z=b*T x y)
   {a : α} (ha:a ∈ Y) {x : α} (hx:x ∈ Y) {y : α} (hy:y ∈ Y) :
   T a a*T x y=T a x*T a y:=by
 let q (i j : α):=(T a a*T i j - T a i*T a j)^2
 have hrow (i) (hi:i ∈ Y) :
     ∑ j ∈ Y,q i j=(b*T a a)*(T a a*T i i - T a i*T a i):=by
   have hp (j):q i j=T a a^2*(T i j*T i j) -
       (2*T a a*T a i)*(T a j*T i j)+T a i^2*(T a j*T a j):=by
     unfold q;ring
   simp_rw [hp]
   rw [sum_add_distrib,sum_sub_distrib,<- Finset.mul_sum,<- Finset.mul_sum,<- Finset.mul_sum,
     mult i hi i hi,mult a ha i hi,mult a ha a ha]
   ring
 have htotal:∑ i ∈ Y,∑ j ∈ Y,q i j=0:=by
   rw [sum_congr rfl hrow,<- Finset.mul_sum,sum_sub_distrib,<- Finset.mul_sum,
     mass,mult a ha a ha]
   ring
 have nn (i j : α):0<=q i j:=sq_nonneg _
 have h0:=(Finset.sum_eq_zero_iff_of_nonneg
   (fun i _=>Finset.sum_nonneg (fun j _=>nn i j))).mp htotal x hx
 have h1:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>nn x j)).mp h0 y hy
 exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
set_option maxHeartbeats 5000000 in
lemma complement (hd:0 < d) (hc:X.card=d*(d+3)/2+2)
   (h:IsSphericalFourDesign X) :
   ∃ u v:(Fin d->O)->O,
     (∀ x ∈ X,u x^2+v x^2=1) /\
     (∀ x ∈ X,∀ y ∈ X,y≠x ->
       (1+((d:O)+2)*dotProduct x y)^2*(d:O) =
         (d:O)*(d+3) - 4*((d:O)+2)*(u x*u y+v x*v y)) /\
     (∀ x ∈ X,∀ y ∈ X,y≠x ->
       (d:O)+3 - 4*((d:O)+2)/d<=(1+((d:O)+2)*dotProduct x y)^2 /\
       (1+((d:O)+2)*dotProduct x y)^2<=(d:O)+3+4*((d:O)+2)/d) /\
     (∀ x ∈ X,∑ y ∈ X,(u x*u y+v x*v y)=0) /\
     (∀ x ∈ X,∀ i:Fin d,∑ y ∈ X,y i*(u x*u y+v x*v y)=0) /\
     (∀ x ∈ X,∀ i j:Fin d,∑ y ∈ X,y i*y j*(u x*u y+v x*v y)=0):=by
 let kernel (v x:Fin d->O) :=
   (d:O)/2*(((d:O)+2)*dotProduct v x^2+2*dotProduct v x - 1)
 have kernel_sum (v:Fin d->O) (f:(Fin d->O)->O) :
     ∑ x ∈ X,f x*kernel v x =
     (d:O)/2*(((d:O)+2)*(∑ x ∈ X,f x*dotProduct v x^2)
       + 2*(∑ x ∈ X,f x*dotProduct v x) - ∑ x ∈ X,f x):=by
   simp only [Finset.mul_sum,<- Finset.sum_add_distrib,<- Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun _ _=>by unfold kernel;ring
 have kernel_mass {v:Fin d->O} (hv:v ∈ X) :
     ∑ x ∈ X,kernel v x=(X.card:O):=by
   have ht:=kernel_sum v (fun _=>1)
   simp only [one_mul,sq,ip_two h,ip_self h hv,ip_one h,sum_const,nsmul_eq_mul] at ht
   rw [ht]
   have h':(0:O) < d:=by positivity
   field_simp;ring
 have kernel_linear (v:Fin d->O) (i:Fin d) :
     ∑ x ∈ X,x i*kernel v x=(X.card:O)*v i:=by
   rw [kernel_sum,ip_sq_coord h,ip_coord h,h.2.2.1]
   have h':(0:O) < d:=by positivity
   field_simp;ring
 have kernel_quadratic {v:Fin d->O} (hv:v ∈ X) (i j:Fin d) :
     ∑ x ∈ X,x i*x j*kernel v x=(X.card:O)*(v i*v j):=by
   rw [kernel_sum,ip_sq_pair h hv,ip_pair h,h.2.2.2.1]
   have h':(0:O) < d:=by positivity
   field_simp;ring
 have kernel_ip (v w:Fin d->O) :
     ∑ x ∈ X,kernel v x*dotProduct w x=(X.card:O)*dotProduct w v:=by
   rw [ip_sum,dotProduct,Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [show ∑ x ∈ X,kernel v x*x i=(X.card:O)*v i from by
     simpa only [mul_comm (kernel v _) _] using kernel_linear v i]
   ring
 have kernel_ip_sq {v:Fin d->O} (hv:v ∈ X) (w:Fin d->O) :
     ∑ x ∈ X,kernel v x*dotProduct w x^2=(X.card:O)*dotProduct w v^2:=by
   have he (i j:Fin d):∑ x ∈ X,kernel v x*x i*x j=(X.card:O)*(v i*v j) :=
     Eq.trans (Finset.sum_congr rfl fun _ _=>by ring) (kernel_quadratic hv i j)
   have hel (i:Fin d) :
       ∑ x ∈ X,kernel v x*dotProduct w x*x i=(X.card:O)*v i*dotProduct w v:=by
     rw [show ∑ x ∈ X,kernel v x*dotProduct w x*x i =
         ∑ x ∈ X,kernel v x*x i*dotProduct w x from
         Finset.sum_congr rfl fun _ _=>mul_right_comm _ _ _]
     rw [ip_sum,dotProduct,Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [he];ring
   simp_rw [sq,<- mul_assoc]
   rw [ip_sum]
   conv_rhs=>arg 2;unfold dotProduct
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [hel,dotProduct];ring
 have kernel_gram {v:Fin d->O} (hv:v ∈ X) (w:Fin d->O) :
     ∑ x ∈ X,kernel v x*kernel w x=(X.card:O)*kernel w v:=by
   rw [kernel_sum w,kernel_ip_sq hv,kernel_ip,kernel_mass hv]
   unfold kernel;ring
 have kernel_diag {v:Fin d->O} (hv:v ∈ X) :
     kernel v v=(d:O)*(d+3)/2:=by
   unfold kernel;rw [ip_self h hv];ring
 classical
 let defect (v x:Fin d->O):=(if x=v then (X.card:O) else 0) - kernel v x
 have defect_sum {v:Fin d->O} (hv:v ∈ X) (f:(Fin d->O)->O) :
     ∑ x ∈ X,f x*defect v x=f v*(X.card:O) - ∑ x ∈ X,f x*kernel v x:=by
   classical
   simp [defect,mul_sub,sum_sub_distrib,mul_ite,hv]
 have defect_gram {v w:Fin d->O} (hv:v ∈ X) (hw:w ∈ X) :
     ∑ x ∈ X,defect v x*defect w x=(X.card:O)*defect v w:=by
   rw [defect_sum hw]
   have hz:∑ x ∈ X,defect v x*kernel w x=0:=by
     simp_rw [mul_comm (defect v _) _]
     rw [defect_sum hv,kernel_gram hw]
     unfold kernel;rw [ip_comm v w];ring
   rw [hz,sub_zero,mul_comm]
 have defect_diag {v:Fin d->O} (hv:v ∈ X):defect v v=2:=by
   simp only [defect,if_true,kernel_diag hv,card_cast hc];ring
 have defect_bound {v w:Fin d->O} (hv:v ∈ X) (hw:w ∈ X) :
     -2<=defect v w/\defect v w<=2:=by
   have hp:(0:O) < X.card:=by exact_mod_cast Finset.card_pos.mpr h.1
   have hs (t:O):0<=∑ x ∈ X,(defect v x+t*defect w x)^2 :=
     sum_nonneg fun _ _=>sq_nonneg _
   have ht (t:O):0<=(X.card:O)*(2+2*t*defect v w+t^2*2):=by
     refine (hs t).trans_eq ?_
     have he (x:Fin d->O):(defect v x+t*defect w x)^2 =
         defect v x*defect v x+(2*t)*(defect v x*defect w x) +
           t^2*(defect w x*defect w x):=by ring
     simp_rw [he]
     rw [sum_add_distrib,sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,
       defect_gram hv hv,defect_gram hv hw,defect_gram hw hw,
       defect_diag hv,defect_diag hw]
     ring
   constructor
   . linarith [nonneg_of_mul_nonneg_right (ht 1) hp]
   . linarith [nonneg_of_mul_nonneg_right (ht (-1)) hp]
 have pair_identity (v w:Fin d->O) (hne:w≠v) :
     (1+((d:O)+2)*dotProduct v w)^2*(d:O) =
       (d:O)*(d+3) - 2*((d:O)+2)*defect v w:=by
   simp [defect,hne,kernel];ring
 have pair_range {v w:Fin d->O} (hv:v ∈ X) (hw:w ∈ X) (hne:w≠v) :
     (d:O)+3 - 4*((d:O)+2)/d<=(1+((d:O)+2)*dotProduct v w)^2 /\
     (1+((d:O)+2)*dotProduct v w)^2<=(d:O)+3+4*((d:O)+2)/d:=by
   have hpos:(0:O) < d:=by positivity
   obtain ⟨hlo,hhi⟩:=defect_bound hv hw
   have hp:0<=(d:O)+2:=by positivity
   constructor
   . apply (mul_le_mul_iff_left₀ hpos).mp
     rw [pair_identity v w hne,sub_mul,div_mul_cancel₀ _ hpos.ne']
     linarith [mul_le_mul_of_nonneg_left hhi hp]
   . apply (mul_le_mul_iff_left₀ hpos).mp
     rw [pair_identity v w hne,add_mul,div_mul_cancel₀ _ hpos.ne']
     linarith [mul_le_mul_of_nonneg_left hlo hp]
 let remGram (a x y:Fin d->O):O:=2*defect x y - defect a x*defect a y
 have remGram_mass {a:Fin d->O} (ha:a ∈ X) :
     ∑ x ∈ X,remGram a x x=2*(X.card:O):=by
   have he (x) (hx:x ∈ X):remGram a x x=4 - defect a x*defect a x:=by
     unfold remGram;rw [defect_diag hx];ring
   rw [sum_congr rfl he,sum_sub_distrib,defect_gram ha ha,defect_diag ha,
     sum_const,nsmul_eq_mul];ring
 have remGram_mul {a x y:Fin d->O} (ha:a ∈ X) (hx:x ∈ X) (hy:y ∈ X) :
     ∑ z ∈ X,remGram a x z*remGram a y z=2*(X.card:O)*remGram a x y:=by
   have he (z:Fin d->O):remGram a x z*remGram a y z =
       4*(defect x z*defect y z) -
       (2*defect a y)*(defect a z*defect x z) -
       (2*defect a x)*(defect a z*defect y z) +
       (defect a x*defect a y)*(defect a z*defect a z):=by unfold remGram;ring
   simp_rw [he]
   rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,<- Finset.mul_sum,<- Finset.mul_sum,
     <- Finset.mul_sum,<- Finset.mul_sum,defect_gram hx hy,
     defect_gram ha hx,defect_gram ha hy,defect_gram ha ha,defect_diag ha]
   unfold remGram;ring
 have has_pivot {a:Fin d->O} (ha:a ∈ X):∃ p ∈ X,0 < remGram a p p:=by
   by_contra! hn
   have hm:∑ p ∈ X,remGram a p p<=0:=Finset.sum_nonpos hn
   rw [remGram_mass ha] at hm
   have hp:(0:O) < X.card:=by exact_mod_cast Finset.card_pos.mpr h.1
   linarith
 obtain ⟨a,ha⟩:=h.1
 obtain ⟨p,hp,ht⟩:=has_pivot ha
 let T:=remGram a
 have ht':0 < T p p:=ht
 let u:=fun x=>defect a x/2
 let v:=fun x=>T p x/(2*Real.sqrt (T p p))
 have hg (x) (hx:x ∈ X) (y) (hy:y ∈ X) :
     defect x y=2*(u x*u y+v x*v y):=by
   have hr:T p p*T x y=T p x*T p y:=rank_one_of_mass (T:=T)
     (remGram_mass ha) (fun _ h1 _ h2=>remGram_mul ha h1 h2) hp hx hy
   have hv:v x*v y=T x y/4:=by
     dsimp only [v]
     rw [div_mul_div_comm,<- hr,<- sq,mul_pow,Real.sq_sqrt ht'.le]
     field_simp;ring
   rw [hv];dsimp only [u,T,remGram];ring
 refine ⟨u,v,?_,?_,fun _ hx _ hy hne=>pair_range hx hy hne,?_,?_,?_⟩
 . intro x hx
   have hf:=hg x hx x hx
   rw [defect_diag hx] at hf
   simp only [sq];linarith
 . intro x hx y hy hne
   rw [pair_identity x y hne,hg x hx y hy];ring
 . intro x hx
   have he:=defect_sum hx (fun _=>1)
   simp only [one_mul,kernel_mass hx] at he
   rw [sum_congr rfl (hg x hx),<- mul_sum] at he
   linarith
 . intro x hx i
   have he:=defect_sum hx (fun y=>y i)
   rw [kernel_linear x i,sum_congr rfl (fun y hy=>by
     show y i*defect x y=2*(y i*(u x*u y+v x*v y))
     rw [hg x hx y hy];ring),<- mul_sum] at he
   linarith
 . intro x hx i j
   have he:=defect_sum hx (fun y=>y i*y j)
   rw [kernel_quadratic hx i j,sum_congr rfl (fun y hy=>by
     show y i*y j*defect x y=2*(y i*y j*(u x*u y+v x*v y))
     rw [hg x hx y hy];ring),<- mul_sum] at he
   linarith
noncomputable def nMk (d:ℕ) (v w:Fin d->O):ℕ :=
 if 1+((d:O)+2)*dotProduct v w < 0 then 1 else 0
lemma parity_count {α : Type} (S:Finset α) (f : α -> α -> ℕ)
   (hs:∀ x y,f x y=f y x) (hz:∀ x ∈ S,f x x=0) :
   ∃ m:ℕ,(∑ x ∈ S,∑ y ∈ S,f x y)=m+m:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨0,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨m,hm⟩:=ih (fun x hx=>hz x (mem_insert_of_mem hx))
   refine ⟨m+∑ x ∈ S,f a x,?_⟩
   simp_rw [sum_insert ha,hz a (mem_insert_self _ _)]
   rw [Finset.sum_add_distrib,hm]
   have hEq:∑ x ∈ S,f x a=∑ x ∈ S,f a x:=sum_congr rfl fun x _=>hs x a
   omega
lemma erMm (h:IsSphericalFourDesign X) {v:Fin d->O} (hv:v ∈ X) :
   let T:=X.erase v
   (T.card:O)=(X.card:O) - 1 /\
   (∑ x ∈ T,dotProduct v x = -1) /\
   (∑ x ∈ T,dotProduct v x^2=(X.card:O)/d - 1) /\
   (∑ x ∈ T,dotProduct v x^3 = -1) /\
   (∑ x ∈ T,dotProduct v x^4=3*((X.card:O)/((d:O)*(d+2))) - 1):=by
 classical
 dsimp only
 refine ⟨?_,?_,?_,?_,?_⟩
 . have hpos:1<=X.card:=Finset.card_pos.mpr ⟨v,hv⟩
   rw [card_erase_of_mem hv,Nat.cast_sub hpos,Nat.cast_one]
 . have he:=sum_erase_add X (dotProduct v) hv
   rw [ip_one h,ip_self h hv] at he
   linarith
 . have he:=sum_erase_add X (fun x=>dotProduct v x^2) hv
   simp only [sq,ip_two h,ip_self h hv] at he
   have:∑ x ∈ X.erase v,dotProduct v x^2=∑ x ∈ X.erase v,dotProduct v x*dotProduct v x :=
     sum_congr rfl fun _ _=>sq _
   rw [this];linarith
 . have he:=sum_erase_add X (fun x=>dotProduct v x^3) hv
   rw [ip_three h,ip_self h hv,one_pow] at he
   linarith
 . have he:=sum_erase_add X (fun x=>dotProduct v x^4) hv
   rw [ip_four h hv,ip_self h hv,one_pow] at he
   linarith
lemma nMse (h:IsSphericalFourDesign X) {v:Fin d->O} (hv:v ∈ X) :
   ∑ x ∈ X.erase v,(nMk d v x:O)=((∑ x ∈ X,nMk d v x:ℕ):O):=by
 classical
 have hz:nMk d v v=0:=by
   unfold nMk
   rw [ip_self h hv,mul_one]
   have:¬ (1+((d:O)+2) < 0):=by linarith [Nat.cast_nonneg (α := O) d]
   simp [this]
 have he:=sum_erase_add X (nMk d v) hv
 rw [hz,add_zero] at he
 rw [<- he,Nat.cast_sum]
lemma bn4 (x a b:O) (ha:a<=10000*x) (hb:10000*x<=b)
   (P:O) (c0 c1 c2 c3 c4 den:O)
   (h0:0<=c0) (h1:0<=c1) (h2:0<=c2) (h3:0<=c3) (h4:0<=c4) (hd:0 < den)
   (heq:P=(c0*(b - 10000*x)^4 +
     c1*(10000*x - a)*(b - 10000*x)^3 +
     c2*(10000*x - a)^2*(b - 10000*x)^2 +
     c3*(10000*x - a)^3*(b - 10000*x) +
     c4*(10000*x - a)^4)/den):0<=P:=by
 have hu:0<=10000*x - a:=sub_nonneg.mpr ha
 have hw:0<=b - 10000*x:=sub_nonneg.mpr hb
 rw [heq]
 positivity
lemma six_bounds (x:O) (hl:11/3<=(1+8*x)^2) (hh:(1+8*x)^2<=43/3) :
   let y:=(1000:O) - 2000*(if 1+8*x < 0 then 1 else 0)
   (657+3059*x - 7338*x^2 - 2339*x^3+17923*x^4)<=y /\
   y<=(835+2274*x - 7316*x^2 - 29*x^3+18126*x^4):=by
 dsimp only
 split_ifs with hn
 . have h1 : -5983<=10000*x:=by nlinarith
   have h2:10000*x <= -3643:=by nlinarith
   have hlo:0<=(-1000) - (657+3059*x - 7338*x^2 - 2339*x^3+17923*x^4) :=
     bn4 x (-5983) (-3643) h1 h2 _ 23824658822899117 14197057966749013828
       23089305464508807582 9478309863899514148 24866819879541277 299821953600000000000000000000
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   by_cases h3:10000*x <= -5120
   . have hhi:0<=(835+2274*x - 7316*x^2 - 29*x^3+18126*x^4) - (-1000) :=
       bn4 x (-5983) (-5120) h1 h3 _ 1844392708420219646 3467369063927571760
         1694185921599769600 84835875050496000 23680454287360000 5546808633610000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     constructor <;> linarith
   . have hhi:0<=(835+2274*x - 7316*x^2 - 29*x^3+18126*x^4) - (-1000) :=
       bn4 x (-5120) (-3643) (le_of_not_ge h3) h2 _ 23680454287360000 111641326396416000
         4826032942349593600 8214812994149749360 3563003804576357726 47590687778410000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     constructor <;> linarith
 . have h1:1143<=10000*x:=by nlinarith
   have h2:10000*x<=3483:=by nlinarith
   by_cases h3:10000*x<=2700
   . have hlo:0<=1000 - (657+3059*x - 7338*x^2 - 2339*x^3+17923*x^4) :=
       bn4 x 1143 2700 h1 h3 _ 896571752211111277 1411289928717671200
         487198604614020000 105799263952000000 27985665700000000 58769832140010000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     have hhi:0<=(835+2274*x - 7316*x^2 - 29*x^3+18126*x^4) - 1000 :=
       bn4 x 1143 2700 h1 h3 _ 23888482695477726 1198990371948255600
         2022096354665760000 854486154276000000 114017886600000000 58769832140010000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     constructor <;> linarith
   . have hlo:0<=1000 - (657+3059*x - 7338*x^2 - 2339*x^3+17923*x^4) :=
       bn4 x 2700 3483 (le_of_not_ge h3) h2 _ 27985665700000000 115032117712000000
         262589935997220000 210332264182679200 28051916618269117 3758781219210000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     have hhi:0<=(835+2274*x - 7316*x^2 - 29*x^3+18126*x^4) - 1000 :=
       bn4 x 2700 3483 (le_of_not_ge h3) h2 _ 114017886600000000 255712755156000000
         119130999507360000 21030780833559600 50407816720139646 3758781219210000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     constructor <;> linarith
theorem exclude_six (Y:Finset (Fin 6->O)) (hc:Y.card=29) :
   ¬ IsSphericalFourDesign Y:=by
 intro h
 obtain ⟨_,_,_,_,hr,_,_,_⟩:=complement (by decide) hc h
 have row_six {v:Fin 6->O} (hv:v ∈ Y):∑ x ∈ Y,nMk 6 v x=11:=by
   classical
   obtain ⟨h0,h1,h2,h3,h4⟩:=erMm h hv
   have hcast:=nMse h hv
   let F (x:Fin 6->O):=(1000:O) - 2000*(nMk 6 v x:O)
   have H (x) (hx:x ∈ Y.erase v) :
       (657+3059*dotProduct v x - 7338*dotProduct v x^2 -
         2339*dotProduct v x^3+17923*dotProduct v x^4)<=F x /\
       F x<=(835+2274*dotProduct v x - 7316*dotProduct v x^2 -
         29*dotProduct v x^3+18126*dotProduct v x^4):=by
     obtain ⟨hne,hx'⟩:=Finset.mem_erase.mp hx
     obtain ⟨ha,hb⟩:=hr v hv x hx' hne
     norm_num at ha hb
     have h8:(6:O)+2=8:=by norm_num
     simpa [F,nMk,h8,apply_ite Nat.cast] using six_bounds (dotProduct v x) (by linarith) (by linarith)
   have hlo:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).1
   have hhi:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).2
   simp only [F,sum_sub_distrib,sum_add_distrib,<- Finset.mul_sum,
     hcast,h1,h2,h3,h4,sum_const,nsmul_eq_mul,h0,hc] at hlo hhi
   have hle:((∑ x ∈ Y,nMk 6 v x:ℕ):O) < 12:=by norm_num at hlo ⊢;linarith
   have hge:10 < ((∑ x ∈ Y,nMk 6 v x:ℕ):O):=by norm_num at hhi ⊢;linarith
   norm_cast at hle hge;omega
 have hs (x y:Fin 6->O):nMk 6 x y=nMk 6 y x:=by unfold nMk;rw [ip_comm]
 have hz (x) (hx:x ∈ Y):nMk 6 x x=0:=by norm_num [nMk,ip_self h hx]
 obtain ⟨m,hm⟩:=parity_count Y (nMk 6) hs hz
 have ht:∑ x ∈ Y,∑ y ∈ Y,nMk 6 x y=∑ _ ∈ Y,(11:ℕ) :=
   sum_congr rfl fun _ hx=>row_six hx
 rw [ht,sum_const,hc,smul_eq_mul] at hm
 omega
lemma four_bounds (x:O) (hl:1<=(1+6*x)^2) (hh:(1+6*x)^2<=13) :
   let y:=(1000:O) - 2000*(if 1+6*x < 0 then 1 else 0)
   (-36+4080*x+1250*x^2 - 9755*x^3 - 8624*x^4)<=y /\
   y<=(1002+1451*x - 5872*x^2+1501*x^3+10295*x^4):=by
 dsimp only
 split_ifs with hn
 . have h1 : -7676<=10000*x:=by nlinarith
   have h2:10000*x <= -3333:=by nlinarith
   have hlo:0<=(-1000) - (-36+4080*x+1250*x^2 - 9755*x^3 - 8624*x^4):=by
     by_cases h3:10000*x <= -7025
     . exact bn4 x (-7676) (-7025) h1 h3 _ 169741052518336 247562145511600
         90430987672500 58286502015625 47652287500000 2290909280625000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x (-7025) (-3333) (le_of_not_ge h3) h2 _ 583740521875000 11527829061984375
         110466448423005625 74835986881243325 350238092177411 29031320841640000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(1002+1451*x - 5872*x^2+1501*x^3+10295*x^4) - (-1000):=by
     by_cases h3:10000*x <= -6808
     . exact bn4 x (-7676) (-6808) h1 h3 _ 2528127411517039 6378836217064148
         5560940698486576 1944051984114672 238385664078544 4434747842000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . by_cases h4:10000*x <= -6374
       . exact bn4 x (-6808) (-6374) (le_of_not_ge h3) h4 _ 3814170625256704 7332607878622848
           3749194806783616 486112246483832 259920265969699 4434747842000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
       . exact bn4 x (-6374) (-3333) (le_of_not_ge h4) h2 _ 4158724255515184 78695828771298912
           3235797618531580456 4860255159609099768 1875079509977612939 171039207755522000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
 . have h1:0<=10000*x:=by nlinarith
   have h2:10000*x<=4343:=by nlinarith
   have hlo:0<=1000 - (-36+4080*x+1250*x^2 - 9755*x^3 - 8624*x^4):=by
     by_cases h3:10000*x<=434
     . exact bn4 x 0 434 h1 h3 _ 11562500000000000 44273750000000000
         63419972656250000 40277595280653125 9569214099986959 395959628750000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . by_cases h4:10000*x<=3474
       . exact bn4 x 434 3474 (le_of_not_ge h3) h4 _ 66984498699908713 169837249681181972
           108453568408874438 30449766669812 183940455548633 6672435200000000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
       . exact bn4 x 3474 4343 (le_of_not_ge h4) h2 _ 1471523644389064 7499031883479892
           85226428242714166 162758000342609383 83866454864247464 356417584950625000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(1002+1451*x - 5872*x^2+1501*x^3+10295*x^4) - 1000:=by
     by_cases h3:10000*x<=3691
     . exact bn4 x 0 3691 h1 h3 _ 4000000000000000 1087128200000000000
         1637442991360000000 180454756369742000 8288788963348299 371198469114722000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x 3691 4343 (le_of_not_ge h3) h2 _ 8288788963348299 7135286024983708
         7426764146859826 35860529091923132 27652350919568859 361426821632000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
lemma nC4 (Y:Finset (Fin 4->O)) (hc:Y.card=16) (h:IsSphericalFourDesign Y)
   {v:Fin 4->O} (hv:v ∈ Y) :
   ∑ x ∈ Y,nMk 4 v x=6\/∑ x ∈ Y,nMk 4 v x=7:=by
 classical
 obtain ⟨_,_,_,_,hr,_,_,_⟩:=complement (by decide) hc h
 obtain ⟨h0,h1,h2,h3,h4⟩:=erMm h hv
 have hcast:=nMse h hv
 let F (x:Fin 4->O):=(1000:O) - 2000*(nMk 4 v x:O)
 have H (x) (hx:x ∈ Y.erase v) :
     (-36+4080*dotProduct v x+1250*dotProduct v x^2 -
       9755*dotProduct v x^3 - 8624*dotProduct v x^4)<=F x /\
     F x<=(1002+1451*dotProduct v x - 5872*dotProduct v x^2 +
       1501*dotProduct v x^3+10295*dotProduct v x^4):=by
   obtain ⟨hne,hx'⟩:=Finset.mem_erase.mp hx
   obtain ⟨ha,hb⟩:=hr v hv x hx' hne
   norm_num at ha hb
   have h6:(4:O)+2=6:=by norm_num
   simpa [F,nMk,h6,apply_ite Nat.cast] using
     four_bounds (dotProduct v x) (by nlinarith [sq_abs (1+6*dotProduct v x)]) (by linarith)
 have hlo:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).1
 have hhi:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).2
 simp only [F,sum_sub_distrib,sum_add_distrib,<- Finset.mul_sum,
   hcast,h1,h2,h3,h4,sum_const,nsmul_eq_mul,h0,hc] at hlo hhi
 have hle:((∑ x ∈ Y,nMk 4 v x:ℕ):O) < 8:=by norm_num at hlo ⊢;linarith
 have hge:5 < ((∑ x ∈ Y,nMk 4 v x:ℕ):O):=by norm_num at hhi ⊢;linarith
 norm_cast at hle hge;omega
lemma five_bounds (x:O) (hl:12/5<=(1+7*x)^2) (hh:(1+7*x)^2<=68/5) :
   let y:=(1000:O) - 2000*(if 1+7*x < 0 then 1 else 0)
   (69+4340*x+719*x^2 - 12773*x^3 - 11554*x^4)<=y /\
   y<=(890+1928*x - 6499*x^2+658*x^3+13686*x^4):=by
 dsimp only
 split_ifs with hn
 . have h1 : -6697<=10000*x:=by nlinarith
   have h2:10000*x <= -3641:=by nlinarith
   have hlo:0<=(-1000) - (69+4340*x+719*x^2 - 12773*x^3 - 11554*x^4):=by
     by_cases h3:10000*x <= -6545
     . exact bn4 x (-6697) (-6545) h1 h3 _ 13167425748705737 47169390687723780
         67945126281684950 46732597808450500 12792520198435625 2668974080000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x (-6545) (-3641) (le_of_not_ge h3) h2 _ 12792520198435625 135949360986426500
         1974538577591894550 1452534673316021060 12008162669161097 355595660513280000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(890+1928*x - 6499*x^2+658*x^3+13686*x^4) - (-1000):=by
     by_cases h3:10000*x <= -5781
     . exact bn4 x (-6697) (-5781) h1 h3 _ 1196696121961369483 2531241375605405436
         1630509240102361042 315719698172679644 24573286161838203 3520074855680000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . by_cases h4:10000*x <= -5475
       . exact bn4 x (-5781) (-5475) (le_of_not_ge h3) h4 _ 8191095387279401 8553127772279900
           7417319381253750 20459752949937500 13424465078515625 14612834160000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
       . exact bn4 x (-5475) (-3641) (le_of_not_ge h4) h2 _ 40273395235546875 758727785901062500
           4899455042508111250 6779654418405045700 2676072108410875723 56567544825680000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
 . have h1:784<=10000*x:=by nlinarith
   have h2:10000*x<=3840:=by nlinarith
   have hlo:0<=1000 - (69+4340*x+719*x^2 - 12773*x^3 - 11554*x^4):=by
     by_cases h3:10000*x<=2923
     . exact bn4 x 784 2923 h1 h3 _ 988193867736449024 2457280029358221312
         1649429058749200896 147234428282949608 7202594200793619 34889270421735000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . by_cases h4:10000*x<=3228
       . exact bn4 x 2923 3228 (le_of_not_ge h3) h4 _ 21607782602380857 35772875568946408
           53973999124668032 90788939637520768 51030025619078912 43268253125000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
       . exact bn4 x 3228 3840 (le_of_not_ge h4) h2 _ 199336037574527 1685646809843990
           5241610645825800 6347599172816000 2595464987120000 2739906405000000000000000
           (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(890+1928*x - 6499*x^2+658*x^3+13686*x^4) - 1000:=by
     by_cases h3:10000*x<=3076
     . exact bn4 x 784 3076 h1 h3 _ 13299805956736 1467003177250816
         2324044392797736 688296275428636 63846899366701 179666553735000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x 3076 3840 (le_of_not_ge h3) h2 _ 191540698100103 333254114438580
         64597142285800 47992998048000 134216370080000 6654316805000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
lemma nC5 (Y:Finset (Fin 5->O)) (hc:Y.card=22) (h:IsSphericalFourDesign Y)
   {v:Fin 5->O} (hv:v ∈ Y) :
   ∑ x ∈ Y,nMk 5 v x=8\/∑ x ∈ Y,nMk 5 v x=9:=by
 classical
 obtain ⟨_,_,_,_,hr,_,_,_⟩:=complement (by decide) hc h
 obtain ⟨h0,h1,h2,h3,h4⟩:=erMm h hv
 have hcast:=nMse h hv
 let F (x:Fin 5->O):=(1000:O) - 2000*(nMk 5 v x:O)
 have H (x) (hx:x ∈ Y.erase v) :
     (69+4340*dotProduct v x+719*dotProduct v x^2 -
       12773*dotProduct v x^3 - 11554*dotProduct v x^4)<=F x /\
     F x<=(890+1928*dotProduct v x - 6499*dotProduct v x^2 +
       658*dotProduct v x^3+13686*dotProduct v x^4):=by
   obtain ⟨hne,hx'⟩:=Finset.mem_erase.mp hx
   obtain ⟨ha,hb⟩:=hr v hv x hx' hne
   norm_num at ha hb
   have h7:(5:O)+2=7:=by norm_num
   simpa [F,nMk,h7,apply_ite Nat.cast] using five_bounds (dotProduct v x) (by linarith) (by linarith)
 have hlo:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).1
 have hhi:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).2
 simp only [F,sum_sub_distrib,sum_add_distrib,<- Finset.mul_sum,
   hcast,h1,h2,h3,h4,sum_const,nsmul_eq_mul,h0,hc] at hlo hhi
 have hle:((∑ x ∈ Y,nMk 5 v x:ℕ):O) < 10:=by norm_num at hlo ⊢;linarith
 have hge:7 < ((∑ x ∈ Y,nMk 5 v x:ℕ):O):=by norm_num at hhi ⊢;linarith
 norm_cast at hle hge;omega
lemma seven_bounds (x:O) (hl:34/7<=(1+9*x)^2) (hh:(1+9*x)^2<=106/7) :
   let y:=(1000:O) - 2000*(if 1+9*x < 0 then 1 else 0)
   (675+3163*x - 8306*x^2 - 2675*x^3+23671*x^4)<=y /\
   y<=(799+2571*x - 8188*x^2 - 768*x^3+23378*x^4):=by
 dsimp only
 split_ifs with hn
 . have h1 : -5435<=10000*x:=by nlinarith
   have h2:10000*x <= -3559:=by nlinarith
   have hlo:0<=(-1000) - (675+3163*x - 8306*x^2 - 2675*x^3+23671*x^4) :=
     bn4 x (-5435) (-3559) h1 h2 _ 3868965800479375 1457318199359659500
       2437771561230557450 1029668904214324620 3462407705695967 17694296327680000000000000000
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(799+2571*x - 8188*x^2 - 768*x^3+23378*x^4) - (-1000):=by
     by_cases h3:10000*x <= -4685
     . exact bn4 x (-5435) (-4685) h1 h3 _ 129931737176481 238248541468124
         107646721960486 927853722524 2255442303681 281250000000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x (-4685) (-3559) (le_of_not_ge h3) h2 _ 12686862958205625 119100568164451500
         1782292645252198150 2939824293728444940 1282735532828526729 8037547756880000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
 . have h1:1337<=10000*x:=by nlinarith
   have h2:10000*x<=3213:=by nlinarith
   have hlo:0<=1000 - (675+3163*x - 8306*x^2 - 2675*x^3+23671*x^4):=by
     by_cases h3:10000*x<=2087
     . exact bn4 x 1337 2087 h1 h3 _ 494117387042377369 1207857525157220476
         1043625551770772214 398027018176892476 60651952177213369 3164062500000000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x 2087 3213 (le_of_not_ge h3) h2 _ 60651952177213369 9271768894170924
         145034271120747014 260942872851139724 26477059856728969 16075095513760000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   have hhi:0<=(799+2571*x - 8188*x^2 - 768*x^3+23378*x^4) - 1000:=by
     by_cases h3:10000*x<=2462
     . exact bn4 x 1337 2462 h1 h3 _ 10056293994456329 357382361735501816
         632839587863611224 317297209443854816 50507207143554704 8009033203125000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
     . exact bn4 x 2462 3213 (le_of_not_ge h3) h2 _ 50507207143554704 125080780544799584
         65065091575888024 4048105839231384 17274824993791929 1590485640005000000000000000
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
   constructor <;> linarith
lemma nC7 (Y:Finset (Fin 7->O)) (hc:Y.card=37) (h:IsSphericalFourDesign Y)
   {v:Fin 7->O} (hv:v ∈ Y) :
   ∑ x ∈ Y,nMk 7 v x=14:=by
 classical
 obtain ⟨_,_,_,_,hr,_,_,_⟩:=complement (by decide) hc h
 obtain ⟨h0,h1,h2,h3,h4⟩:=erMm h hv
 have hcast:=nMse h hv
 let F (x:Fin 7->O):=(1000:O) - 2000*(nMk 7 v x:O)
 have H (x) (hx:x ∈ Y.erase v) :
     (675+3163*dotProduct v x - 8306*dotProduct v x^2 -
       2675*dotProduct v x^3+23671*dotProduct v x^4)<=F x /\
     F x<=(799+2571*dotProduct v x - 8188*dotProduct v x^2 -
       768*dotProduct v x^3+23378*dotProduct v x^4):=by
   obtain ⟨hne,hx'⟩:=Finset.mem_erase.mp hx
   obtain ⟨ha,hb⟩:=hr v hv x hx' hne
   norm_num at ha hb
   have h9:(7:O)+2=9:=by norm_num
   simpa [F,nMk,h9,apply_ite Nat.cast] using seven_bounds (dotProduct v x) (by linarith) (by linarith)
 have hlo:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).1
 have hhi:=Finset.sum_le_sum (s:=Y.erase v) fun x hx=>(H x hx).2
 simp only [F,sum_sub_distrib,sum_add_distrib,<- Finset.mul_sum,
   hcast,h1,h2,h3,h4,sum_const,nsmul_eq_mul,h0,hc] at hlo hhi
 have hle:((∑ x ∈ Y,nMk 7 v x:ℕ):O) < 15:=by norm_num at hlo ⊢;linarith
 have hge:13 < ((∑ x ∈ Y,nMk 7 v x:ℕ):O):=by norm_num at hhi ⊢;linarith
 norm_cast at hle hge;omega
end S4D.Base

namespace S4D.PartA
open Matrix Polynomial BigOperators
lemma prod_le_pow_div_card {ι : Type*} (s:Finset ι) (f : ι -> O)
   (hs:s.Nonempty) (hf:∀ i ∈ s,0<=f i) :
   ∏ i ∈ s,f i<=((∑ i ∈ s,f i)/(s.card:O))^s.card:=by
 have hcard_pos:(0:O) < (s.card:O):=Nat.cast_pos.mpr hs.card_pos
 have hcard_ne:(s.card:O)≠0:=ne_of_gt hcard_pos
 have hgm:=Real.geom_mean_le_arith_mean_weighted s
   (fun _=>(s.card:O)⁻¹) f
   (fun _ _=>inv_nonneg.mpr (le_of_lt hcard_pos))
   (by simp [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hcard_ne])
   hf
 have hgm' : ∏ i ∈ s,f i^(s.card:O)⁻¹ <= (∑ i ∈ s,f i)/(s.card:O):=by
   simpa only [<- Finset.mul_sum,div_eq_inv_mul] using hgm
 have hpow:=pow_le_pow_left₀
   (Finset.prod_nonneg fun i hi=>Real.rpow_nonneg (hf i hi) _) hgm' s.card
 refine le_trans (le_of_eq ?_) hpow
 rw [<- Finset.prod_pow]
 refine Finset.prod_congr rfl fun i hi => ?_
 rw [<- Real.rpow_natCast,<- Real.rpow_mul (hf i hi),inv_mul_cancel₀ hcard_ne,Real.rpow_one]
noncomputable def bnC (n:ℕ):O :=
 Ring.choose ((1/2:O)+(n:O) - 1) n
lemma binomCoeff_eq_multichoose (n:ℕ) :
   bnC n=Ring.multichoose (1/2:O) n:=by
 unfold bnC
 rw [Ring.multichoose_eq]
lemma binomCoeff_zero:bnC 0=1:=by
 unfold bnC
 exact Ring.choose_zero_right _
lemma binomCoeff_one:bnC 1=1/2:=by
 unfold bnC
 rw [Ring.choose_one_right]
 norm_num
lemma binomCoeff_succ (n:ℕ) :
   ((n:O)+1)*bnC (n+1)=((n:O)+1/2)*bnC n:=by
 have h1:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:O) (n+1)
 have h0:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:O) n
 simp only [nsmul_eq_mul,<- binomCoeff_eq_multichoose] at h1 h0
 rw [Polynomial.ascPochhammer_smeval_cast,Polynomial.ascPochhammer_smeval_eq_eval] at h1 h0
 rw [ascPochhammer_succ_eval] at h1
 rw [<- h0] at h1
 have hfac:((n+1).factorial:O)=((n:O)+1)*(n.factorial:O):=by
   rw [Nat.factorial_succ]
   push_cast
   ring
 rw [hfac] at h1
 have hne:(n.factorial:O)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 apply mul_right_cancel₀ hne
 linarith
lemma binomCoeff_two:bnC 2=3/8:=by
 have h:=binomCoeff_succ 1
 rw [binomCoeff_one] at h
 norm_num at h
 linarith
lemma binomCoeff_pos (n:ℕ):0 < bnC n:=by
 induction n with
 | zero=>rw [binomCoeff_zero];norm_num
 | succ n ih =>
   have h:=binomCoeff_succ n
   have h1:(0:O) < (n:O)+1:=by positivity
   have h2:(0:O) < ((n:O)+1/2)*bnC n:=by positivity
   nlinarith
lemma binomCoeff_succ_le (n:ℕ):bnC (n+1)<=bnC n:=by
 have h:=binomCoeff_succ n
 have hpos:=binomCoeff_pos n
 have h1:(0:O) < (n:O)+1:=by positivity
 nlinarith
lemma binomCoeff_le_three_eighths (n:ℕ) (hn:2<=n):bnC n<=3/8:=by
 induction n,hn using Nat.le_induction with
 | base=>rw [binomCoeff_two]
 | succ k _ ih=>exact le_trans (binomCoeff_succ_le k) ih
lemma hasSum_inv_sqrt_one_sub {t:O} (ht : |t| < 1) :
   HasSum (fun n:ℕ=>bnC n*t^n) (Real.sqrt (1 - t))⁻¹ := by
 have hps:=Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2:O)
 have ht_mem:t ∈ Metric.eball (0:O) 1:=by
   rw [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm]
   exact_mod_cast ht
 have hs:=hps.hasSum ht_mem
 have hval:1/(1 - (0+t))^(1/2:O)=(Real.sqrt (1 - t))⁻¹ := by
   rw [zero_add,one_div,Real.sqrt_eq_rpow]
 rw [hval] at hs
 refine hs.congr_fun fun n => ?_
 simp [FormalMultilinearSeries.ofScalars,bnC]
lemma inv_sqrt_one_sub_tail_le {c:O} (hc0:0 < c) (hc1:c < 1) :
   (Real.sqrt (1 - c))⁻¹ - 1 - c/2<=(3/8)*c^2/(1 - c):=by
 have habs : |c| < 1:=by rw [abs_of_pos hc0];exact hc1
 have h1:=hasSum_inv_sqrt_one_sub habs
 have h2:HasSum (fun j:ℕ=>bnC (j+2)*c^(j+2))
     ((Real.sqrt (1 - c))⁻¹ - (∑ i ∈ Finset.range 2,bnC i*c^i)) :=
   (hasSum_nat_add_iff' 2).mpr h1
 have hsum2:∑ i ∈ Finset.range 2,bnC i*c^i=1+c/2:=by
   simp [Finset.sum_range_succ,binomCoeff_zero,binomCoeff_one]
   ring
 rw [hsum2] at h2
 have hgeom:HasSum (fun j:ℕ=>(3/8:O)*c^2*c^j)
     ((3/8:O)*c^2*(1 - c)⁻¹) :=
   (hasSum_geometric_of_lt_one (le_of_lt hc0) hc1).mul_left ((3/8:O)*c^2)
 have hle:(Real.sqrt (1 - c))⁻¹ - (1+c/2)<=(3/8:O)*c^2*(1 - c)⁻¹ := by
   refine hasSum_le (fun j => ?_) h2 hgeom
   have hb:bnC (j+2)<=3/8:=binomCoeff_le_three_eighths (j+2) (by omega)
   have hpow:c^(j+2)=c^2*c^j:=by ring
   rw [hpow]
   have hcn:0<=c^2*c^j:=by positivity
   nlinarith
 rw [show (3/8:O)*c^2/(1 - c)=(3/8:O)*c^2*(1 - c)⁻¹ from div_eq_mul_inv _ _]
 linarith
lemma coeff_comp_two_X (p:ℤ[X]) (k:ℕ) :
   (p.comp (2*X)).coeff k=(2:ℤ)^k*p.coeff k:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   rw [Polynomial.add_comp,Polynomial.coeff_add,Polynomial.coeff_add,hp,hq,mul_add]
 | monomial n a =>
   rw [Polynomial.monomial_comp,mul_pow]
   have h2:(2:ℤ[X])^n=C ((2:ℤ)^n):=by simp
   rw [h2,<- mul_assoc,<- C_mul,Polynomial.C_mul_X_pow_eq_monomial,
     Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   split_ifs with h
   . subst h;ring
   . simp
lemma odd_matrix_charpoly_dvd {N:ℕ} (hN:1<=N)
   (M:Matrix (Fin N) (Fin N) ℤ) (hodd:∀ i j,Odd (M i j)) :
   ∀ h:ℕ,1<=h->h<=N->(2:ℤ)^(h - 1) ∣ M.charpoly.coeff (N - h):=by
 let i0:Fin N:=⟨0,by omega⟩
 let φ : ℤ[X] →+* ℤ[X]:=Polynomial.eval₂RingHom C (2*X)
 have hφ_comp:∀ p:ℤ[X],φ p=p.comp (2*X):=fun _=>rfl
 let B:Matrix (Fin N) (Fin N) ℤ[X]:=M.charmatrix.map φ
 have hBdet:B.det=M.charpoly.comp (2*X):=by
   rw [<- hφ_comp,Matrix.charpoly]
   exact (RingHom.map_det φ M.charmatrix).symm
 let E:Matrix (Fin N) (Fin N) ℤ[X] :=
   Matrix.of fun i j=>if i=j then 1 else if j=i0 then -1 else 0
 have hE_lower:E.IsLowerTriangular:=by
   intro i j hij
   have hne:i≠j:=ne_of_lt hij
   have hj0:j≠i0:=by
     intro hj
     have:j.val=0:=congrArg Fin.val hj
     have:i.val < j.val:=hij
     omega
   simp [E,hne,hj0]
 have hEdet:E.det=1:=by
   rw [Matrix.det_of_isLowerTriangular E hE_lower]
   simp [E]
 have hB_entry:∀ i j:Fin N,B i j=(if i=j then 2*X else 0) - C (M i j):=by
   intro i j
   simp only [B,Matrix.map_apply,Matrix.charmatrix,Matrix.sub_apply,Matrix.scalar_apply,
     Matrix.diagonal_apply,map_sub,φ]
   split_ifs with h
   . simp
   . simp
 have hEB_entry:∀ i j:Fin N,(E*B) i j=if i=i0 then B i0 j else B i j - B i0 j:=by
   intro i j
   rw [Matrix.mul_apply]
   by_cases hi:i=i0
   . subst hi
     rw [if_pos rfl,Finset.sum_eq_single i0]
     . simp [E]
     . intro k _ hk
       simp [E,hk.symm,hk]
     . intro h;exact absurd (Finset.mem_univ _) h
   . rw [if_neg hi]
     have hsub:({i,i0}:Finset (Fin N)) ⊆ Finset.univ:=Finset.subset_univ _
     rw [<- Finset.sum_subset hsub]
     . rw [Finset.sum_pair hi]
       simp [E,hi]
       ring
     . intro k _ hk
       simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
       simp [E,Ne.symm hk.1,hk.2]
 have hhalf:∀ i j:Fin N,∃ c:ℤ,M i j - M i0 j=2*c:=by
   intro i j
   rcases hodd i j with ⟨a,ha⟩
   rcases hodd i0 j with ⟨b,hb⟩
   exact ⟨a - b,by linarith⟩
 choose half hhalf_eq using hhalf
 let D:Matrix (Fin N) (Fin N) ℤ[X] :=
   Matrix.of fun i j =>
     if i=i0 then B i0 j
     else (if i=j then X else 0) - (if i0=j then X else 0) - C (half i j)
 let diag2:Matrix (Fin N) (Fin N) ℤ[X] :=
   Matrix.diagonal fun i=>if i=i0 then 1 else 2
 have hfact:E*B=diag2*D:=by
   ext i j
   rw [hEB_entry]
   dsimp only [diag2]
   rw [Matrix.diagonal_mul]
   by_cases hi:i=i0
   . subst hi;simp [D]
   . simp only [D,Matrix.of_apply,if_neg hi,hB_entry]
     have hc:C (M i j)=C (M i0 j)+2*C (half i j):=by
       have h1:C (M i j) - C (M i0 j)=2*C (half i j):=by
         rw [<- map_sub,hhalf_eq i j,map_mul,map_ofNat]
       linear_combination h1
     rw [hc]
     by_cases hij:i=j <;> by_cases hi0j:i0=j <;>
       simp only [hij,hi0j,ite_true,ite_false] <;> ring
 have hdiag2_det:diag2.det=(2:ℤ[X])^(N - 1):=by
   rw [Matrix.det_diagonal]
   have h1:(∏ i:Fin N,(if i=i0 then (1:ℤ[X]) else 2)) =
       ∏ i ∈ Finset.univ.erase i0,(2:ℤ[X]):=by
     rw [<- Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
     simp only [ite_true,one_mul]
     refine Finset.prod_congr rfl fun i hi => ?_
     rw [if_neg (Finset.ne_of_mem_erase hi)]
   rw [h1,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i0),
     Finset.card_univ,Fintype.card_fin]
 have hP_dvd:M.charpoly.comp (2*X)=C ((2:ℤ)^(N - 1))*D.det:=by
   have hdet:=congrArg Matrix.det hfact
   rw [Matrix.det_mul,Matrix.det_mul,hEdet,one_mul,hBdet,hdiag2_det] at hdet
   rw [hdet]
   simp [map_pow]
 intro h hh1 hhN
 have hcoeff:=congrArg (fun p:ℤ[X]=>p.coeff (N - h)) hP_dvd
 rw [coeff_comp_two_X,Polynomial.coeff_C_mul] at hcoeff
 have hexp:N - 1=(N - h)+(h - 1):=by omega
 rw [hexp,pow_add,mul_assoc] at hcoeff
 have hne:(2:ℤ)^(N - h)≠0:=by positivity
 have hres:M.charpoly.coeff (N - h)=(2:ℤ)^(h - 1)*D.det.coeff (N - h) :=
   mul_left_cancel₀ hne hcoeff
 exact ⟨D.det.coeff (N - h),hres⟩
lemma odd_hermitian_prod_nonzero_eigs {N:ℕ} (hN:1<=N)
   (M_int:Matrix (Fin N) (Fin N) ℤ) (hodd:∀ i j,Odd (M_int i j))
   (M:Matrix (Fin N) (Fin N) O) (hM_eq:M=M_int.map (Int.cast:ℤ->O))
   (μ : Fin N->O) (hchar:M.charpoly = ∏ i:Fin N,(X - C (μ i)))
   (h_ne_empty:(Finset.univ.filter fun i:Fin N => μ i≠0).Nonempty) :
   (1/2:O) <= ∏ i ∈ Finset.univ.filter (fun i:Fin N => μ i≠0),(|μ i| / 2):=by
 set NZ:Finset (Fin N):=Finset.univ.filter fun i => μ i≠0
 set h:=NZ.card
 have hh1:1<=h:=h_ne_empty.card_pos
 have hhN:h<=N:=by
   simpa [Fintype.card_fin] using Finset.card_le_univ NZ
 have hM_char_map:M.charpoly=M_int.charpoly.map (Int.castRingHom O):=by
   rw [hM_eq]
   exact Matrix.charpoly_map M_int (Int.castRingHom O)
 have hsplit:M.charpoly=X^(N - h) * ∏ i ∈ NZ,(X - C (μ i)):=by
   rw [hchar,<- Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => μ i=0)]
   have hzero : ∏ i ∈ Finset.univ.filter (fun i => μ i=0),(X - C (μ i))=X^(N - h):=by
     have h1 : ∏ i ∈ Finset.univ.filter (fun i => μ i=0),(X - C (μ i)) =
         ∏ _i ∈ Finset.univ.filter (fun i => μ i=0),(X:O[X]):=by
       refine Finset.prod_congr rfl fun i hi => ?_
       have hμ : μ i=0:=(Finset.mem_filter.mp hi).2
       simp [hμ]
     rw [h1,Finset.prod_const]
     have hcard:(Finset.univ.filter (fun i:Fin N => μ i=0)).card=N - h:=by
       have htot:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin N)))
         (p:=fun i => μ i=0)
       simp only [Finset.card_univ,Fintype.card_fin] at htot
       have hnz_eq:Finset.univ.filter (fun i:Fin N=>¬μ i=0)=NZ:=rfl
       rw [hnz_eq] at htot
       omega
     rw [hcard]
   rw [hzero]
 have hcoeff_real:M.charpoly.coeff (N - h) = ∏ i ∈ NZ,(-μ i):=by
   have h1:=Polynomial.coeff_X_pow_mul (∏ i ∈ NZ,(X - C (μ i))) (N - h) 0
   simp only [zero_add] at h1
   rw [hsplit,h1,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
   refine Finset.prod_congr rfl fun i _ => ?_
   simp
 have hcoeff_int:((M_int.charpoly.coeff (N - h):ℤ):O) = ∏ i ∈ NZ,(-μ i):=by
   rw [<- hcoeff_real,hM_char_map,Polynomial.coeff_map,Int.coe_castRingHom]
 have hprod_pos:0 < ∏ i ∈ NZ,|μ i| :=
   Finset.prod_pos fun i hi=>abs_pos.mpr (Finset.mem_filter.mp hi).2
 have habs_eq : |((M_int.charpoly.coeff (N - h):ℤ):O)| = ∏ i ∈ NZ,|μ i| := by
   rw [hcoeff_int,Finset.abs_prod]
   refine Finset.prod_congr rfl fun i _=>abs_neg _
 have hc_ne:M_int.charpoly.coeff (N - h)≠0:=by
   intro h0
   rw [h0,Int.cast_zero,abs_zero] at habs_eq
   linarith
 obtain ⟨q,hq⟩:=odd_matrix_charpoly_dvd hN M_int hodd h hh1 hhN
 have hq_ne:q≠0:=by
   intro h0
   rw [h0,mul_zero] at hq
   exact hc_ne hq
 have hq_abs:(1:O) <= |(q:O)| := by
   have h1:(1:ℤ) <= |q| := Int.one_le_abs hq_ne
   exact_mod_cast h1
 have hbound:(2:O)^(h - 1) <= ∏ i ∈ NZ,|μ i| := by
   rw [<- habs_eq,hq]
   push_cast
   rw [abs_mul,abs_of_pos (by positivity:(0:O) < 2^(h - 1))]
   nlinarith [pow_pos (by norm_num:(0:O) < 2) (h - 1)]
 have hdiv : ∏ i ∈ NZ,(|μ i| / 2)=(∏ i ∈ NZ,|μ i|)/(2:O)^h:=by
   rw [Finset.prod_div_distrib,Finset.prod_const]
 rw [hdiv]
 have hpow2:(2:O)^h=2*(2:O)^(h - 1):=by
   conv_lhs=>rw [show h=(h - 1)+1 by omega,pow_succ]
   ring
 rw [hpow2,le_div_iff₀ (by positivity)]
 linarith
lemma quad_form_A_eq {d N:ℕ} (x:Fin N->Fin d->O) (w:Fin N->O) :
   ∑ i:Fin N,∑ j:Fin N,w i*(1+((d:O)+2)*dotProduct (x i) (x j))*w j =
     (∑ i:Fin N,w i)^2 +
       ((d:O)+2)*∑ α : Fin d,(∑ i:Fin N,w i*x i α)^2:=by
 have hterm:∀ i j:Fin N,
     w i*(1+((d:O)+2)*dotProduct (x i) (x j))*w j =
       w i*w j+((d:O)+2)*∑ α : Fin d,(w i*x i α)*(w j*x j α):=by
   intro i j
   simp only [dotProduct,Finset.mul_sum]
   rw [mul_add,add_mul,mul_one,Finset.mul_sum,Finset.sum_mul]
   congr 1
   refine Finset.sum_congr rfl fun α _=>by ring
 simp_rw [hterm,Finset.sum_add_distrib,<- Finset.mul_sum]
 congr 1
 . rw [sq,Finset.sum_mul_sum]
   simp_rw [Finset.mul_sum]
 . congr 1
   trans ∑ i:Fin N,∑ α : Fin d,∑ j:Fin N,(w i*x i α)*(w j*x j α)
   . refine Finset.sum_congr rfl fun i _=>Finset.sum_comm
   . rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun α _ => ?_
     rw [sq,Finset.sum_mul_sum]
lemma quad_form_T_nonneg {N:ℕ} (uu vv:Fin N->O)
   (M:Matrix (Fin N) (Fin N) O)
   (hM:∀ w:Fin N->O,0<=∑ i,∑ j,w i*M i j*w j) :
   ∀ w:Fin N->O,
     0<=∑ i,∑ j,w i*((uu i*uu j+vv i*vv j)*M i j)*w j:=by
 intro w
 have hsplit:∀ i j:Fin N,
     w i*((uu i*uu j+vv i*vv j)*M i j)*w j =
       (w i*uu i)*M i j*(w j*uu j)+(w i*vv i)*M i j*(w j*vv j):=by
   intro i j;ring
 simp_rw [hsplit,Finset.sum_add_distrib]
 exact add_nonneg (hM (fun i=>w i*uu i)) (hM (fun i=>w i*vv i))
lemma qfZAn {d N:ℕ} (x:Fin N->Fin d->O) (uu vv:Fin N->O)
   (n:ℕ) :
   ∀ w:Fin N->O,
     0<=∑ i:Fin N,∑ j:Fin N,
       w i*((uu i*uu j+vv i*vv j)^n*(1+((d:O)+2)*dotProduct (x i) (x j))) *
         w j:=by
 induction n with
 | zero =>
   intro w
   simp only [pow_zero,one_mul]
   rw [quad_form_A_eq]
   have h1:0<=(∑ i:Fin N,w i)^2:=sq_nonneg _
   have h2:0<=((d:O)+2)*∑ α : Fin d,(∑ i:Fin N,w i*x i α)^2 :=
     mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
   linarith
 | succ n ih =>
   intro w
   have h:=quad_form_T_nonneg uu vv
     (Matrix.of fun i j=>(uu i*uu j+vv i*vv j)^n *
       (1+((d:O)+2)*dotProduct (x i) (x j))) ih w
   refine le_trans h (le_of_eq ?_)
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ => ?_
   simp only [Matrix.of_apply,pow_succ']
   ring
lemma qfIe {N:ℕ}
   {M:Matrix (Fin N) (Fin N) O} (hM:M.IsHermitian)
   (b:OrthonormalBasis (Fin N) O (EuclideanSpace O (Fin N)))
   (μ : Fin N->O)
   (hb:∀ j:Fin N,M *ᵥ (b j).ofLp=(μ j) • (b j).ofLp)
   (v:EuclideanSpace O (Fin N)) :
   (∑ i:Fin N,∑ j:Fin N,v.ofLp i*M i j*v.ofLp j) =
     ∑ j:Fin N,μ j*(inner O (b j) v)^2:=by
 have h1:(∑ i:Fin N,∑ j:Fin N,v.ofLp i*M i j*v.ofLp j) =
     inner O v (WithLp.toLp 2 (M *ᵥ v.ofLp)):=by
   rw [EuclideanSpace.inner_eq_star_dotProduct]
   simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.sum_mul]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ => ?_
   have hsym:M j i=M i j:=by
     have:=congrFun (congrFun hM i) j
     simpa [Matrix.conjTranspose_apply] using this
   rw [hsym]
   ring
 rw [h1]
 have hv_exp:v=∑ j:Fin N,inner O (b j) v • b j:=(b.sum_repr' v).symm
 have hMv:WithLp.toLp 2 (M *ᵥ v.ofLp)=∑ j:Fin N,(inner O (b j) v * μ j) • b j:=by
   have h1':v.ofLp=∑ j:Fin N,inner O (b j) v • (b j).ofLp:=by
     conv_lhs=>rw [hv_exp]
     simp
   rw [h1',Matrix.mulVec_sum]
   simp_rw [Matrix.mulVec_smul,hb,smul_smul]
   simp
 rw [hMv,inner_sum]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [inner_smul_right,real_inner_comm]
 ring
lemma trace_sq_eq_sum_sq_eigs {N:ℕ}
   {M:Matrix (Fin N) (Fin N) O} (hM:M.IsHermitian)
   (b:OrthonormalBasis (Fin N) O (EuclideanSpace O (Fin N)))
   (μ : Fin N->O)
   (hb:∀ j:Fin N,M *ᵥ (b j).ofLp=(μ j) • (b j).ofLp) :
   (M*M).trace=∑ j:Fin N,(μ j)^2:=by
 have hM2:(M*M).IsHermitian:=by
   rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,hM.eq]
 have hstep:∀ i:Fin N,(M*M) *ᵥ (b i).ofLp=((μ i)^2) • (b i).ofLp:=by
   intro i
   rw [<- Matrix.mulVec_mulVec,hb i,Matrix.mulVec_smul,hb i,smul_smul,sq]
 let U:Matrix (Fin N) (Fin N) O:=Matrix.of fun r c=>(b c).ofLp r
 have hUUt:U*Uᵀ = 1:=by
   ext i j
   rw [Matrix.mul_apply,Matrix.one_apply]
   simp only [U,Matrix.of_apply,Matrix.transpose_apply]
   have hParseval:=b.sum_inner_mul_inner (EuclideanSpace.single i (1:O))
     (EuclideanSpace.single j (1:O))
   simp only [EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,
     one_mul,conj_trivial] at hParseval
   simpa [PiLp.single_apply,eq_comm,mul_comm] using hParseval
 have hUtU:Uᵀ * U=1:=by
   ext i j
   rw [Matrix.mul_apply,Matrix.one_apply]
   simp only [U,Matrix.of_apply,Matrix.transpose_apply]
   have horth:=b.orthonormal.1
   have hinner:inner O (b i) (b j)=if i=j then (1:O) else 0:=by
     by_cases hij:i=j
     . subst hij
       rw [if_pos rfl,real_inner_self_eq_norm_sq,horth i,one_pow]
     . rw [if_neg hij]
       exact b.orthonormal.2 hij
   rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
   simp only [star_trivial,dotProduct] at hinner
   simpa [mul_comm] using hinner
 have hmul:(M*M)*U=U*Matrix.diagonal (fun i=>(μ i)^2):=by
   ext r c
   rw [Matrix.mul_apply,Matrix.mul_diagonal]
   have hrc:=congrFun (hstep c) r
   simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at hrc
   simp only [U,Matrix.of_apply]
   rw [hrc,mul_comm]
 have hfact:M*M=U*Matrix.diagonal (fun i=>(μ i)^2)*Uᵀ := by
   calc M*M=(M*M)*1:=(Matrix.mul_one _).symm
     _=(M*M)*(U*Uᵀ):=by rw [hUUt]
     _=((M*M)*U)*Uᵀ := (Matrix.mul_assoc _ _ _).symm
     _=U*Matrix.diagonal (fun i=>(μ i)^2)*Uᵀ := by rw [hmul]
 rw [hfact,Matrix.trace_mul_cycle,hUtU,Matrix.one_mul,Matrix.trace_diagonal]
set_option maxHeartbeats 800000 in
lemma master_ineq {d:ℕ} (hd:15<=d)
   (X:Finset (Fin d->O)) (hcard:X.card=d*(d+3)/2+2)
   (u v:(Fin d->O)->O)
   (hnorm:∀ x ∈ X,dotProduct x x=1)
   (huv:∀ x ∈ X,u x^2+v x^2=1)
   (hrel:∀ x ∈ X,∀ y ∈ X,y≠x ->
     (1+((d:O)+2)*dotProduct x y)^2*(d:O) =
       (d:O)*(d+3) - 4*((d:O)+2)*(u x*u y+v x*v y))
   (k:ℤ) (hk_odd:Odd k) (m:ℕ) (hm_pos:1<=m)
   (hvalid :
     let N:=d*(d+3)/2+2
     let r:=3*(d+1)
     let D:O:=(d:O)+3
     let c:O:=4*((d:O)+2)/((d:O)*D)
     let s:O:=Real.sqrt D
     let lam:O:=Real.sqrt (D/(1 - c))
     let rho:O:=lam - s*(1+c/2)
     ((lam < (k:O)/\m<=N - r) \/
       ((k:O) < lam/\(m:O)+(N:O)*rho/(lam - (k:O)) < ((N - r:ℕ):O)+1)) /\
     (|(k:O) - lam| + (N:O)*rho/(m:O))/2<=1) :
   let N:=d*(d+3)/2+2
   let r:=3*(d+1)
   let D:O:=(d:O)+3
   let c:O:=4*((d:O)+2)/((d:O)*D)
   let s:O:=Real.sqrt D
   let lam:O:=Real.sqrt (D/(1 - c))
   let rho:O:=lam - s*(1+c/2)
   let f:O:=(|(k:O) - lam| + (N:O)*rho/(m:O))/2
   1<=4*(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r*f^(2*m):=by
 dsimp only at hvalid ⊢
 set N:=d*(d+3)/2+2
 set r:=3*(d+1)
 set D:O:=(d:O)+3
 set c:O:=4*((d:O)+2)/((d:O)*D)
 set s:O:=Real.sqrt D
 set lam:O:=Real.sqrt (D/(1 - c))
 set rho:O:=lam - s*(1+c/2)
 set f:O:=(|(k:O) - lam| + (N:O)*rho/(m:O))/2
 have hd_pos:(0:O) < (d:O):=by positivity
 have hD_pos:0 < D:=by positivity
 have hs_pos:0 < s:=Real.sqrt_pos.mpr hD_pos
 have hs_sq:s^2=D:=Real.sq_sqrt (le_of_lt hD_pos)
 have hden_pos:(0:O) < (d:O)^2 - (d:O) - 8:=by
   have hd15:(15:O)<=(d:O):=by exact_mod_cast hd
   nlinarith
 have h1mc_eq:1 - c=((d:O)^2 - (d:O) - 8)/((d:O)*D):=by
   dsimp only [c,D]
   field_simp
   ring
 have h1mc_pos:0 < 1 - c:=by
   rw [h1mc_eq]
   exact div_pos hden_pos (mul_pos hd_pos hD_pos)
 have hc_pos:0 < c:=by
   dsimp only [c]
   exact div_pos (by positivity) (mul_pos hd_pos hD_pos)
 have hc_lt1:c < 1:=by linarith
 have hlam_eq:lam=s/Real.sqrt (1 - c):=by
   dsimp only [lam,s]
   exact Real.sqrt_div (le_of_lt hD_pos) (1 - c)
 have hN_ge_r:r < N:=by
   have h2:d*(d+3)>=2*(3*(d+1)):=by
     have:6*d+6<=d*d+3*d:=by nlinarith
     linarith
   omega
 have hN_pos:1<=N:=by omega
 let eX:Fin N ≃ {p // p ∈ X}:=(Fin.castOrderIso hcard.symm).toEquiv.trans X.equivFin.symm
 let x:Fin N->Fin d->O:=fun i=>(eX i).1
 have hx_mem:∀ i,x i ∈ X:=fun i=>(eX i).2
 have hx_inj:Function.Injective x:=Subtype.val_injective.comp eX.injective
 let uu:Fin N->O:=fun i=>u (x i)
 let vv:Fin N->O:=fun i=>v (x i)
 have huv_i:∀ i,uu i^2+vv i^2=1:=fun i=>huv (x i) (hx_mem i)
 let A:Matrix (Fin N) (Fin N) O :=
   Matrix.of fun i j=>1+((d:O)+2)*dotProduct (x i) (x j)
 let Z:Matrix (Fin N) (Fin N) O :=
   Matrix.of fun i j=>uu i*uu j+vv i*vv j
 have hA_symm:∀ i j,A i j=A j i:=fun i j=>by
   simp [A,dotProduct_comm]
 have hA_diag:∀ i,A i i=D:=fun i=>by
   simp only [A,Matrix.of_apply,hnorm (x i) (hx_mem i),mul_one,D]
   ring
 have hZ_diag:∀ i,Z i i=1:=fun i=>by
   simp only [Z,Matrix.of_apply]
   have:=huv_i i
   linarith
 have hZ_abs:∀ i j,|Z i j| <= 1:=fun i j=>by
   have h1:=huv_i i
   have h2:=huv_i j
   have hsq:(Z i j)^2<=1:=by
     have hid:(uu i*uu j+vv i*vv j)^2+(uu i*vv j - vv i*uu j)^2 =
         (uu i^2+vv i^2)*(uu j^2+vv j^2):=by ring
     have hnn:0<=(uu i*vv j - vv i*uu j)^2:=sq_nonneg _
     simp only [Z,Matrix.of_apply]
     nlinarith
   exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
 have hcZ_lt1:∀ i j,|c*Z i j| < 1:=fun i j=>by
   rw [abs_mul,abs_of_pos hc_pos]
   calc c * |Z i j| <= c*1:=mul_le_mul_of_nonneg_left (hZ_abs i j) (le_of_lt hc_pos)
     _ < 1:=by linarith
 have h1mcZ_pos:∀ i j,0 < 1 - c*Z i j:=fun i j=>by
   have:=abs_lt.mp (hcZ_lt1 i j)
   linarith
 have hA_sq_off:∀ i j,i≠j->A i j^2=D*(1 - c*Z i j):=fun i j hij=>by
   have hne:x j≠x i:=fun h=>hij (hx_inj h.symm)
   have hEq:=hrel (x i) (hx_mem i) (x j) (hx_mem j) hne
   have hA_eq:A i j=1+((d:O)+2)*dotProduct (x i) (x j):=rfl
   have hZ_eq:Z i j=uu i*uu j+vv i*vv j:=rfl
   rw [hA_eq,hZ_eq]
   have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
   have hD_ne:D≠0:=ne_of_gt hD_pos
   dsimp only [c,D] at hEq ⊢
   apply mul_right_cancel₀ hd_ne
   calc (1+((d:O)+2)*dotProduct (x i) (x j))^2*(d:O)
       = (d:O)*((d:O)+3) - 4*((d:O)+2)*(uu i*uu j+vv i*vv j):=hEq
     _=((d:O)+3)*(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)) *
           (uu i*uu j+vv i*vv j))*(d:O):=by
         field_simp
 let S_int:Matrix (Fin N) (Fin N) ℤ :=
   Matrix.of fun i j=>if i=j then 0 else if A i j < 0 then -1 else 1
 let S:Matrix (Fin N) (Fin N) O:=S_int.map (Int.cast:ℤ->O)
 have hS_symm:∀ i j,S i j=S j i:=fun i j=>by
   simp only [S,S_int,Matrix.map_apply,Matrix.of_apply,eq_comm (a:=i),hA_symm i j]
 have hEntry:∀ i j,(S+lam • (1:Matrix (Fin N) (Fin N) O)) i j =
     (A i j/s)*(Real.sqrt (1 - c*Z i j))⁻¹ := fun i j=>by
   by_cases hij:i=j
   . subst hij
     simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
       S,S_int,Matrix.map_apply,Matrix.of_apply,ite_true,Int.cast_zero,zero_add,
       hA_diag,hZ_diag,mul_one,hlam_eq]
     rw [div_eq_mul_inv,div_eq_mul_inv]
     have:D*s⁻¹ = s:=by
       rw [<- hs_sq,sq,mul_assoc,mul_inv_cancel₀ (ne_of_gt hs_pos),mul_one]
     rw [this]
   . simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hij,smul_eq_mul,
       mul_zero,add_zero,S,S_int,Matrix.map_apply,Matrix.of_apply,if_neg hij]
     have hsq:A i j^2=(s*Real.sqrt (1 - c*Z i j))^2:=by
       rw [mul_pow,hs_sq,Real.sq_sqrt (le_of_lt (h1mcZ_pos i j)),hA_sq_off i j hij]
     have hpos_r:0 < s*Real.sqrt (1 - c*Z i j) :=
       mul_pos hs_pos (Real.sqrt_pos.mpr (h1mcZ_pos i j))
     have habs : |A i j| = s*Real.sqrt (1 - c*Z i j):=by
       rw [<- Real.sqrt_sq_eq_abs,hsq,Real.sqrt_sq (le_of_lt hpos_r)]
     split_ifs with hlt
     . have hneg:A i j = -(s*Real.sqrt (1 - c*Z i j)):=by
         rw [abs_of_neg hlt] at habs;linarith
       rw [hneg]
       have hs_ne:s≠0:=ne_of_gt hs_pos
       have hr_ne:Real.sqrt (1 - c*Z i j)≠0 :=
         ne_of_gt (Real.sqrt_pos.mpr (h1mcZ_pos i j))
       push_cast
       field_simp
     . have hgt:0 < A i j:=by
         have hne:A i j≠0:=by
           intro h0
           rw [h0,zero_pow two_ne_zero] at hsq
           linarith [sq_pos_of_pos hpos_r]
         exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
       have hpos_A:A i j=s*Real.sqrt (1 - c*Z i j):=by
         rw [abs_of_pos hgt] at habs;exact habs
       rw [hpos_A]
       have hs_ne:s≠0:=ne_of_gt hs_pos
       have hr_ne:Real.sqrt (1 - c*Z i j)≠0 :=
         ne_of_gt (Real.sqrt_pos.mpr (h1mcZ_pos i j))
       push_cast
       field_simp
 let TA:Matrix (Fin N) (Fin N) O:=Matrix.of fun i j=>Z i j*A i j
 let Q:Matrix (Fin N) (Fin N) O:=(1/s) • A+(c/(2*s)) • TA
 let R:Matrix (Fin N) (Fin N) O:=S+lam • (1:Matrix (Fin N) (Fin N) O) - Q
 have hQ_psd:∀ w:Fin N->O,0<=∑ i,∑ j,w i*Q i j*w j:=by
   intro w
   have hsplit:∀ i j,w i*Q i j*w j =
       (1/s)*(w i*A i j*w j)+(c/(2*s))*(w i*TA i j*w j):=by
     intro i j
     simp only [Q,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     ring
   simp_rw [hsplit,Finset.sum_add_distrib,<- Finset.mul_sum]
   have hA_nn:0<=∑ i,∑ j,w i*A i j*w j:=by
     simpa [A] using qfZAn x uu vv 0 w
   have hTA_nn:0<=∑ i,∑ j,w i*TA i j*w j:=by
     simpa [TA,Z,A] using qfZAn x uu vv 1 w
   exact add_nonneg (mul_nonneg (by positivity) hA_nn) (mul_nonneg (by positivity) hTA_nn)
 have hR_hasSum:∀ i j,
     HasSum (fun n:ℕ =>
       (bnC (n+2)*c^(n+2)/s)*(Z i j^(n+2)*A i j)) (R i j):=by
   intro i j
   have hs1:=(hasSum_inv_sqrt_one_sub (hcZ_lt1 i j)).mul_left (A i j/s)
   rw [<- hEntry i j] at hs1
   have hs2:HasSum (fun n:ℕ=>(A i j/s)*(bnC (n+2)*(c*Z i j)^(n+2)))
       ((S+lam • 1) i j - ∑ t ∈ Finset.range 2,(A i j/s)*(bnC t*(c*Z i j)^t)) :=
     (hasSum_nat_add_iff' 2).mpr hs1
   have hfirst2:∑ t ∈ Finset.range 2,(A i j/s)*(bnC t*(c*Z i j)^t)=Q i j:=by
     simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
       binomCoeff_zero,binomCoeff_one,Q,TA,Matrix.add_apply,Matrix.smul_apply,
       Matrix.of_apply,smul_eq_mul]
     ring
   rw [hfirst2] at hs2
   refine hs2.congr_fun fun n => ?_
   rw [mul_pow]
   ring
 have hR_psd:∀ w:Fin N->O,0<=∑ i,∑ j,w i*R i j*w j:=by
   intro w
   have hsum_ij:∀ i j,
       HasSum (fun n:ℕ =>
         (bnC (n+2)*c^(n+2)/s)*(w i*(Z i j^(n+2)*A i j)*w j))
         (w i*R i j*w j):=by
     intro i j
     have h1:=((hR_hasSum i j).mul_left (w i)).mul_right (w j)
     refine h1.congr_fun fun n=>by ring
   have htot:HasSum (fun n:ℕ =>
       (bnC (n+2)*c^(n+2)/s) *
         ∑ i:Fin N,∑ j:Fin N,w i*(Z i j^(n+2)*A i j)*w j)
       (∑ i:Fin N,∑ j:Fin N,w i*R i j*w j):=by
     have h2:=hasSum_sum (s:=Finset.univ) fun i _ =>
       hasSum_sum (s:=Finset.univ) fun j _=>hsum_ij i j
     refine h2.congr_fun fun n => ?_
     simp_rw [<- Finset.mul_sum]
   refine htot.nonneg fun n => ?_
   refine mul_nonneg ?_ ?_
   . have:=binomCoeff_pos (n+2)
     positivity
   . simpa [Z,A] using qfZAn x uu vv (n+2) w
 have hR_herm:R.IsHermitian:=by
   ext i j
   simp only [Matrix.conjTranspose_apply,star_trivial,R,Q,TA,Matrix.sub_apply,
     Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply,smul_eq_mul]
   rw [hS_symm j i,hA_symm j i]
   have hZ_symm:Z j i=Z i j:=by simp [Z];ring
   rw [hZ_symm]
   by_cases hij:i=j <;> simp [hij,Ne.symm]
 have hR_diag:∀ i,R i i=rho:=by
   intro i
   simp only [R,Q,TA,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
     Matrix.one_apply_eq,Matrix.of_apply,smul_eq_mul,mul_one,S,S_int,Matrix.map_apply,
     ite_true,Int.cast_zero,zero_add,hA_diag,hZ_diag,one_mul,rho]
   have hDs:D/s=s:=by
     rw [<- hs_sq,sq,mul_div_cancel_right₀ _ (ne_of_gt hs_pos)]
   have:1/s*D+c/(2*s)*D=s*(1+c/2):=by
     calc 1/s*D+c/(2*s)*D=(D/s)*(1+c/2):=by ring
       _=s*(1+c/2):=by rw [hDs]
   linarith
 have hR_trace:R.trace=(N:O)*rho:=by
   rw [Matrix.trace]
   simp [Matrix.diag,hR_diag]
 have hrho_nn:0<=rho:=by
   let i0:Fin N:=⟨0,by omega⟩
   let e0:Fin N->O:=Pi.single i0 1
   have h0:=hR_psd e0
   have heval:(∑ i:Fin N,∑ j:Fin N,e0 i*R i j*e0 j)=R i0 i0:=by
     rw [Finset.sum_eq_single i0]
     . rw [Finset.sum_eq_single i0]
       . simp [e0]
       . intro j _ hj
         have h1:e0 j=0:=Pi.single_eq_of_ne hj 1
         rw [h1,mul_zero]
       . intro h;exact absurd (Finset.mem_univ _) h
     . intro i _ hi
       refine Finset.sum_eq_zero fun j _ => ?_
       have h1:e0 i=0:=Pi.single_eq_of_ne hi 1
       rw [h1,zero_mul,zero_mul]
     . intro h;exact absurd (Finset.mem_univ _) h
   rw [heval,hR_diag] at h0
   exact h0
 let M_int:Matrix (Fin N) (Fin N) ℤ:=S_int+Matrix.diagonal (fun _:Fin N=>k)
 let M:Matrix (Fin N) (Fin N) O:=S+Matrix.diagonal (fun _:Fin N=>(k:O))
 have hM_eq:M=M_int.map (Int.cast:ℤ->O):=by
   ext i j
   simp only [M,M_int,S,Matrix.map_apply,Matrix.add_apply,Matrix.diagonal_apply,Int.cast_add]
   by_cases hij:i=j
   . subst hij;simp
   . simp [hij]
 have hM_odd:∀ i j,Odd (M_int i j):=by
   intro i j
   simp only [M_int,S_int,Matrix.add_apply,Matrix.diagonal_apply,Matrix.of_apply]
   by_cases hij:i=j
   . subst hij
     simpa only [ite_true,zero_add] using hk_odd
   . simp only [if_neg hij,add_zero]
     split_ifs
     . exact ⟨-1,by norm_num⟩
     . exact ⟨0,by norm_num⟩
 have hM_herm:M.IsHermitian:=by
   ext i j
   simp only [Matrix.conjTranspose_apply,star_trivial,M,Matrix.add_apply,
     Matrix.diagonal_apply,hS_symm j i]
   by_cases hij:i=j <;> simp [hij,Ne.symm]
 let eCard:Fin (Fintype.card (Fin N)) ≃ Fin N :=
   Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
 let eFin:Fin (Fintype.card (Fin N)) ≃ Fin N:=finCongr (Fintype.card_fin N)
 let μ : Fin N->O:=fun i=>hM_herm.eigenvalues₀ (eFin.symm i)
 let b:OrthonormalBasis (Fin N) O (EuclideanSpace O (Fin N)) :=
   hM_herm.eigenvectorBasis.reindex (eCard.symm.trans eFin)
 have hμ_anti:Antitone μ := fun i j hij =>
   hM_herm.eigenvalues₀_antitone (show (eFin.symm i:ℕ)<=(eFin.symm j:ℕ) from hij)
 have hb_eig:∀ j:Fin N,M *ᵥ (b j).ofLp=(μ j) • (b j).ofLp:=by
   intro j
   have h1:=hM_herm.mulVec_eigenvectorBasis (eCard (eFin.symm j))
   have h2:(b j)=hM_herm.eigenvectorBasis (eCard (eFin.symm j)):=by
     simp [b,OrthonormalBasis.reindex_apply]
   have h3:hM_herm.eigenvalues (eCard (eFin.symm j)) = μ j:=by
     simp [Matrix.IsHermitian.eigenvalues,eCard,μ]
   rw [h2,h1,h3]
 have hM_char:M.charpoly = ∏ i:Fin N,(Polynomial.X - Polynomial.C (μ i)):=by
   rw [hM_herm.charpoly_eq]
   refine Fintype.prod_equiv (eCard.symm.trans eFin) _ _ fun i => ?_
   simp [Matrix.IsHermitian.eigenvalues,eCard,μ]
 have hM_decomp:M=Q+R+((k:O) - lam) • (1:Matrix (Fin N) (Fin N) O):=by
   ext i j
   simp only [M,R,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply,
     Matrix.one_apply,smul_eq_mul]
   by_cases hij:i=j <;> simp [hij]
 have hμ_lb:∀ j:Fin N,(k:O) - lam <= μ j:=by
   intro j
   have hquad:=qfIe hM_herm b μ hb_eig (b j)
   have hnorm_bj:inner O (b j) (b j)=1:=by
     rw [real_inner_self_eq_norm_sq,b.orthonormal.1 j,one_pow]
   have hlhs:(∑ a:Fin N,∑ c_:Fin N,(b j).ofLp a*M a c_*(b j).ofLp c_) = μ j:=by
     rw [hquad,Finset.sum_eq_single j]
     . rw [hnorm_bj,one_pow,mul_one]
     . intro i _ hij
       rw [b.orthonormal.2 hij,zero_pow two_ne_zero,mul_zero]
     . intro h;exact absurd (Finset.mem_univ _) h
   have hdecomp_q :
       (∑ a:Fin N,∑ c_:Fin N,(b j).ofLp a*M a c_*(b j).ofLp c_) =
         (∑ a,∑ c_,(b j).ofLp a*Q a c_*(b j).ofLp c_) +
         (∑ a,∑ c_,(b j).ofLp a*R a c_*(b j).ofLp c_) +
         ((k:O) - lam):=by
     have hterm:∀ a c_:Fin N,
         (b j).ofLp a*M a c_*(b j).ofLp c_ =
           (b j).ofLp a*Q a c_*(b j).ofLp c_ +
           (b j).ofLp a*R a c_*(b j).ofLp c_ +
           ((k:O) - lam)*((b j).ofLp a*(1:Matrix (Fin N) (Fin N) O) a c_*(b j).ofLp c_):=by
       intro a c_
       rw [hM_decomp]
       simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
       ring
     simp_rw [hterm,Finset.sum_add_distrib,<- Finset.mul_sum]
     congr 1
     have h1:(∑ a:Fin N,∑ c_:Fin N,
         (b j).ofLp a*(1:Matrix (Fin N) (Fin N) O) a c_*(b j).ofLp c_)=1:=by
       have h2:∀ a:Fin N,(∑ c_:Fin N,
           (b j).ofLp a*(1:Matrix (Fin N) (Fin N) O) a c_*(b j).ofLp c_) =
           (b j).ofLp a*(b j).ofLp a:=by
         intro a
         rw [Finset.sum_eq_single a]
         . simp
         . intro c_ _ hca;simp [Matrix.one_apply_ne (Ne.symm hca)]
         . intro h;exact absurd (Finset.mem_univ _) h
       simp_rw [h2]
       rw [EuclideanSpace.inner_eq_star_dotProduct] at hnorm_bj
       simpa [dotProduct] using hnorm_bj
     rw [h1,mul_one]
   have hqQ:=hQ_psd (b j).ofLp
   have hqR:=hR_psd (b j).ofLp
   linarith
 let L:EuclideanSpace O (Fin N) →ₗ[O] (Fin 3 × Option (Fin d)->O) :=
   { toFun:=fun w p =>
       match p.1.val,p.2 with
       | 0,none=>∑ i:Fin N,w.ofLp i
       | 0,some α => ∑ i:Fin N,w.ofLp i*x i α
       | 1,none=>∑ i:Fin N,w.ofLp i*uu i
       | 1,some α => ∑ i:Fin N,w.ofLp i*uu i*x i α
       | _,none=>∑ i:Fin N,w.ofLp i*vv i
       | _,some α => ∑ i:Fin N,w.ofLp i*vv i*x i α
     map_add':=fun w1 w2=>by
       ext ⟨⟨idx,hidx⟩,opt⟩
       cases opt with
       | none =>
         match idx with
         | 0=>simp [Finset.sum_add_distrib]
         | 1=>simp [add_mul,Finset.sum_add_distrib]
         | _+2=>simp [add_mul,Finset.sum_add_distrib]
       | some α =>
         match idx with
         | 0=>simp [add_mul,Finset.sum_add_distrib]
         | 1=>simp [add_mul,Finset.sum_add_distrib]
         | _+2=>simp [add_mul,Finset.sum_add_distrib]
     map_smul':=fun a w=>by
       ext ⟨⟨idx,hidx⟩,opt⟩
       cases opt with
       | none =>
         match idx with
         | 0=>simp [Finset.mul_sum]
         | 1=>simp [mul_assoc,Finset.mul_sum]
         | _+2=>simp [mul_assoc,Finset.mul_sum]
       | some α =>
         match idx with
         | 0=>simp [mul_assoc,Finset.mul_sum]
         | 1=>simp [mul_assoc,Finset.mul_sum]
         | _+2=>simp [mul_assoc,Finset.mul_sum] }
 let K:Submodule O (EuclideanSpace O (Fin N)):=LinearMap.ker L
 have hK_dim:N - r<=Module.finrank O K:=by
   have hrn:=LinearMap.finrank_range_add_finrank_ker L
   have hdom:Module.finrank O (EuclideanSpace O (Fin N))=N:=by simp
   have hcod:Module.finrank O (LinearMap.range L)<=r:=by
     calc Module.finrank O (LinearMap.range L)
         <= Module.finrank O (Fin 3 × Option (Fin d)->O):=Submodule.finrank_le _
       _=Fintype.card (Fin 3 × Option (Fin d)):=Module.finrank_pi O
       _=3*(d+1):=by simp [Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
   dsimp only [K]
   omega
 have hK_Q_zero:∀ w ∈ K,∑ i:Fin N,∑ j:Fin N,w.ofLp i*Q i j*w.ofLp j=0:=by
   intro w hw
   have hLw:L w=0:=LinearMap.mem_ker.mp hw
   have h0n:∑ i:Fin N,w.ofLp i=0:=by simpa [L] using congrFun hLw (⟨0,by omega⟩,none)
   have h0s:∀ α,∑ i:Fin N,w.ofLp i*x i α = 0:=fun α => by
     simpa [L] using congrFun hLw (⟨0,by omega⟩,some α)
   have h1n:∑ i:Fin N,w.ofLp i*uu i=0:=by
     simpa [L] using congrFun hLw (⟨1,by omega⟩,none)
   have h1s:∀ α,∑ i:Fin N,w.ofLp i*uu i*x i α = 0:=fun α => by
     simpa [L] using congrFun hLw (⟨1,by omega⟩,some α)
   have h2n:∑ i:Fin N,w.ofLp i*vv i=0:=by
     simpa [L] using congrFun hLw (⟨2,by omega⟩,none)
   have h2s:∀ α,∑ i:Fin N,w.ofLp i*vv i*x i α = 0:=fun α => by
     simpa [L] using congrFun hLw (⟨2,by omega⟩,some α)
   have hAw:∑ i:Fin N,∑ j:Fin N,w.ofLp i*A i j*w.ofLp j=0:=by
     simpa [A,h0n,h0s] using quad_form_A_eq x w.ofLp
   have hTAw:∑ i:Fin N,∑ j:Fin N,w.ofLp i*TA i j*w.ofLp j=0:=by
     have hsp:∀ i j:Fin N,w.ofLp i*TA i j*w.ofLp j =
         (w.ofLp i*uu i)*A i j*(w.ofLp j*uu j) +
         (w.ofLp i*vv i)*A i j*(w.ofLp j*vv j):=fun i j=>by
       simp only [TA,Z,Matrix.of_apply];ring
     simp_rw [hsp,Finset.sum_add_distrib]
     have h1:∑ i:Fin N,∑ j:Fin N,(w.ofLp i*uu i)*A i j*(w.ofLp j*uu j)=0:=by
       simpa [A,h1n,h1s] using quad_form_A_eq x (fun i=>w.ofLp i*uu i)
     have h2:∑ i:Fin N,∑ j:Fin N,(w.ofLp i*vv i)*A i j*(w.ofLp j*vv j)=0:=by
       simpa [A,h2n,h2s] using quad_form_A_eq x (fun i=>w.ofLp i*vv i)
     linarith
   have hspQ:∀ i j,w.ofLp i*Q i j*w.ofLp j =
       (1/s)*(w.ofLp i*A i j*w.ofLp j)+(c/(2*s))*(w.ofLp i*TA i j*w.ofLp j):=by
     intro i j
     simp only [Q,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
   simp_rw [hspQ,Finset.sum_add_distrib,<- Finset.mul_sum]
   rw [hAw,hTAw]
   ring
 let bK:OrthonormalBasis (Fin (Module.finrank O K)) O K:=stdOrthonormalBasis O K
 let vK:Fin (N - r)->EuclideanSpace O (Fin N):=fun t=>(bK (Fin.castLE hK_dim t)).1
 have hvK_orth:Orthonormal O vK:=by
   refine ⟨fun t => ?_,fun t1 t2 hne => ?_⟩
   . exact bK.orthonormal.1 (Fin.castLE hK_dim t)
   . have hne':Fin.castLE hK_dim t1≠Fin.castLE hK_dim t2:=fun h =>
       hne (Fin.castLE_injective hK_dim h)
     exact bK.orthonormal.2 hne'
 have hvK_mem:∀ t,vK t ∈ K:=fun t=>(bK (Fin.castLE hK_dim t)).2
 let cj:Fin N->O:=fun j=>∑ t:Fin (N - r),(inner O (b j) (vK t))^2
 have hcj_nn:∀ j,0<=cj j:=fun j=>Finset.sum_nonneg fun _ _=>sq_nonneg _
 have hcj_le1:∀ j,cj j<=1:=by
   intro j
   have hbessel:=hvK_orth.sum_inner_products_le (s:=Finset.univ) (b j)
   have hnorm1 : ‖b j‖ ^ 2=1:=by rw [b.orthonormal.1 j,one_pow]
   rw [hnorm1] at hbessel
   refine le_trans (le_of_eq ?_) hbessel
   refine Finset.sum_congr rfl fun t _ => ?_
   rw [Real.norm_eq_abs,sq_abs,real_inner_comm]
 have hcj_sum:∑ j:Fin N,cj j=((N - r:ℕ):O):=by
   dsimp only [cj]
   rw [Finset.sum_comm]
   have h1:∀ t:Fin (N - r),∑ j:Fin N,(inner O (b j) (vK t))^2=1:=by
     intro t
     have hp:=b.sum_sq_inner_right (vK t)
     rw [hvK_orth.1 t,one_pow] at hp
     exact hp
   simp_rw [h1]
   simp
 set Bot:Finset (Fin N):=Finset.univ.filter fun j=>r<=j.val
 set Top:Finset (Fin N):=Finset.univ.filter fun j=>j.val < r
 have hBot_card:Bot.card=N - r:=by
   have h1:Bot.card=(Finset.univ:Finset (Fin (N - r))).card:=by
     refine Finset.card_bij (fun j hj=>(⟨j.val - r,by
         have:=(Finset.mem_filter.mp hj).2;omega⟩:Fin (N - r))) ?_ ?_ ?_
     . intro _ _;exact Finset.mem_univ _
     . intro a ha b hb hab
       have ha':r<=a.val:=(Finset.mem_filter.mp ha).2
       have hb':r<=b.val:=(Finset.mem_filter.mp hb).2
       have hval:a.val - r=b.val - r:=congrArg Fin.val hab
       exact Fin.ext (by omega)
     . intro t _
       refine ⟨⟨r+t.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only;omega⟩,?_⟩
       exact Fin.ext (by dsimp only;omega)
   simpa [Fintype.card_fin] using h1
 have hTop_card:Top.card=r:=by
   have h1:Top.card=(Finset.univ:Finset (Fin r)).card:=by
     refine Finset.card_bij (fun j hj=>(⟨j.val,(Finset.mem_filter.mp hj).2⟩:Fin r)) ?_ ?_ ?_
     . intro _ _;exact Finset.mem_univ _
     . intro a _ b _ hab
       exact Fin.ext (congrArg (Fin.val:Fin r->ℕ) hab)
     . intro t _
       refine ⟨⟨t.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.isLt⟩,?_⟩
       exact Fin.ext rfl
   simpa [Fintype.card_fin] using h1
 have hKyFan:∑ j ∈ Bot,μ j<=∑ j:Fin N,cj j * μ j:=by
   let jr:Fin N:=⟨r,hN_ge_r⟩
   have hpart:∑ j:Fin N,cj j * μ j=(∑ j ∈ Top,cj j * μ j)+(∑ j ∈ Bot,cj j * μ j):=by
     have hnot:Finset.univ.filter (fun j:Fin N=>¬j.val < r)=Bot:=by
       ext j;simp [Bot,not_lt]
     rw [<- hnot,Finset.sum_filter_add_sum_filter_not]
   have hpart_c:∑ j:Fin N,cj j=(∑ j ∈ Top,cj j)+(∑ j ∈ Bot,cj j):=by
     have hnot:Finset.univ.filter (fun j:Fin N=>¬j.val < r)=Bot:=by
       ext j;simp [Bot,not_lt]
     rw [<- hnot,Finset.sum_filter_add_sum_filter_not]
   have hTop_ge:(∑ j ∈ Top,cj j) * μ jr<=∑ j ∈ Top,cj j * μ j:=by
     rw [Finset.sum_mul]
     refine Finset.sum_le_sum fun j hj => ?_
     have hle:j<=jr:=le_of_lt (Finset.mem_filter.mp hj).2
     exact mul_le_mul_of_nonneg_left (hμ_anti hle) (hcj_nn j)
   have hBot_le:∑ j ∈ Bot,(1 - cj j) * μ j<=(∑ j ∈ Bot,(1 - cj j)) * μ jr:=by
     rw [Finset.sum_mul]
     refine Finset.sum_le_sum fun j hj => ?_
     have hge:jr<=j:=(Finset.mem_filter.mp hj).2
     exact mul_le_mul_of_nonneg_left (hμ_anti hge) (sub_nonneg.mpr (hcj_le1 j))
   have hdiff:∑ j ∈ Bot,(1 - cj j)=∑ j ∈ Top,cj j:=by
     rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hBot_card]
     linarith [hcj_sum,hpart_c]
   have hbot_sub:∑ j ∈ Bot,μ j - ∑ j ∈ Bot,cj j * μ j=∑ j ∈ Bot,(1 - cj j) * μ j:=by
     rw [<- Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun j _=>by ring
   rw [hdiff] at hBot_le
   linarith
 have hsum_cj_ub:∑ j:Fin N,cj j * μ j<=((N - r:ℕ):O)*((k:O) - lam)+(N:O)*rho:=by
   have h1:∑ j:Fin N,cj j * μ j =
       ∑ t:Fin (N - r),∑ i:Fin N,∑ j:Fin N,(vK t).ofLp i*M i j*(vK t).ofLp j:=by
     dsimp only [cj]
     simp_rw [Finset.sum_mul]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun t _ => ?_
     rw [qfIe hM_herm b μ hb_eig (vK t)]
     refine Finset.sum_congr rfl fun j _=>by ring
   have h2:∀ t:Fin (N - r),
       (∑ i:Fin N,∑ j:Fin N,(vK t).ofLp i*M i j*(vK t).ofLp j) =
         ((k:O) - lam)+∑ i:Fin N,∑ j:Fin N,(vK t).ofLp i*R i j*(vK t).ofLp j:=by
     intro t
     have hterm:∀ i j:Fin N,(vK t).ofLp i*M i j*(vK t).ofLp j =
         (vK t).ofLp i*Q i j*(vK t).ofLp j +
         (vK t).ofLp i*R i j*(vK t).ofLp j +
         ((k:O) - lam)*((vK t).ofLp i*(1:Matrix (Fin N) (Fin N) O) i j*(vK t).ofLp j):=by
       intro i j
       rw [hM_decomp]
       simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
       ring
     simp_rw [hterm,Finset.sum_add_distrib,<- Finset.mul_sum]
     rw [hK_Q_zero (vK t) (hvK_mem t),zero_add]
     have hnorm_t:(∑ i:Fin N,∑ j:Fin N,
         (vK t).ofLp i*(1:Matrix (Fin N) (Fin N) O) i j*(vK t).ofLp j)=1:=by
       have h3:∀ i:Fin N,(∑ j:Fin N,
           (vK t).ofLp i*(1:Matrix (Fin N) (Fin N) O) i j*(vK t).ofLp j) =
           (vK t).ofLp i*(vK t).ofLp i:=by
         intro i
         rw [Finset.sum_eq_single i]
         . simp
         . intro j _ hji;simp [Matrix.one_apply_ne (Ne.symm hji)]
         . intro h;exact absurd (Finset.mem_univ _) h
       simp_rw [h3]
       have hi1:inner O (vK t) (vK t)=1:=by
         rw [real_inner_self_eq_norm_sq,hvK_orth.1 t,one_pow]
       rw [EuclideanSpace.inner_eq_star_dotProduct] at hi1
       simpa [dotProduct] using hi1
     rw [hnorm_t,mul_one,add_comm]
   rw [h1]
   simp_rw [h2,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
     nsmul_eq_mul]
   have hR_sum_le :
       (∑ t:Fin (N - r),∑ i:Fin N,∑ j:Fin N,(vK t).ofLp i*R i j*(vK t).ofLp j) <=
         (N:O)*rho:=by
     let bR:=hR_herm.eigenvectorBasis
     let μR:=hR_herm.eigenvalues
     have hμR_nn:∀ i:Fin N,0 <= μR i:=by
       intro i
       have hq:=qfIe hR_herm bR μR hR_herm.mulVec_eigenvectorBasis (bR i)
       have h1':(∑ a:Fin N,∑ c_:Fin N,(bR i).ofLp a*R a c_*(bR i).ofLp c_) = μR i:=by
         rw [hq,Finset.sum_eq_single i]
         . rw [real_inner_self_eq_norm_sq,bR.orthonormal.1 i,one_pow,one_pow,mul_one]
         . intro j _ hji
           rw [bR.orthonormal.2 hji,zero_pow two_ne_zero,mul_zero]
         . intro h;exact absurd (Finset.mem_univ _) h
       rw [<- h1']
       exact hR_psd (bR i).ofLp
     have hrew :
         (∑ t:Fin (N - r),∑ i:Fin N,∑ j:Fin N,(vK t).ofLp i*R i j*(vK t).ofLp j) =
           ∑ i:Fin N,μR i*∑ t:Fin (N - r),(inner O (bR i) (vK t))^2:=by
       simp_rw [qfIe hR_herm bR μR hR_herm.mulVec_eigenvectorBasis]
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Finset.mul_sum]
     rw [hrew,<- hR_trace,hR_herm.trace_eq_sum_eigenvalues]
     refine Finset.sum_le_sum fun i _ => ?_
     have hbessel:=hvK_orth.sum_inner_products_le (s:=Finset.univ) (bR i)
     have hnorm1 : ‖bR i‖ ^ 2=1:=by rw [bR.orthonormal.1 i,one_pow]
     rw [hnorm1] at hbessel
     have hle1:∑ t:Fin (N - r),(inner O (bR i) (vK t))^2<=1:=by
       refine le_trans (le_of_eq ?_) hbessel
       refine Finset.sum_congr rfl fun t _ => ?_
       rw [Real.norm_eq_abs,sq_abs,real_inner_comm]
     simpa using mul_le_mul_of_nonneg_left hle1 (hμR_nn i)
   linarith
 let ej:Fin N->O:=fun j => μ j - ((k:O) - lam)
 have hej_nn:∀ j,0<=ej j:=fun j=>sub_nonneg.mpr (hμ_lb j)
 have hej_sum:∑ j ∈ Bot,ej j<=(N:O)*rho:=by
   have hsub:∑ j ∈ Bot,ej j=(∑ j ∈ Bot,μ j) - ((N - r:ℕ):O)*((k:O) - lam):=by
     dsimp only [ej]
     rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hBot_card]
   linarith [hKyFan,hsum_cj_ub]
 set NZ:Finset (Fin N):=Finset.univ.filter fun j => μ j≠0
 set NZ_bot:Finset (Fin N):=Bot.filter fun j => μ j≠0
 set NZ_top:Finset (Fin N):=Top.filter fun j => μ j≠0
 have hNZ_disj:Disjoint NZ_bot NZ_top:=by
   rw [Finset.disjoint_left]
   intro j hj1 hj2
   have h1:r<=j.val:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2
   have h2:j.val < r:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
   omega
 have hNZ_union:NZ_bot ∪ NZ_top=NZ:=by
   ext j
   simp only [NZ_bot,NZ_top,NZ,Bot,Top,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
     true_and]
   constructor
   . rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
   . intro h
     by_cases hj:r<=j.val
     . exact Or.inl ⟨hj,h⟩
     . exact Or.inr ⟨not_le.mp hj,h⟩
 have hm_le_sbot:m<=NZ_bot.card:=by
   rcases hvalid.1 with ⟨hkl,hmnr⟩ | ⟨hkl,hmbound⟩
   . have hNZ_eq:NZ_bot=Bot:=by
       ext j
       simp only [NZ_bot,Finset.mem_filter,and_iff_left_iff_imp]
       intro _
       have:=hμ_lb j
       linarith
     rw [hNZ_eq,hBot_card]
     exact hmnr
   . set Z_bot:=Bot.filter fun j => μ j=0
     have hcard_sum:Z_bot.card+NZ_bot.card=N - r:=by
       have:=Finset.card_filter_add_card_filter_not (s:=Bot) (p:=fun j => μ j=0)
       simpa [Z_bot,NZ_bot,hBot_card] using this
     have hZ_eq:(Z_bot.card:O)*(lam - (k:O))=∑ j ∈ Z_bot,ej j:=by
       have h1:∀ j ∈ Z_bot,ej j=lam - (k:O):=by
         intro j hj
         have h0 : μ j=0:=(Finset.mem_filter.mp hj).2
         simp [ej,h0]
       rw [Finset.sum_congr rfl h1,Finset.sum_const,nsmul_eq_mul]
     have hZ_le:∑ j ∈ Z_bot,ej j<=∑ j ∈ Bot,ej j :=
       Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _=>hej_nn j
     have hdelta_pos:0 < lam - (k:O):=by linarith
     have hZ_ub:(Z_bot.card:O)<=(N:O)*rho/(lam - (k:O)):=by
       rw [le_div_iff₀ hdelta_pos]
       linarith only [hZ_eq,hZ_le,hej_sum]
     have hcast:(m:O)+(Z_bot.card:O) < ((N - r:ℕ):O)+1:=by
       linarith only [hmbound,hZ_ub]
     have hnat:m+Z_bot.card < (N - r)+1:=by exact_mod_cast hcast
     omega
 have hNZ_nonempty:NZ.Nonempty:=by
   have hsbot_pos:0 < NZ_bot.card:=lt_of_lt_of_le (by omega) hm_le_sbot
   obtain ⟨j,hj⟩:=Finset.card_pos.mp hsbot_pos
   exact ⟨j,hNZ_union ▸ Finset.mem_union_left NZ_top hj⟩
 have hdiv_lb:=odd_hermitian_prod_nonzero_eigs hN_pos M_int hM_odd M hM_eq μ hM_char hNZ_nonempty
 change (1/2:O) <= ∏ j ∈ NZ,(|μ j| / 2) at hdiv_lb
 rw [<- hNZ_union,Finset.prod_union hNZ_disj] at hdiv_lb
 have hbot_ub : ∏ j ∈ NZ_bot,(|μ j| / 2)<=f^m:=by
   have hsbot_ne:NZ_bot.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by omega) hm_le_sbot)
   have hamgm:=prod_le_pow_div_card NZ_bot (fun j => |μ j| / 2) hsbot_ne
     (fun j _=>by positivity)
   have hsum_ub:∑ j ∈ NZ_bot,(|μ j| / 2) <=
       ((NZ_bot.card:O) * |(k:O) - lam| + (N:O)*rho)/2:=by
     have h1:∀ j ∈ NZ_bot,|μ j| / 2<=(|(k:O) - lam| + ej j)/2:=by
       intro j _
       have htri : |μ j| <= |(k:O) - lam| + ej j:=by
         have : μ j=((k:O) - lam)+ej j:=by dsimp only [ej];ring
         calc |μ j| = |((k:O) - lam)+ej j| := by rw [this]
           _ <= |(k:O) - lam| + |ej j| := abs_add_le _ _
           _ = |(k:O) - lam| + ej j:=by rw [abs_of_nonneg (hej_nn j)]
       linarith
     calc ∑ j ∈ NZ_bot,(|μ j| / 2)
         <= ∑ j ∈ NZ_bot,(|(k:O) - lam| + ej j)/2:=Finset.sum_le_sum h1
       _=(∑ j ∈ NZ_bot,(|(k:O) - lam| + ej j))/2:=by rw [Finset.sum_div]
       _=((NZ_bot.card:O) * |(k:O) - lam| + ∑ j ∈ NZ_bot,ej j)/2:=by
           rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
       _<=((NZ_bot.card:O) * |(k:O) - lam| + (N:O)*rho)/2:=by
           have hsub:∑ j ∈ NZ_bot,ej j<=∑ j ∈ Bot,ej j :=
             Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
               fun j _ _=>hej_nn j
           linarith
   have hsbot_pos:(0:O) < (NZ_bot.card:O):=Nat.cast_pos.mpr hsbot_ne.card_pos
   have hm_pos_r:(0:O) < (m:O):=by exact_mod_cast (by omega:0 < m)
   have havg_le_f:(∑ j ∈ NZ_bot,(|μ j| / 2))/(NZ_bot.card:O)<=f:=by
     have h1:(∑ j ∈ NZ_bot,(|μ j| / 2))/(NZ_bot.card:O) <=
         (|(k:O) - lam| + (N:O)*rho/(NZ_bot.card:O))/2:=by
       rw [div_le_iff₀ hsbot_pos]
       have hsbot_ne0:(NZ_bot.card:O)≠0:=ne_of_gt hsbot_pos
       calc ∑ j ∈ NZ_bot,(|μ j| / 2)
           <= ((NZ_bot.card:O) * |(k:O) - lam| + (N:O)*rho)/2:=hsum_ub
         _=(|(k:O) - lam| + (N:O)*rho/(NZ_bot.card:O))/2*(NZ_bot.card:O):=by
             rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hsbot_ne0,mul_comm |(k:O) - lam|]
     have h2:(N:O)*rho/(NZ_bot.card:O)<=(N:O)*rho/(m:O) :=
       div_le_div_of_nonneg_left (mul_nonneg (by positivity) hrho_nn) hm_pos_r
         (by exact_mod_cast hm_le_sbot)
     dsimp only [f]
     linarith only [h1,h2]
   have havg_nn:0<=(∑ j ∈ NZ_bot,(|μ j| / 2))/(NZ_bot.card:O) :=
     div_nonneg (Finset.sum_nonneg fun _ _=>by positivity) (le_of_lt hsbot_pos)
   have hf_nn:0<=f:=le_trans havg_nn havg_le_f
   calc ∏ j ∈ NZ_bot,(|μ j| / 2)
       <= ((∑ j ∈ NZ_bot,(|μ j| / 2))/(NZ_bot.card:O))^NZ_bot.card:=hamgm
     _<=f^NZ_bot.card:=pow_le_pow_left₀ havg_nn havg_le_f _
     _<=f^m:=pow_le_pow_of_le_one hf_nn hvalid.2 hm_le_sbot
 have htrace_M2:(M*M).trace=(N:O)*((N:O) - 1+(k:O)^2):=by
   rw [Matrix.trace]
   have hdiag:∀ i:Fin N,(M*M) i i=(N:O) - 1+(k:O)^2:=by
     intro i
     rw [Matrix.mul_apply]
     have h1:∀ j:Fin N,M i j*M j i=if j=i then (k:O)^2 else 1:=by
       intro j
       rw [<- hM_herm.apply j i,star_trivial]
       by_cases hji:j=i
       . subst hji
         simp [M,S,S_int,sq]
       . have hij:i≠j:=Ne.symm hji
         simp only [if_neg hji,M,S,S_int,Matrix.add_apply,Matrix.diagonal_apply,
           Matrix.map_apply,Matrix.of_apply,add_zero,if_neg hij]
         split_ifs <;> norm_num
     simp_rw [h1]
     rw [<- Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),if_pos rfl]
     have herase:∑ j ∈ Finset.univ.erase i,(if j=i then (k:O)^2 else 1)=(N:O) - 1:=by
       have h2:∀ j ∈ Finset.univ.erase i,(if j=i then (k:O)^2 else 1)=(1:O) :=
         fun j hj=>if_neg (Finset.ne_of_mem_erase hj)
       rw [Finset.sum_congr rfl h2,Finset.sum_const,nsmul_eq_mul,mul_one,
         Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
       rw [Nat.cast_sub hN_pos,Nat.cast_one]
     rw [herase]
     ring
   simp only [Matrix.diag,hdiag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
     nsmul_eq_mul]
 have hsum_sq_eigs:∑ j:Fin N,(μ j)^2=(N:O)*((N:O) - 1+(k:O)^2):=by
   rw [<- trace_sq_eq_sum_sq_eigs hM_herm b μ hb_eig,htrace_M2]
 have htop_sq_ub :
     (∏ j ∈ NZ_top,(|μ j| / 2))^2 <=
       (1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r:=by
   have h1:(∏ j ∈ NZ_top,(|μ j| / 2))^2 = ∏ j ∈ NZ_top,((μ j)^2/4):=by
     rw [<- Finset.prod_pow]
     refine Finset.prod_congr rfl fun j _ => ?_
     rw [div_pow,sq_abs]
     norm_num
   have h2 : ∏ j ∈ NZ_top,((μ j)^2/4) <= ∏ j ∈ NZ_top,(1+(μ j)^2/4) :=
     Finset.prod_le_prod (fun j _=>by positivity) (fun j _=>by linarith)
   have h3 : ∏ j ∈ NZ_top,(1+(μ j)^2/4) <= ∏ j ∈ Top,(1+(μ j)^2/4) :=
     Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
       (fun j _=>by positivity) (fun j _ _=>by linarith [sq_nonneg (μ j)])
   have hTop_ne:Top.Nonempty:=Finset.card_pos.mp (by rw [hTop_card];omega)
   have hamgm:=prod_le_pow_div_card Top (fun j=>1+(μ j)^2/4) hTop_ne
     (fun j _=>by positivity)
   rw [hTop_card] at hamgm
   have havg:(∑ j ∈ Top,(1+(μ j)^2/4))/(r:O) <=
       1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)):=by
     rw [Finset.sum_add_distrib,Finset.sum_const,hTop_card,nsmul_eq_mul,mul_one,
       <- Finset.sum_div]
     have hr_pos:(0:O) < (r:O):=by positivity
     have hsub:∑ j ∈ Top,(μ j)^2<=∑ j:Fin N,(μ j)^2 :=
       Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _=>sq_nonneg _
     rw [hsum_sq_eigs] at hsub
     rw [add_div,div_self (ne_of_gt hr_pos),div_div,mul_comm (4:O) (r:O)]
     have h4r:(0:O) < (r:O)*4:=by positivity
     have:=div_le_div_of_nonneg_right hsub (le_of_lt h4r)
     linarith only [this]
   have havg_nn:0<=(∑ j ∈ Top,(1+(μ j)^2/4))/(r:O) :=
     div_nonneg (Finset.sum_nonneg fun _ _=>by positivity) (by positivity)
   calc (∏ j ∈ NZ_top,(|μ j| / 2))^2
       = ∏ j ∈ NZ_top,((μ j)^2/4):=h1
     _ <= ∏ j ∈ Top,(1+(μ j)^2/4):=le_trans h2 h3
     _<=((∑ j ∈ Top,(1+(μ j)^2/4))/(r:O))^r:=hamgm
     _<=(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r :=
         pow_le_pow_left₀ havg_nn havg r
 have hsq_lb:(1/4:O) <=
     (∏ j ∈ NZ_bot,(|μ j| / 2))^2*(∏ j ∈ NZ_top,(|μ j| / 2))^2:=by
   have h1:=pow_le_pow_left₀ (by norm_num:(0:O)<=1/2) hdiv_lb 2
   rw [mul_pow] at h1
   have hhalf:((1/2:O)^2)=1/4:=by norm_num
   rwa [hhalf] at h1
 have hbot_sq:(∏ j ∈ NZ_bot,(|μ j| / 2))^2<=f^(2*m):=by
   have h1:=pow_le_pow_left₀ (Finset.prod_nonneg fun _ _=>by positivity) hbot_ub 2
   rw [<- pow_mul,mul_comm m 2] at h1
   exact h1
 have hprod_comb :
     (∏ j ∈ NZ_bot,(|μ j| / 2))^2*(∏ j ∈ NZ_top,(|μ j| / 2))^2 <=
       (1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r*f^(2*m):=by
   have hN1:(1:O)<=(N:O):=by exact_mod_cast hN_pos
   have hterm_nn:0<=(N:O)*((N:O) - 1+(k:O)^2) :=
     mul_nonneg (Nat.cast_nonneg N) (add_nonneg (sub_nonneg.mpr hN1) (sq_nonneg _))
   rw [mul_comm]
   exact mul_le_mul htop_sq_ub hbot_sq (sq_nonneg _)
     (pow_nonneg (by positivity) r)
 linarith only [hsq_lb,hprod_comb]
lemma pow48_lt_large (d:ℕ) (hd:180<=d):d^48 < 2^75*3^d:=by
 induction d,hd using Nat.le_induction with
 | base=>norm_num
 | succ k hk ih =>
   have hstep:181^48 < 3*180^48:=by norm_num
   have hlin:(k+1)*180<=k*181:=by omega
   have h1:((k+1)*180)^48<=(k*181)^48:=Nat.pow_le_pow_left hlin 48
   rw [mul_pow,mul_pow] at h1
   have h2:k^48*181^48 < (2^75*3^k)*(3*180^48) :=
     Nat.mul_lt_mul_of_lt_of_lt ih hstep
   have h3:(k+1)^48*180^48 < (2^75*3^(k+1))*180^48:=by
     calc (k+1)^48*180^48<=k^48*181^48:=h1
       _ < (2^75*3^k)*(3*180^48):=h2
       _=(2^75*3^(k+1))*180^48:=by rw [pow_succ];ring
   exact Nat.lt_of_mul_lt_mul_right h3
lemma analytic_nat_ineq (d:ℕ) (hd:180<=d) :
   4*d^(9*(d+1)) < 32^(3*(d+1))*3^(d*d/5):=by
 have h48:=pow48_lt_large d hd
 have h5:(4*d^(9*(d+1)))^5 < (32^(3*(d+1))*3^(d*d/5))^5:=by
   have h1:4^5 < d^3:=by
     have:180^3<=d^3:=Nat.pow_le_pow_left hd 3
     omega
   have h2:(4*d^(9*(d+1)))^5 < d^(45*d+48):=by
     rw [mul_pow,<- pow_mul]
     have he:9*(d+1)*5=45*d+45:=by ring
     rw [he]
     calc 4^5*d^(45*d+45)
         < d^3*d^(45*d+45):=Nat.mul_lt_mul_of_pos_right h1 (by positivity)
       _=d^(45*d+48):=by rw [<- pow_add];congr 1;omega
   have h3:d^(45*d+48)<=d^(48*(d - 1)):=by
     refine Nat.pow_le_pow_right (by omega) ?_
     omega
   have h4:(d^48)^(d - 1) < (2^75*3^d)^(d - 1) :=
     Nat.pow_lt_pow_left h48 (by omega)
   have h5a:2^(75*(d - 1))<=2^(75*(d+1)) :=
     Nat.pow_le_pow_right (by norm_num) (by omega)
   have h5b:3^(d*(d - 1))<=3^(5*(d*d/5)):=by
     refine Nat.pow_le_pow_right (by norm_num) ?_
     have hmod:d*d=5*(d*d/5)+(d*d) % 5:=(Nat.div_add_mod (d*d) 5).symm
     have hlt:(d*d) % 5 < 5:=Nat.mod_lt _ (by norm_num)
     have hmul:d*(d - 1)+d=d*d:=by
       cases d with
       | zero=>omega
       | succ k=>simp [Nat.mul_succ]
     omega
   have h5c:(2^75*3^d)^(d - 1)<=(32^(3*(d+1))*3^(d*d/5))^5:=by
     rw [mul_pow,<- pow_mul,<- pow_mul,mul_pow,<- pow_mul,<- pow_mul]
     have h32:(32:ℕ)^(3*(d+1)*5)=2^(75*(d+1)):=by
       rw [show (32:ℕ)=2^5 by norm_num,<- pow_mul]
       congr 1;ring
     rw [h32,show d*d/5*5=5*(d*d/5) by ring]
     exact Nat.mul_le_mul h5a h5b
   calc (4*d^(9*(d+1)))^5
       < d^(45*d+48):=h2
     _<=d^(48*(d - 1)):=h3
     _=(d^48)^(d - 1):=by rw [<- pow_mul]
     _ < (2^75*3^d)^(d - 1):=h4
     _<=(32^(3*(d+1))*3^(d*d/5))^5:=h5c
 exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5
set_option maxHeartbeats 800000 in
lemma exclude_large_d {d:ℕ} (hd:180<=d) :
   let N:=d*(d+3)/2+2
   let r:=3*(d+1)
   let D:O:=(d:O)+3
   let c:O:=4*((d:O)+2)/((d:O)*D)
   let s:O:=Real.sqrt D
   let lam:O:=Real.sqrt (D/(1 - c))
   let rho:O:=lam - s*(1+c/2)
   ∃ (k:ℤ) (m:ℕ),Odd k/\1<=m /\
     (((lam < (k:O)/\m<=N - r) \/
       ((k:O) < lam/\(m:O)+(N:O)*rho/(lam - (k:O)) < ((N - r:ℕ):O)+1)) /\
      (|(k:O) - lam| + (N:O)*rho/(m:O))/2<=1) /\
     4*(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r *
       ((|(k:O) - lam| + (N:O)*rho/(m:O))/2)^(2*m) < 1:=by
 dsimp only
 set N:=d*(d+3)/2+2
 set r:=3*(d+1)
 set D:O:=(d:O)+3
 set c:O:=4*((d:O)+2)/((d:O)*D)
 set s:O:=Real.sqrt D
 set lam:O:=Real.sqrt (D/(1 - c))
 set rho:O:=lam - s*(1+c/2)
 have hd_r:(180:O)<=(d:O):=by exact_mod_cast hd
 have hd_pos:(0:O) < (d:O):=by linarith
 have hD_pos:0 < D:=by dsimp only [D];linarith
 have hs_pos:0 < s:=Real.sqrt_pos.mpr hD_pos
 have hs_sq:s^2=D:=Real.sq_sqrt (le_of_lt hD_pos)
 have hden_pos:(0:O) < (d:O)^2 - (d:O) - 8:=by nlinarith
 have hden_ne:(d:O)^2 - (d:O) - 8≠0:=ne_of_gt hden_pos
 have h1mc_eq:1 - c=((d:O)^2 - (d:O) - 8)/((d:O)*D):=by
   dsimp only [c,D];field_simp;ring
 have h1mc_pos:0 < 1 - c:=by rw [h1mc_eq];exact div_pos hden_pos (mul_pos hd_pos hD_pos)
 have hc_pos:0 < c:=div_pos (by positivity) (mul_pos hd_pos hD_pos)
 have hc_lt1:c < 1:=by linarith
 have hlam_sq:lam^2=(d:O)*D^2/((d:O)^2 - (d:O) - 8):=by
   dsimp only [lam]
   rw [Real.sq_sqrt (le_of_lt (div_pos hD_pos h1mc_pos)),h1mc_eq]
   field_simp
 have hlam_sq_split:lam^2=(d:O)+7+(24*(d:O)+56)/((d:O)^2 - (d:O) - 8):=by
   rw [hlam_sq]
   dsimp only [D]
   rw [div_eq_iff hden_ne]
   rw [add_mul,div_mul_cancel₀ _ hden_ne]
   ring
 have hlam_pos:0 < lam:=Real.sqrt_pos.mpr (div_pos hD_pos h1mc_pos)
 have hlam_sq_gt:(d:O)+7 < lam^2:=by
   rw [hlam_sq_split]
   have:0 < (24*(d:O)+56)/((d:O)^2 - (d:O) - 8):=div_pos (by linarith) hden_pos
   linarith
 have hlam_sq_lt:lam^2 < (d:O)+8:=by
   rw [hlam_sq_split]
   have:(24*(d:O)+56)/((d:O)^2 - (d:O) - 8) < 1:=by
     rw [div_lt_one hden_pos];nlinarith
   linarith
 have h2N:2*N=d*(d+3)+4:=by
   have heven:2 ∣ d*(d+3):=by
     rcases Nat.even_or_odd d with ⟨t,ht⟩ | ⟨t,ht⟩
     . exact ⟨t*(d+3),by subst ht;ring⟩
     . exact ⟨d*(t+2),by subst ht;ring⟩
   have hdiv:=Nat.mul_div_cancel' heven
   omega
 have h2N_r:2*(N:O)=(d:O)*((d:O)+3)+4:=by exact_mod_cast h2N
 have hN_eq:(N:O)=((d:O)^2+3*(d:O)+4)/2:=by linarith
 set t180:O:=(d:O) - 180
 have ht180:0<=t180:=by dsimp only [t180];linarith
 have hd_t:(d:O)=t180+180:=by dsimp only [t180];ring
 let k:ℤ:=2*Int.floor (lam/2)+1
 let m:ℕ:=d*d/5
 have hk_odd:Odd k:=⟨Int.floor (lam/2),rfl⟩
 have hm_pos:1<=m:=by
   have:180*180/5<=d*d/5:=Nat.div_le_div_right (Nat.mul_le_mul hd hd)
   omega
 have hk_diff : |(k:O) - lam| <= 1:=by
   have hfl1:(Int.floor (lam/2):O)<=lam/2:=Int.floor_le (lam/2)
   have hfl2:lam/2 < (Int.floor (lam/2):O)+1:=Int.lt_floor_add_one (lam/2)
   have hk_cast:(k:O)=2*(Int.floor (lam/2):O)+1:=by
     dsimp only [k];push_cast;ring
   rw [abs_le]
   constructor <;> linarith
 have hk_ne_lam:(k:O)≠lam:=by
   intro h
   have hsq:((k^2:ℤ):O)=lam^2:=by rw [<- h];push_cast;rfl
   have h1:((d+7:ℕ):ℤ) < k^2:=by
     have:((d+7:ℕ):O) < ((k^2:ℤ):O):=by
       rw [hsq];push_cast;exact hlam_sq_gt
     exact_mod_cast this
   have h2:k^2 < ((d+8:ℕ):ℤ):=by
     have:((k^2:ℤ):O) < ((d+8:ℕ):O):=by
       rw [hsq];push_cast;exact hlam_sq_lt
     exact_mod_cast this
   omega
 have hrho_ub:rho<=6*((d:O)+2)^2/((d:O)*s*((d:O)^2 - (d:O) - 8)):=by
   have htail:=inv_sqrt_one_sub_tail_le hc_pos hc_lt1
   have hlam_eq:lam=s*(Real.sqrt (1 - c))⁻¹ := by
     dsimp only [lam,s]
     rw [Real.sqrt_div (le_of_lt hD_pos),div_eq_mul_inv]
   have hrho_eq:rho=s*((Real.sqrt (1 - c))⁻¹ - 1 - c/2):=by
     dsimp only [rho];rw [hlam_eq];ring
   rw [hrho_eq]
   have h1:=mul_le_mul_of_nonneg_left htail (le_of_lt hs_pos)
   refine le_trans h1 (le_of_eq ?_)
   have hs_ne:s≠0:=ne_of_gt hs_pos
   have hD_ne:D≠0:=ne_of_gt hD_pos
   have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
   have hden_ne:(d:O)^2 - (d:O) - 8≠0:=ne_of_gt hden_pos
   rw [h1mc_eq]
   dsimp only [c]
   rw [<- hs_sq]
   field_simp
   ring
 have hNrho_ub:(N:O)*rho<=4*s:=by
   have h1:(N:O)*rho <=
       (N:O)*(6*((d:O)+2)^2)/((d:O)*s*((d:O)^2 - (d:O) - 8)):=by
     rw [mul_div_assoc]
     exact mul_le_mul_of_nonneg_left hrho_ub (by positivity)
   refine le_trans h1 ?_
   rw [div_le_iff₀ (mul_pos (mul_pos hd_pos hs_pos) hden_pos)]
   have hmul:4*s*((d:O)*s*((d:O)^2 - (d:O) - 8)) =
       4*(d:O)*D*((d:O)^2 - (d:O) - 8):=by
     have:s*s=D:=by rw [<- sq,hs_sq]
     linear_combination 4*(d:O)*((d:O)^2 - (d:O) - 8)*this
   rw [hmul]
   dsimp only [D]
   have hp1:0<=t180^4+707*t180^3+187276*t180^2+22026780*t180+970541952:=by
     positivity
   have heq:4*(d:O)*((d:O)+3)*((d:O)^2 - (d:O) - 8) -
       (N:O)*(6*((d:O)+2)^2) =
       t180^4+707*t180^3+187276*t180^2+22026780*t180+970541952:=by
     rw [hN_eq,hd_t];ring
   linarith
 have hm_r_lb:(d:O)^2/5 - 1<=(m:O):=by
   have hmod:5*m+(d*d) % 5=d*d:=Nat.div_add_mod (d*d) 5
   have hlt:(d*d) % 5 < 5:=Nat.mod_lt _ (by norm_num)
   have hcast:5*(m:O)+((d*d) % 5:ℕ)=(d:O)^2:=by
     rw [sq]
     exact_mod_cast hmod
   have hlt_r:(((d*d) % 5:ℕ):O) < 5:=by exact_mod_cast hlt
   linarith
 have hvalid_m :
     (lam < (k:O)/\m<=N - r) \/
       ((k:O) < lam/\(m:O)+(N:O)*rho/(lam - (k:O)) < ((N - r:ℕ):O)+1):=by
   rcases lt_or_gt_of_ne hk_ne_lam with hkl | hkl
   . right
     refine ⟨hkl,?_⟩
     have hk_nonneg:0<=(k:O):=by
       have:0<=Int.floor (lam/2):=Int.floor_nonneg.mpr (by linarith)
       have hk_cast:(k:O)=2*(Int.floor (lam/2):O)+1:=by
         dsimp only [k];push_cast;ring
       have:(0:O)<=(Int.floor (lam/2):O):=by exact_mod_cast this
       linarith
     have hk_sq_le:(k:O)^2<=(d:O)+7:=by
       have hsq_lt:(k:O)^2 < (d:O)+8:=by
         have:(k:O)^2 < lam^2:=sq_lt_sq' (by linarith) hkl
         linarith
       have hsq_int:k^2 < ((d+8:ℕ):ℤ):=by
         have:((k^2:ℤ):O) < ((d+8:ℕ):O):=by push_cast;exact hsq_lt
         exact_mod_cast this
       have hle_int:k^2<=((d+7:ℕ):ℤ):=by omega
       have:((k^2:ℤ):O)<=((d+7:ℕ):O):=by exact_mod_cast hle_int
       simpa using this
     have hdiff_sq:(24*(d:O)+56)/((d:O)^2 - (d:O) - 8)<=lam^2 - (k:O)^2:=by
       linarith [hlam_sq_split,hk_sq_le]
     have hlam_lt_sqrt:lam < Real.sqrt ((d:O)+8):=by
       rw [<- Real.sqrt_sq (le_of_lt hlam_pos)]
       exact Real.sqrt_lt_sqrt (sq_nonneg _) hlam_sq_lt
     have hsum_lt:lam+(k:O) < 2*Real.sqrt ((d:O)+8):=by linarith
     have hdelta_pos:0 < lam - (k:O):=by linarith
     have hdelta_lb :
         (24*(d:O)+56)/(2*Real.sqrt ((d:O)+8)*((d:O)^2 - (d:O) - 8)) <=
           lam - (k:O):=by
       rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) hden_pos)]
       have h1:(lam - (k:O))*(lam+(k:O))=lam^2 - (k:O)^2:=by ring
       have h2:(24*(d:O)+56)<=(lam^2 - (k:O)^2)*((d:O)^2 - (d:O) - 8):=by
         rwa [div_le_iff₀ hden_pos] at hdiff_sq
       nlinarith [mul_lt_mul_of_pos_left hsum_lt hdelta_pos]
     have hratio_sqrt:Real.sqrt ((d:O)+8)<=(102/100:O)*s:=by
       rw [<- Real.sqrt_sq (by positivity:0<=(102/100:O)*s)]
       refine Real.sqrt_le_sqrt ?_
       rw [mul_pow,hs_sq]
       dsimp only [D]
       nlinarith
     have hdiv_ub:(N:O)*rho/(lam - (k:O)) <=
         (102/100:O)*(N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56)):=by
       have hnum_le:(N:O)*rho <=
           (N:O)*(6*((d:O)+2)^2/((d:O)*s*((d:O)^2 - (d:O) - 8))) :=
         mul_le_mul_of_nonneg_left hrho_ub (by positivity)
       have hden_lb_pos :
           0 < (24*(d:O)+56)/(2*Real.sqrt ((d:O)+8)*((d:O)^2 - (d:O) - 8)) :=
         div_pos (by linarith) (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) hden_pos)
       have hstep1:(N:O)*rho/(lam - (k:O)) <=
           ((N:O)*(6*((d:O)+2)^2/((d:O)*s*((d:O)^2 - (d:O) - 8)))) /
           ((24*(d:O)+56)/(2*Real.sqrt ((d:O)+8)*((d:O)^2 - (d:O) - 8))) :=
         div_le_div₀ (by positivity) hnum_le hden_lb_pos hdelta_lb
       refine le_trans hstep1 ?_
       have hsimp :
           ((N:O)*(6*((d:O)+2)^2/((d:O)*s*((d:O)^2 - (d:O) - 8)))) /
           ((24*(d:O)+56)/(2*Real.sqrt ((d:O)+8)*((d:O)^2 - (d:O) - 8))) =
           (Real.sqrt ((d:O)+8)/s) *
             ((N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56))):=by
         have hs_ne:s≠0:=ne_of_gt hs_pos
         have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
         have h24_ne:24*(d:O)+56≠0:=by positivity
         rw [div_div_eq_mul_div,<- mul_div_assoc,div_mul_eq_mul_div,div_div,div_mul_div_comm]
         rw [div_eq_div_iff
           (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne hs_ne) hden_ne) h24_ne)
           (mul_ne_zero hs_ne (mul_ne_zero hd_ne h24_ne))]
         ring
       rw [hsimp]
       have hquot_le:Real.sqrt ((d:O)+8)/s<=102/100:=by
         rw [div_le_iff₀ hs_pos];exact hratio_sqrt
       have hfac_nn:0<=(N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56)):=by
         positivity
       calc (Real.sqrt ((d:O)+8)/s) *
             ((N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56)))
           <= (102/100:O) *
             ((N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56))) :=
             mul_le_mul_of_nonneg_right hquot_le hfac_nn
         _=(102/100:O)*(N:O)*(12*((d:O)+2)^2) /
               ((d:O)*(24*(d:O)+56)):=by ring
     have hNr_cast:((N - r:ℕ):O)=(N:O) - (r:O):=by
       have hrN:r<=N:=by
         dsimp only [r]
         nlinarith only [h2N,hd]
       exact Nat.cast_sub hrN
     have hm_ub_r:(m:O)<=(d:O)^2/5:=by
       have h1:5*m<=d*d:=Nat.mul_div_le (d*d) 5
       have h2:5*(m:O)<=(d:O)^2:=by
         rw [sq]
         exact_mod_cast h1
       linarith
     rw [hNr_cast]
     have hgoal_div :
         (102/100:O)*(N:O)*(12*((d:O)+2)^2)/((d:O)*(24*(d:O)+56)) <=
           (N:O) - (r:O) - (d:O)^2/5:=by
       rw [div_le_iff₀ (mul_pos hd_pos (by linarith))]
       have hr_cast:(r:O)=3*((d:O)+1):=by dsimp only [r];push_cast;ring
       have hp2:0<=108*t180^4+71556*t180^3+17622000*t180^2 +
           1908078064*t180+76441753728:=by positivity
       have heq:100*(((N:O) - (r:O) - (d:O)^2/5)*((d:O)*(24*(d:O)+56)) -
           (102/100:O)*(N:O)*(12*((d:O)+2)^2)) =
           108*t180^4+71556*t180^3+17622000*t180^2 +
             1908078064*t180+76441753728:=by
         rw [hN_eq,hr_cast,hd_t];ring
       linarith
     linarith
   . left
     refine ⟨hkl,?_⟩
     have h1:5*m<=d*d:=Nat.mul_div_le (d*d) 5
     refine Nat.le_sub_of_add_le ?_
     dsimp only [r]
     nlinarith only [h1,h2N,hd]
 have hf_le:(|(k:O) - lam| + (N:O)*rho/(m:O))/2<=5/9:=by
   have h4s_le:4*s<=(1/9:O)*(m:O):=by
     have hm_lb2:(d:O)^2/6<=(m:O):=by nlinarith [hm_r_lb]
     have hsq:(4*s)^2<=((1/9:O)*((d:O)^2/6))^2:=by
       rw [mul_pow,hs_sq]
       dsimp only [D]
       have hp4:0<=t180^4+720*t180^3+194400*t180^2 +
           23281344*t180+1041221952:=by positivity
       have heq:2916*(((1/9:O)*((d:O)^2/6))^2 - 4^2*((d:O)+3)) =
           t180^4+720*t180^3+194400*t180^2+23281344*t180+1041221952:=by
         rw [hd_t];ring
       linarith
     have h1:4*s<=(1/9:O)*((d:O)^2/6) :=
       le_of_sq_le_sq hsq (by positivity)
     linarith
   have hdiv_le:(N:O)*rho/(m:O)<=1/9:=by
     have hm_pos_r:(0:O) < (m:O):=by exact_mod_cast (by omega:0 < m)
     rw [div_le_iff₀ hm_pos_r]
     linarith [hNrho_ub,h4s_le]
   linarith [hk_diff,hdiv_le]
 have hbr_le:1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O))<=(d:O)^3/32:=by
   have hk_sq_ub:(k:O)^2<=2*(d:O)+18:=by
     have hk_le:(k:O)<=lam+1:=by linarith [(abs_le.mp hk_diff).2]
     have hk_ge : -lam - 1<=(k:O):=by linarith [(abs_le.mp hk_diff).1,hlam_pos]
     have hsq1:(k:O)^2<=(lam+1)^2:=by nlinarith
     nlinarith [hlam_sq_lt]
   have hr_pos:(0:O) < (r:O):=by positivity
   have h4r_pos:(0:O) < 4*(r:O):=by positivity
   have h1:(N:O)*((N:O) - 1+(k:O)^2)<=(N:O)*((N:O) - 1+(2*(d:O)+18)) :=
     mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   have h2:1+(N:O)*((N:O) - 1+(2*(d:O)+18))/(4*(r:O))<=(d:O)^3/32:=by
     rw [<- le_sub_iff_add_le',div_le_iff₀ h4r_pos]
     have hr_cast:(r:O)=3*((d:O)+1):=by dsimp only [r];push_cast;ring
     have hp3:0<=4*t180^4+2812*t180^3+740376*t180^2 +
         86519440*t180+3785859200:=by positivity
     have heq:32*(((d:O)^3/32 - 1)*(4*(r:O)) -
         (N:O)*((N:O) - 1+(2*(d:O)+18))) =
         4*t180^4+2812*t180^3+740376*t180^2 +
           86519440*t180+3785859200:=by
       rw [hN_eq,hr_cast,hd_t];ring
     linarith
   have h3:(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)) <=
       (N:O)*((N:O) - 1+(2*(d:O)+18))/(4*(r:O)) :=
     div_le_div_of_nonneg_right h1 (le_of_lt h4r_pos)
   linarith
 refine ⟨k,m,hk_odd,hm_pos,⟨hvalid_m,by linarith⟩,?_⟩
 set f:=(|(k:O) - lam| + (N:O)*rho/(m:O))/2
 have hrho_nn:0<=rho:=by
   have hsq:(1+c/2)^2*(1 - c)<=1:=by
     nlinarith [sq_nonneg c,mul_nonneg (sq_nonneg c) (le_of_lt hc_pos)]
   have hpos1:0 < Real.sqrt (1 - c):=Real.sqrt_pos.mpr h1mc_pos
   have hinv:1+c/2<=(Real.sqrt (1 - c))⁻¹ := by
     rw [le_inv_comm₀ (by linarith) hpos1]
     have hsq2:1 - c<=((1+c/2)⁻¹)^2:=by
       rw [inv_pow,<- one_div,le_div_iff₀ (by positivity)]
       linarith
     have:=Real.sqrt_le_sqrt hsq2
     rwa [Real.sqrt_sq (by positivity)] at this
   have hlam_eq:lam=s*(Real.sqrt (1 - c))⁻¹ := by
     dsimp only [lam,s]
     rw [Real.sqrt_div (le_of_lt hD_pos),div_eq_mul_inv]
   dsimp only [rho]
   rw [hlam_eq]
   nlinarith only [hs_pos,hinv]
 have hf_nn:0<=f:=by dsimp only [f];positivity
 have hf_sq:f^2<=1/3:=by nlinarith only [hf_nn,hf_le]
 have hf_pow:f^(2*m)<=(1/3:O)^m:=by
   rw [pow_mul]
   exact pow_le_pow_left₀ (sq_nonneg _) hf_sq m
 have hbr_nn:0<=1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)):=by
   have hN1:(1:O)<=(N:O):=by exact_mod_cast (by omega:1<=N)
   have hterm_nn:0<=(N:O)*((N:O) - 1+(k:O)^2) :=
     mul_nonneg (Nat.cast_nonneg N) (add_nonneg (sub_nonneg.mpr hN1) (sq_nonneg _))
   positivity
 have hbr_pow:(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r <=
     ((d:O)^3/32)^r:=pow_le_pow_left₀ hbr_nn hbr_le r
 have hnat_r:(4:O)*(d:O)^(9*(d+1)) < (32:O)^r*(3:O)^m:=by
   have:=analytic_nat_ineq d hd
   exact_mod_cast this
 calc 4*(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r*f^(2*m)
     <= 4*((d:O)^3/32)^r*(1/3:O)^m:=by
       have h1:4*(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r <=
           4*((d:O)^3/32)^r:=by linarith only [hbr_pow]
       exact mul_le_mul h1 hf_pow (pow_nonneg hf_nn _) (by positivity)
   _=(4*(d:O)^(9*(d+1)))/((32:O)^r*(3:O)^m):=by
       rw [div_pow,one_div,inv_pow,<- pow_mul]
       have hr3:3*r=9*(d+1):=by dsimp only [r];ring
       rw [hr3]
       ring
   _ < 1:=by
       rw [div_lt_one (by positivity)]
       exact hnat_r
def isqrtLoop (n:ℕ):ℕ->ℕ->ℕ
 | 0,x=>x
 | fuel+1,x =>
   if x == 0 then 0
   else
     let y:=(x+n/x)/2
     if y < x then isqrtLoop n fuel y else x
def isqrtFast (n:ℕ):ℕ :=
 if n == 0 then 0 else isqrtLoop n 40 (n/2+1)
def ilog2Loop (n lo hi:ℕ):ℕ->ℕ
 | 0=>lo
 | fuel+1 =>
   if lo+1>=hi then lo
   else
     let mid:=(lo+hi)/2
     if (1 <<< mid)<=n then ilog2Loop n mid hi fuel
     else ilog2Loop n lo mid fuel
def ilog2Fast (n:ℕ):ℕ :=
 ilog2Loop n 0 1200 12
def powFast:ℕ->ℕ->ℕ
 | 0,x=>x
 | k+1,x =>
   let y:=powFast k x
   y*y
lemma powFast_eq (kPow x:ℕ):powFast kPow x=x^(2^kPow):=by
 induction kPow with
 | zero=>simp [powFast]
 | succ k ih =>
   simp only [powFast,ih,pow_succ,pow_mul]
   ring
def checkBody (d kPow fd S N r D rhoNum k dHi m:ℕ):Bool :=
 let A:=1 <<< kPow
 if m == 0 then false
 else
   let fNum:=dHi*m*d*D+N*rhoNum
   let fDen:=2*S*m*d*D
   let fn:=(fNum*fd+fDen - 1)/fDen
   if fd<=fn then false
   else
     let fnA:=powFast kPow fn
     let fdA:=powFast kPow fd
     let q:=ilog2Fast (fdA/fnA)
     let brNum:=4*r+N*(N - 1+k*k)
     let brDen:=4*r
     let bInt:=(brNum+brDen - 1)/brDen
     let bA:=powFast kPow bInt
     let p:=ilog2Fast bA+1
     decide (fNum*fd<=fn*fDen) &&
     decide (brNum<=bInt*brDen) &&
     decide ((1 <<< q)*fnA<=fdA) &&
     decide (bA<=(1 <<< p)) &&
     decide (2*A+r*p < 2*m*q)
def checkK (d kPow fd S N r D lamLo lamHi rhoNum k:ℕ):Bool :=
 if k % 2 != 1 then false
 else if lamHi<=k*S then
   checkBody d kPow fd S N r D rhoNum k (k*S - lamLo) (N - r)
 else if k*S < lamLo then
   let dLo:=lamLo - k*S
   let zUb:=(N*rhoNum)/(d*D*dLo)
   if N - r<=zUb then false
   else checkBody d kPow fd S N r D rhoNum k (lamHi - k*S) (N - r - zUb)
 else false
def checkDim (d kPow fd S:ℕ):Bool :=
 let N:=d*(d+3)/2+2
 let r:=3*(d+1)
 let D:=d+3
 let denLam:=d*d - d - 8
 if denLam == 0||S == 0||fd == 0||N<=r then false
 else
   let sLo:=isqrtFast (D*S*S)
   let lamLo:=isqrtFast (d*D*D*S*S/denLam)
   let lamHi:=lamLo+1
   let lhsRho:=sLo*(d*D+2*(d+2))
   let rhsRho:=lamHi*d*D
   if rhsRho<=lhsRho then false
   else
     let rhoNum:=rhsRho - lhsRho
     let k0:=lamLo/S
     let k1:=if k0 % 2 == 0 then k0 - 1 else k0
     let k2:=k1+2
     decide (sLo*sLo<=D*S*S) &&
     decide (lamLo*lamLo*denLam<=d*D*D*S*S) &&
     decide (d*D*D*S*S < lamHi*lamHi*denLam) &&
     (checkK d kPow fd S N r D lamLo lamHi rhoNum k1 ||
      checkK d kPow fd S N r D lamLo lamHi rhoNum k2)
lemma cert_power_ineq {r m A p q:ℕ} {br f fn fd bInt:O}
   (_hA:1<=A) (hbr_nn:0<=br) (hf_nn:0<=f)
   (hfd_pos:0 < fd) (_hfn_nn:0<=fn) (_hbInt_nn:0<=bInt)
   (hbr_le:br<=bInt) (hf_le:f<=fn/fd)
   (hbA:bInt^A<=(2:O)^p)
   (hfA:(2:O)^q*fn^A<=fd^A)
   (hexp:2*A+r*p < 2*m*q) :
   4*br^r*f^(2*m) < 1:=by
 have h1:br^A<=(2:O)^p:=le_trans (pow_le_pow_left₀ hbr_nn hbr_le A) hbA
 have h2:f^A<=((2:O)^q)⁻¹ := by
   have hfA1:f^A<=(fn/fd)^A:=pow_le_pow_left₀ hf_nn hf_le A
   have hfdA:0 < fd^A:=pow_pos hfd_pos A
   have h2q:(0:O) < (2:O)^q:=by positivity
   have hfA2:(fn/fd)^A<=((2:O)^q)⁻¹ := by
     rw [div_pow,div_le_iff₀ hfdA]
     calc fn^A=((2:O)^q)⁻¹ * ((2:O)^q*fn^A):=by
           rw [<- mul_assoc,inv_mul_cancel₀ (ne_of_gt h2q),one_mul]
       _<=((2:O)^q)⁻¹ * fd^A:=mul_le_mul_of_nonneg_left hfA (inv_nonneg.mpr (le_of_lt h2q))
   exact le_trans hfA1 hfA2
 have hpow_lt:(4*br^r*f^(2*m))^A < 1:=by
   have hA_eq:(4*br^r*f^(2*m))^A =
       (2:O)^(2*A)*(br^A)^r*(f^A)^(2*m):=by
     rw [mul_pow,mul_pow,<- pow_mul,<- pow_mul,<- pow_mul,mul_comm r A,mul_comm (2*m) A,
       pow_mul,pow_mul,show (4:O)=(2:O)^2 by norm_num,<- pow_mul]
   rw [hA_eq]
   have hbr_p:(br^A)^r<=((2:O)^p)^r:=pow_le_pow_left₀ (pow_nonneg hbr_nn A) h1 r
   have hf_p:(f^A)^(2*m)<=(((2:O)^q)⁻¹)^(2*m) :=
     pow_le_pow_left₀ (pow_nonneg hf_nn A) h2 (2*m)
   have hmul:(2:O)^(2*A)*(br^A)^r*(f^A)^(2*m) <=
       (2:O)^(2*A)*((2:O)^p)^r*(((2:O)^q)⁻¹)^(2*m):=by
     have ha:(2:O)^(2*A)*(br^A)^r<=(2:O)^(2*A)*((2:O)^p)^r :=
       mul_le_mul_of_nonneg_left hbr_p (by positivity)
     exact mul_le_mul ha hf_p (pow_nonneg (pow_nonneg hf_nn A) _) (by positivity)
   refine lt_of_le_of_lt hmul ?_
   rw [<- pow_mul,inv_pow,<- pow_mul,<- pow_add,<- div_eq_mul_inv,
     div_lt_one (by positivity),mul_comm p r,mul_comm q (2*m)]
   exact pow_lt_pow_right₀ (by norm_num:(1:O) < 2) hexp
 by_contra hge
 push Not at hge
 have:(1:O)<=(4*br^r*f^(2*m))^A:=one_le_pow₀ hge
 linarith
lemma shiftLeft_one_eq (n:ℕ):(1 <<< n)=2^n:=by
 rw [Nat.shiftLeft_eq,one_mul]
lemma checkBody_sound {d kPow fd S N r D rhoNum k dHi m:ℕ}
   (hd:1<=d) (hN:1<=N) (hr:1<=r) (hD:D=d+3) (hS:0 < S) (hfd:0 < fd)
   {lam rho:O} (hrho_nn:0<=rho)
   (hdHi : |(k:O) - lam| <= (dHi:O)/(S:O))
   (hrho_ub:rho<=(rhoNum:O)/((S:O)*(d:O)*(D:O)))
   (hchk:checkBody d kPow fd S N r D rhoNum k dHi m=true) :
   1<=m /\
   (|(k:O) - lam| + (N:O)*rho/(m:O))/2<=1 /\
   4*(1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O)))^r *
     ((|(k:O) - lam| + (N:O)*rho/(m:O))/2)^(2*m) < 1:=by
 unfold checkBody at hchk
 dsimp only at hchk
 by_cases hm0:(m == 0)=true
 . rw [if_pos hm0] at hchk;exact absurd hchk (by decide)
 . rw [if_neg hm0] at hchk
   set fn:=((dHi*m*d*D+N*rhoNum)*fd+(2*S*m*d*D) - 1)/(2*S*m*d*D)
   by_cases hfn_ge:fd<=fn
   . rw [if_pos hfn_ge] at hchk;exact absurd hchk (by decide)
   . rw [if_neg hfn_ge] at hchk
     have hm_pos:1<=m:=by
       have:m≠0:=by simpa using hm0
       omega
     have hfn_lt:fn < fd:=Nat.lt_of_not_le hfn_ge
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hchk
     rcases hchk with ⟨⟨⟨⟨hf_nat,hbr_nat⟩,hq_nat⟩,hp_nat⟩,hexp⟩
     set bInt:=(4*r+N*(N - 1+k*k)+4*r - 1)/(4*r)
     set A:=1 <<< kPow
     set q:=ilog2Fast (powFast kPow fd/powFast kPow fn)
     set p:=ilog2Fast (powFast kPow bInt)+1
     have hA_eq:A=2^kPow:=shiftLeft_one_eq kPow
     have hA_pos:1<=A:=by rw [hA_eq];exact Nat.one_le_pow kPow 2 (by norm_num)
     have hS_pos:(0:O) < (S:O):=Nat.cast_pos.mpr hS
     have hd_pos:(0:O) < (d:O):=by exact_mod_cast (by omega:0 < d)
     have hD_pos:(0:O) < (D:O):=by exact_mod_cast (by omega:0 < D)
     have hm_pos_r:(0:O) < (m:O):=Nat.cast_pos.mpr (by omega)
     have hfd_pos:(0:O) < (fd:O):=Nat.cast_pos.mpr hfd
     have hr_pos:(0:O) < (r:O):=Nat.cast_pos.mpr (by omega)
     set f:O:=(|(k:O) - lam| + (N:O)*rho/(m:O))/2
     have hf_le_rat:f<=(fn:O)/(fd:O):=by
       have hf_den_pos:(0:O) < 2*(S:O)*(m:O)*(d:O)*(D:O):=by positivity
       have hf_step1:f<=((dHi:O)*(m:O)*(d:O)*(D:O)+(N:O)*(rhoNum:O)) /
           (2*(S:O)*(m:O)*(d:O)*(D:O)):=by
         have h1:(N:O)*rho/(m:O) <=
             (N:O)*((rhoNum:O)/((S:O)*(d:O)*(D:O)))/(m:O) :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_ub (by positivity)) (le_of_lt hm_pos_r)
         have h2:((dHi:O)/(S:O)+(N:O)*((rhoNum:O)/((S:O)*(d:O)*(D:O)))/(m:O))/2 =
             ((dHi:O)*(m:O)*(d:O)*(D:O)+(N:O)*(rhoNum:O)) /
               (2*(S:O)*(m:O)*(d:O)*(D:O)):=by
           field_simp
         dsimp only [f]
         linarith
       have hf_step2 :
           ((dHi:O)*(m:O)*(d:O)*(D:O)+(N:O)*(rhoNum:O)) /
             (2*(S:O)*(m:O)*(d:O)*(D:O))<=(fn:O)/(fd:O):=by
         rw [div_le_div_iff₀ hf_den_pos hfd_pos]
         have hcast:(((dHi*m*d*D+N*rhoNum)*fd:ℕ):O) <=
             ((fn*(2*S*m*d*D):ℕ):O):=by exact_mod_cast hf_nat
         push_cast at hcast
         linarith
       exact le_trans hf_step1 hf_step2
     have hf_le1:f<=1:=by
       have hfn_le:(fn:O)<=(fd:O):=by exact_mod_cast (le_of_lt hfn_lt)
       have:(fn:O)/(fd:O)<=1:=(div_le_one hfd_pos).mpr hfn_le
       exact le_trans hf_le_rat this
     set br:O:=1+(N:O)*((N:O) - 1+(k:O)^2)/(4*(r:O))
     have hbr_le:br<=(bInt:O):=by
       have h4r:(0:O) < 4*(r:O):=by positivity
       have hbr_eq:br=(4*(r:O)+(N:O)*((N:O) - 1+(k:O)^2))/(4*(r:O)):=by
         dsimp only [br];field_simp
       rw [hbr_eq,div_le_iff₀ h4r]
       have hcast:((4*r+N*(N - 1+k*k):ℕ):O)<=((bInt*(4*r):ℕ):O):=by
         exact_mod_cast hbr_nat
       have hNsub:((N - 1:ℕ):O)=(N:O) - 1:=by
         rw [Nat.cast_sub hN,Nat.cast_one]
       push_cast at hcast
       rw [hNsub] at hcast
       linarith
     have hbA:(bInt:O)^A<=(2:O)^p:=by
       rw [powFast_eq,shiftLeft_one_eq] at hp_nat
       rw [hA_eq]
       exact_mod_cast hp_nat
     have hfA:(2:O)^q*(fn:O)^A<=(fd:O)^A:=by
       rw [powFast_eq,powFast_eq,shiftLeft_one_eq] at hq_nat
       rw [hA_eq]
       exact_mod_cast hq_nat
     have hbr_nn:0<=br:=by
       have hN1:(1:O)<=(N:O):=by exact_mod_cast hN
       have:0<=(N:O)*((N:O) - 1+(k:O)^2):=mul_nonneg (by positivity) (by nlinarith)
       dsimp only [br]
       positivity
     have hf_nn:0<=f:=by dsimp only [f];positivity
     exact ⟨hm_pos,hf_le1,cert_power_ineq hA_pos hbr_nn hf_nn hfd_pos (by positivity)
       (by positivity) hbr_le hf_le_rat hbA hfA hexp⟩
lemma checkK_sound {d kPow fd S lamLo lamHi rhoNum k:ℕ}
   (hd:15<=d) (hS:0 < S) (hfd:0 < fd)
   (hlam_lo:(lamLo:O)/(S:O) <=
     Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))))
   (hlam_hi :
     Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))) <
       (lamHi:O)/(S:O))
   (hrho_ub :
     Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))) -
       Real.sqrt ((d:O)+3)*(1+4*((d:O)+2)/((d:O)*((d:O)+3))/2) <=
     (rhoNum:O)/((S:O)*(d:O)*((d:O)+3)))
   (hchk:checkK d kPow fd S (d*(d+3)/2+2) (3*(d+1)) (d+3)
     lamLo lamHi rhoNum k=true) :
   let N:=d*(d+3)/2+2
   let r:=3*(d+1)
   let D:O:=(d:O)+3
   let c:O:=4*((d:O)+2)/((d:O)*D)
   let s:O:=Real.sqrt D
   let lam:O:=Real.sqrt (D/(1 - c))
   let rho:O:=lam - s*(1+c/2)
   ∃ (kZ:ℤ) (m:ℕ),Odd kZ/\1<=m /\
     (((lam < (kZ:O)/\m<=N - r) \/
       ((kZ:O) < lam/\(m:O)+(N:O)*rho/(lam - (kZ:O)) < ((N - r:ℕ):O)+1)) /\
      (|(kZ:O) - lam| + (N:O)*rho/(m:O))/2<=1) /\
     4*(1+(N:O)*((N:O) - 1+(kZ:O)^2)/(4*(r:O)))^r *
       ((|(kZ:O) - lam| + (N:O)*rho/(m:O))/2)^(2*m) < 1:=by
 dsimp only
 set N:=d*(d+3)/2+2
 set r:=3*(d+1)
 set D:O:=(d:O)+3
 set c:O:=4*((d:O)+2)/((d:O)*D)
 set s:O:=Real.sqrt D
 set lam:O:=Real.sqrt (D/(1 - c))
 set rho:O:=lam - s*(1+c/2)
 have hS_pos:(0:O) < (S:O):=Nat.cast_pos.mpr hS
 have hd_pos:(0:O) < (d:O):=by positivity
 have hD_pos:0 < D:=by dsimp only [D];linarith
 have hden_pos:(0:O) < (d:O)^2 - (d:O) - 8:=by
   have hd15:(15:O)<=(d:O):=by exact_mod_cast hd
   nlinarith
 have h1mc_eq:1 - c=((d:O)^2 - (d:O) - 8)/((d:O)*D):=by
   dsimp only [c,D];field_simp;ring
 have h1mc_pos:0 < 1 - c:=by rw [h1mc_eq];exact div_pos hden_pos (mul_pos hd_pos hD_pos)
 have hc_pos:0 < c:=div_pos (by positivity) (mul_pos hd_pos hD_pos)
 have hrho_nn:0<=rho:=by
   have hsq:(1+c/2)^2*(1 - c)<=1:=by
     nlinarith [sq_nonneg c,mul_nonneg (sq_nonneg c) (le_of_lt hc_pos)]
   have hpos1:0 < Real.sqrt (1 - c):=Real.sqrt_pos.mpr h1mc_pos
   have hinv:1+c/2<=(Real.sqrt (1 - c))⁻¹ := by
     rw [le_inv_comm₀ (by linarith) hpos1]
     have hsq2:1 - c<=((1+c/2)⁻¹)^2:=by
       rw [inv_pow,<- one_div,le_div_iff₀ (by positivity)]
       linarith
     have:=Real.sqrt_le_sqrt hsq2
     rwa [Real.sqrt_sq (by positivity)] at this
   have hlam_eq:lam=s*(Real.sqrt (1 - c))⁻¹ := by
     dsimp only [lam,s]
     rw [Real.sqrt_div (le_of_lt hD_pos),div_eq_mul_inv]
   dsimp only [rho]
   rw [hlam_eq]
   have hs_nn:0<=s:=Real.sqrt_nonneg _
   nlinarith
 unfold checkK at hchk
 by_cases hk_even:(k % 2 != 1)=true
 . rw [if_pos hk_even] at hchk;exact absurd hchk (by decide)
 . rw [if_neg hk_even] at hchk
   have hk_odd_nat:k % 2=1:=by simpa using hk_even
   have hk_odd:Odd (k:ℤ):=⟨((k/2:ℕ):ℤ),by omega⟩
   by_cases h_hi:lamHi<=k*S
   . rw [if_pos h_hi] at hchk
     have hlam_lt_k:lam < (k:O):=by
       have h1:(lamHi:O)<=(k:O)*(S:O):=by exact_mod_cast h_hi
       have h2:(lamHi:O)/(S:O)<=(k:O):=(div_le_iff₀ hS_pos).mpr h1
       linarith
     have hlamLo_le:lamLo<=k*S:=by
       have:(lamLo:O) < (lamHi:O):=by
         have:=lt_of_le_of_lt hlam_lo hlam_hi
         rwa [div_lt_div_iff_of_pos_right hS_pos] at this
       have:(lamLo:O)<=(k:O)*(S:O):=by
         have h1:(lamHi:O)<=(k:O)*(S:O):=by exact_mod_cast h_hi
         linarith
       exact_mod_cast (by simpa using this:(lamLo:O)<=((k*S:ℕ):O))
     have hdHi : |(k:O) - lam| <= ((k*S - lamLo:ℕ):O)/(S:O):=by
       rw [abs_of_pos (by linarith),Nat.cast_sub hlamLo_le,Nat.cast_mul,sub_div,
         mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
       linarith
     have hbody:=checkBody_sound (d:=d) (kPow:=kPow) (fd:=fd) (S:=S)
       (N:=N) (r:=r) (D:=d+3) (rhoNum:=rhoNum) (k:=k)
       (dHi:=k*S - lamLo) (m:=N - r)
       (by omega) (by omega) (by omega) rfl hS hfd hrho_nn hdHi
       (by simpa [Nat.cast_add,Nat.cast_ofNat] using hrho_ub) hchk
     refine ⟨(k:ℤ),N - r,hk_odd,hbody.1,⟨Or.inl ⟨hlam_lt_k,le_rfl⟩,?_⟩,?_⟩
     . simpa using hbody.2.1
     . simpa using hbody.2.2
   . rw [if_neg h_hi] at hchk
     by_cases h_lo:k*S < lamLo
     . rw [if_pos h_lo] at hchk
       dsimp only at hchk
       set dLo:=lamLo - k*S
       set zUb:=N*rhoNum/(d*(d+3)*dLo)
       by_cases h_zub:N - r<=zUb
       . rw [if_pos h_zub] at hchk;exact absurd hchk (by decide)
       . rw [if_neg h_zub] at hchk
         have hk_lt_lam:(k:O) < lam:=by
           have h1:(k:O)*(S:O) < (lamLo:O):=by exact_mod_cast h_lo
           have h2:(k:O) < (lamLo:O)/(S:O):=(lt_div_iff₀ hS_pos).mpr h1
           linarith
         have hkS_le_hi:k*S<=lamHi:=by
           have h1:(lamLo:O) < (lamHi:O):=by
             have:=lt_of_le_of_lt hlam_lo hlam_hi
             rwa [div_lt_div_iff_of_pos_right hS_pos] at this
           have h2:lamLo < lamHi:=by exact_mod_cast h1
           omega
         have hdHi : |(k:O) - lam| <= ((lamHi - k*S:ℕ):O)/(S:O):=by
           rw [abs_of_neg (by linarith),Nat.cast_sub hkS_le_hi,Nat.cast_mul,sub_div,
             mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
           linarith
         have hdLo_pos:0 < dLo:=by omega
         have hdelta_lb:(dLo:O)/(S:O)<=lam - (k:O):=by
           rw [Nat.cast_sub (le_of_lt h_lo),Nat.cast_mul,sub_div,
             mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
           linarith
         have hm_bound:((N - r - zUb:ℕ):O)+(N:O)*rho/(lam - (k:O)) <
             ((N - r:ℕ):O)+1:=by
           have hzub_lt:zUb < N - r:=Nat.lt_of_not_le h_zub
           rw [Nat.cast_sub (le_of_lt hzub_lt)]
           have hdiv_ub:(N:O)*rho/(lam - (k:O)) < (zUb:O)+1:=by
             have hstep1:(N:O)*rho/(lam - (k:O)) <=
                 (N:O)*((rhoNum:O)/((S:O)*(d:O)*((d:O)+3)))/((dLo:O)/(S:O)) :=
               div_le_div₀ (mul_nonneg (by positivity) (by positivity))
                 (mul_le_mul_of_nonneg_left hrho_ub (by positivity))
                 (div_pos (Nat.cast_pos.mpr hdLo_pos) hS_pos) hdelta_lb
             have hsimp :
                 (N:O)*((rhoNum:O)/((S:O)*(d:O)*((d:O)+3)))/((dLo:O)/(S:O)) =
                   ((N*rhoNum:ℕ):O)/((d*(d+3)*dLo:ℕ):O):=by
               have hS_ne:(S:O)≠0:=ne_of_gt hS_pos
               have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
               have hD_ne:(d:O)+3≠0:=by positivity
               have hdLo_ne:(dLo:O)≠0:=ne_of_gt (Nat.cast_pos.mpr hdLo_pos)
               push_cast
               field_simp
             have hdiv_lt:((N*rhoNum:ℕ):O)/((d*(d+3)*dLo:ℕ):O) < (zUb:O)+1:=by
               have hden_nat:0 < d*(d+3)*dLo:=by positivity
               rw [div_lt_iff₀ (Nat.cast_pos.mpr hden_nat)]
               have hmod:(d*(d+3)*dLo)*zUb+(N*rhoNum) % (d*(d+3)*dLo)=N*rhoNum :=
                 Nat.div_add_mod (N*rhoNum) (d*(d+3)*dLo)
               have hlt:(N*rhoNum) % (d*(d+3)*dLo) < d*(d+3)*dLo :=
                 Nat.mod_lt _ hden_nat
               have hnat:N*rhoNum < (zUb+1)*(d*(d+3)*dLo):=by nlinarith
               have hcast:((N*rhoNum:ℕ):O) < (((zUb+1)*(d*(d+3)*dLo):ℕ):O):=by
                 exact_mod_cast hnat
               push_cast at hcast ⊢
               linarith only [hcast]
             linarith
           linarith
         have hbody:=checkBody_sound (d:=d) (kPow:=kPow) (fd:=fd) (S:=S)
           (N:=N) (r:=r) (D:=d+3) (rhoNum:=rhoNum) (k:=k)
           (dHi:=lamHi - k*S) (m:=N - r - zUb)
           (by omega) (by omega) (by omega) rfl hS hfd hrho_nn hdHi
           (by simpa [Nat.cast_add,Nat.cast_ofNat] using hrho_ub) hchk
         refine ⟨(k:ℤ),N - r - zUb,hk_odd,hbody.1,⟨Or.inr ⟨hk_lt_lam,hm_bound⟩,?_⟩,?_⟩
         . simpa using hbody.2.1
         . simpa using hbody.2.2
     . rw [if_neg h_lo] at hchk;exact absurd hchk (by decide)
lemma cDs {d kPow fd S:ℕ} (hd:15<=d)
   (hchk:checkDim d kPow fd S=true) :
   let N:=d*(d+3)/2+2
   let r:=3*(d+1)
   let D:O:=(d:O)+3
   let c:O:=4*((d:O)+2)/((d:O)*D)
   let s:O:=Real.sqrt D
   let lam:O:=Real.sqrt (D/(1 - c))
   let rho:O:=lam - s*(1+c/2)
   ∃ (kZ:ℤ) (m:ℕ),Odd kZ/\1<=m /\
     (((lam < (kZ:O)/\m<=N - r) \/
       ((kZ:O) < lam/\(m:O)+(N:O)*rho/(lam - (kZ:O)) < ((N - r:ℕ):O)+1)) /\
      (|(kZ:O) - lam| + (N:O)*rho/(m:O))/2<=1) /\
     4*(1+(N:O)*((N:O) - 1+(kZ:O)^2)/(4*(r:O)))^r *
       ((|(kZ:O) - lam| + (N:O)*rho/(m:O))/2)^(2*m) < 1:=by
 unfold checkDim at hchk
 dsimp only at hchk
 by_cases hbad:((d*d - d - 8 == 0||S == 0||fd == 0 ||
     decide (d*(d+3)/2+2<=3*(d+1)))=true)
 . rw [if_pos hbad] at hchk;exact absurd hchk (by decide)
 . rw [if_neg hbad] at hchk
   set sLo:=isqrtFast ((d+3)*S*S)
   set lamLo:=isqrtFast (d*(d+3)*(d+3)*S*S/(d*d - d - 8))
   set lamHi:=lamLo+1
   by_cases hrho_bad:lamHi*d*(d+3)<=sLo*(d*(d+3)+2*(d+2))
   . rw [if_pos hrho_bad] at hchk;exact absurd hchk (by decide)
   . rw [if_neg hrho_bad] at hchk
     simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or] at hbad
     rcases hbad with ⟨⟨⟨hden0,hS0⟩,hfd0⟩,_⟩
     have hS:0 < S:=Nat.pos_of_ne_zero hS0
     have hfd:0 < fd:=Nat.pos_of_ne_zero hfd0
     have hS_pos:(0:O) < (S:O):=Nat.cast_pos.mpr hS
     have hd_pos:(0:O) < (d:O):=by positivity
     have hD_pos:(0:O) < (d:O)+3:=by positivity
     have hden_eq:((d*d - d - 8:ℕ):O)=(d:O)^2 - (d:O) - 8:=by
       have hge1:d+8<=d*d:=by nlinarith
       have hge2:d<=d*d:=by omega
       rw [Nat.cast_sub (by omega),Nat.cast_sub hge2]
       push_cast
       ring
     have hden_pos:(0:O) < (d:O)^2 - (d:O) - 8:=by
       rw [<- hden_eq]
       exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden0)
     simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hchk
     rcases hchk with ⟨⟨⟨hs_nat,hlamLo_nat⟩,hlamHi_nat⟩,hk12⟩
     set rhoNum:=lamHi*d*(d+3) - sLo*(d*(d+3)+2*(d+2))
     have hlam_sq :
         (Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))))^2 =
           (d:O)*((d:O)+3)^2/((d:O)^2 - (d:O) - 8):=by
       have h1mc:1 - 4*((d:O)+2)/((d:O)*((d:O)+3)) =
           ((d:O)^2 - (d:O) - 8)/((d:O)*((d:O)+3)):=by
         field_simp;ring
       rw [h1mc,Real.sq_sqrt (div_nonneg (le_of_lt hD_pos) (le_of_lt (div_pos hden_pos (mul_pos hd_pos hD_pos))))]
       field_simp
     have hlam_lo:(lamLo:O)/(S:O) <=
         Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))):=by
       have hcast:((lamLo*lamLo*(d*d - d - 8):ℕ):O) <=
           ((d*(d+3)*(d+3)*S*S:ℕ):O):=by exact_mod_cast hlamLo_nat
       rw [Nat.cast_mul,Nat.cast_mul,hden_eq] at hcast
       push_cast at hcast
       have hsq:((lamLo:O)/(S:O))^2 <=
           (Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))))^2:=by
         rw [hlam_sq,div_pow,div_le_div_iff₀ (pow_pos hS_pos 2) hden_pos]
         nlinarith
       exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
     have hlam_hi :
         Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))) <
           (lamHi:O)/(S:O):=by
       have hcast:((d*(d+3)*(d+3)*S*S:ℕ):O) <
           ((lamHi*lamHi*(d*d - d - 8):ℕ):O):=by exact_mod_cast hlamHi_nat
       simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,hden_eq] at hcast
       have hsq :
           (Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))))^2 <
             ((lamHi:O)/(S:O))^2:=by
         rw [hlam_sq,div_pow,div_lt_div_iff₀ hden_pos (pow_pos hS_pos 2)]
         nlinarith
       exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
     have hs_lo:(sLo:O)/(S:O)<=Real.sqrt ((d:O)+3):=by
       have hcast:((sLo*sLo:ℕ):O)<=(((d+3)*S*S:ℕ):O):=by
         exact_mod_cast hs_nat
       push_cast at hcast
       have hsq:((sLo:O)/(S:O))^2<=(Real.sqrt ((d:O)+3))^2:=by
         rw [Real.sq_sqrt (le_of_lt hD_pos),div_pow,div_le_iff₀ (pow_pos hS_pos 2)]
         nlinarith
       exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
     have hrho_ub :
         Real.sqrt (((d:O)+3)/(1 - 4*((d:O)+2)/((d:O)*((d:O)+3)))) -
           Real.sqrt ((d:O)+3)*(1+4*((d:O)+2)/((d:O)*((d:O)+3))/2) <=
         (rhoNum:O)/((S:O)*(d:O)*((d:O)+3)):=by
       have hle_nat:sLo*(d*(d+3)+2*(d+2))<=lamHi*d*(d+3) :=
         le_of_lt (Nat.lt_of_not_le hrho_bad)
       have hrho_cast:(rhoNum:O) =
           (lamHi:O)*(d:O)*((d:O)+3) -
             (sLo:O)*((d:O)*((d:O)+3)+2*((d:O)+2)):=by
         dsimp only [rhoNum]
         rw [Nat.cast_sub hle_nat]
         push_cast
         ring
       have hfac_eq:1+4*((d:O)+2)/((d:O)*((d:O)+3))/2 =
           ((d:O)*((d:O)+3)+2*((d:O)+2))/((d:O)*((d:O)+3)):=by
         field_simp;ring
       have hfac_pos:0 < 1+4*((d:O)+2)/((d:O)*((d:O)+3))/2:=by positivity
       have hs_mul:(sLo:O)/(S:O)*(1+4*((d:O)+2)/((d:O)*((d:O)+3))/2) <=
           Real.sqrt ((d:O)+3)*(1+4*((d:O)+2)/((d:O)*((d:O)+3))/2) :=
         mul_le_mul_of_nonneg_right hs_lo (le_of_lt hfac_pos)
       have hrhs_eq:(rhoNum:O)/((S:O)*(d:O)*((d:O)+3)) =
           (lamHi:O)/(S:O) -
             (sLo:O)/(S:O)*(1+4*((d:O)+2)/((d:O)*((d:O)+3))/2):=by
         rw [hrho_cast,hfac_eq]
         have hS_ne:(S:O)≠0:=ne_of_gt hS_pos
         have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
         have hD_ne:(d:O)+3≠0:=ne_of_gt hD_pos
         field_simp
       rw [hrhs_eq]
       linarith
     rcases hk12 with hk1 | hk2
     . exact checkK_sound hd hS hfd hlam_lo hlam_hi hrho_ub hk1
     . exact checkK_sound hd hS hfd hlam_lo hlam_hi hrho_ub hk2
lemma check_15:checkDim 15 3 256 10000=true:=by decide
lemma check_16:checkDim 16 3 256 10000=true:=by decide
lemma check_21:checkDim 21 7 1024 100000=true:=by decide
lemma check_23:checkDim 23 7 1024 100000=true:=by decide
def checkRange (lo:ℕ):ℕ->Bool
 | 0=>true
 | n+1=>checkDim (lo+n) 3 256 10000&&checkRange lo n
lemma checkRange_sound {lo n:ℕ} (h:checkRange lo n=true) :
   ∀ d,lo<=d->d < lo+n->checkDim d 3 256 10000=true:=by
 induction n with
 | zero=>intro d h1 h2;omega
 | succ k ih =>
   simp only [checkRange,Bool.and_eq_true] at h
   intro d h1 h2
   by_cases heq:d=lo+k
   . subst heq;exact h.1
   . exact ih h.2 d h1 (by omega)
lemma check_30_180:checkRange 30 150=true:=by decide
theorem exclude_det :
   ∀ d:ℕ,(30<=d\/d=15\/d=16\/d=21\/d=23) ->
   ∀ X:Finset (Fin d->O),X.card=d*(d+3)/2+2 ->
   ∀ u v:(Fin d->O)->O,
   (∀ x ∈ X,dotProduct x x=1) ->
   (∀ x ∈ X,u x^2+v x^2=1) ->
   (∀ x ∈ X,∀ y ∈ X,y≠x ->
     (1+((d:O)+2)*dotProduct x y)^2*(d:O) =
       (d:O)*(d+3) - 4*((d:O)+2)*(u x*u y+v x*v y))->False:=by
 intro d hd_case X hcard u v hnorm huv hrel
 have hd15:15<=d:=by omega
 have hex :
     let N:=d*(d+3)/2+2
     let r:=3*(d+1)
     let D:O:=(d:O)+3
     let c:O:=4*((d:O)+2)/((d:O)*D)
     let s:O:=Real.sqrt D
     let lam:O:=Real.sqrt (D/(1 - c))
     let rho:O:=lam - s*(1+c/2)
     ∃ (kZ:ℤ) (m:ℕ),Odd kZ/\1<=m /\
       (((lam < (kZ:O)/\m<=N - r) \/
         ((kZ:O) < lam/\(m:O)+(N:O)*rho/(lam - (kZ:O)) < ((N - r:ℕ):O)+1)) /\
        (|(kZ:O) - lam| + (N:O)*rho/(m:O))/2<=1) /\
       4*(1+(N:O)*((N:O) - 1+(kZ:O)^2)/(4*(r:O)))^r *
         ((|(kZ:O) - lam| + (N:O)*rho/(m:O))/2)^(2*m) < 1:=by
   rcases hd_case with hd30 | rfl | rfl | rfl | rfl
   . by_cases h180:180<=d
     . exact exclude_large_d h180
     . exact cDs hd15 (checkRange_sound check_30_180 d hd30 (by omega))
   . exact cDs (by omega) check_15
   . exact cDs (by omega) check_16
   . exact cDs (by omega) check_21
   . exact cDs (by omega) check_23
 rcases hex with ⟨kZ,m,hk_odd,hm_pos,hvalid,hlt⟩
 have hge:=master_ineq hd15 X hcard u v hnorm huv hrel kZ hk_odd m hm_pos hvalid
 linarith
end S4D.PartA

namespace S4D.PartB
open scoped BigOperators
section BinomialSeries
noncomputable def g:ℕ->O
 | 0=>1
 | n+1=>g n*((2*(n:O)+1)/(2*(n:O)+2))
lemma g_pos (n:ℕ):0 < g n:=by
 induction n with
 | zero=>simp [g]
 | succ n ih =>
   simp only [g]
   positivity
lemma g_antitone_step (n:ℕ):g (n+1)<=g n:=by
 simp only [g]
 have hpos:0 < g n:=g_pos n
 have hfrac:(2*(n:O)+1)/(2*(n:O)+2)<=1:=by
   rw [div_le_one (by positivity)]
   linarith
 nlinarith
lemma g_vals :
   g 0=1/\g 1=1/2/\g 2=3/8/\g 3=5/16:=by
 refine ⟨rfl,?_,?_,?_⟩ <;> simp [g] <;> norm_num
lemma g_eq_ring_choose (n:ℕ) :
   g n=Ring.choose ((1/2:O)+(n:O) - 1) n:=by
 induction n with
 | zero =>
   simp [g]
 | succ n ih =>
   have hrec:=Ring.choose_add_smul_choose ((1/2:O)+(n:O) - 1) n 1
   rw [Nat.choose_one_right,nsmul_eq_mul,Ring.choose_one_right] at hrec
   have hr:(1/2:O)+(n:O) - 1+(1:ℕ)=(1/2:O)+((n+1:ℕ):O) - 1:=by
     push_cast
     ring
   rw [hr] at hrec
   have hcoeff:((1/2:O)+((n+1:ℕ):O) - 1)=(2*(n:O)+1)/2:=by
     push_cast
     ring
   have hn1:((n+1:ℕ):O)≠0:=by positivity
   simp only [g,ih]
   have hEq :
       Ring.choose ((1/2:O)+((n+1:ℕ):O) - 1) (n+1) =
         Ring.choose ((1/2:O)+(n:O) - 1) n*((2*(n:O)+1)/(2*(n:O)+2)):=by
     apply mul_left_cancel₀ hn1
     rw [hrec,hcoeff]
     push_cast
     field_simp
   exact hEq.symm
lemma hasSum_g_mul_pow {t:O} (ht : |t| < 1) :
   HasSum (fun n:ℕ=>g n*t^n) (1/Real.sqrt (1 - t)):=by
 have hfps:=Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2:O)
 have ht_ball:t ∈ Metric.eball (0:O) 1:=by
   rw [Metric.mem_eball,edist_zero_right,Real.enorm_eq_ofReal_abs]
   exact ENNReal.ofReal_lt_one.mpr ht
 have hs:=hfps.hasSum ht_ball
 have hsum_eq :
     (fun n:ℕ =>
       (FormalMultilinearSeries.ofScalars O
         (fun n=>Ring.choose ((1/2:O)+(n:O) - 1) n) n) (fun _=>t)) =
       (fun n:ℕ=>g n*t^n):=by
   funext n
   simp [FormalMultilinearSeries.ofScalars,g_eq_ring_choose n]
 rw [hsum_eq,zero_add,<- Real.sqrt_eq_rpow] at hs
 exact hs
lemma hasSum_even_g_mul_pow {c:O} (hc0:0 < c) (hc1:c < 1) :
   HasSum (fun k:ℕ=>g (2*k)*c^(2*k))
     ((1/Real.sqrt (1 - c)+1/Real.sqrt (1+c))/2):=by
 have h1:HasSum (fun n:ℕ=>g n*c^n) (1/Real.sqrt (1 - c)) :=
   hasSum_g_mul_pow (by rw [abs_of_pos hc0];exact hc1)
 have h2:HasSum (fun n:ℕ=>g n*(-c)^n) (1/Real.sqrt (1+c)):=by
   have h2':=hasSum_g_mul_pow (t := -c) (by rw [abs_neg,abs_of_pos hc0];exact hc1)
   simpa [sub_neg_eq_add] using h2'
 have havg :
     HasSum (fun n:ℕ=>(g n*c^n+g n*(-c)^n)/2)
       ((1/Real.sqrt (1 - c)+1/Real.sqrt (1+c))/2) :=
   (h1.add h2).div_const 2
 have hinj:Function.Injective (fun k:ℕ=>2*k):=by
   intro a b h
   dsimp only at h
   omega
 have hzero:∀ n ∉ Set.range (fun k:ℕ=>2*k),
     (g n*c^n+g n*(-c)^n)/2=0:=by
   intro n hn
   have hodd:Odd n:=by
     rcases Nat.even_or_odd n with ⟨k,rfl⟩ | hodd
     . exfalso
       exact hn ⟨k,by dsimp only;omega⟩
     . exact hodd
   rw [hodd.neg_pow]
   ring
 have hcomp:=(hinj.hasSum_iff hzero).mpr havg
 refine hcomp.congr_fun ?_
 intro k
 have heven:Even (2*k):=⟨k,by omega⟩
 simp only [Function.comp_apply,heven.neg_pow]
 ring
end BinomialSeries
section QuadraticForms
def qform {N:ℕ} (M:Fin N->Fin N->O) (w:Fin N->O):O :=
 ∑ i:Fin N,∑ j:Fin N,w i*M i j*w j
def nSq {N:ℕ} (w:Fin N->O):O :=
 ∑ i:Fin N,(w i)^2
lemma qform_add {N:ℕ} (M1 M2:Fin N->Fin N->O) (w:Fin N->O) :
   qform (fun i j=>M1 i j+M2 i j) w=qform M1 w+qform M2 w:=by
 simp only [qform]
 rw [<- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [<- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun j _ => ?_
 ring
lemma qform_smul {N:ℕ} (α : O) (M:Fin N->Fin N->O) (w:Fin N->O) :
   qform (fun i j => α * M i j) w = α * qform M w:=by
 simp only [qform,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 refine Finset.sum_congr rfl fun j _ => ?_
 ring
lemma qform_finset_sum {N:ℕ} {ι : Type*} (s:Finset ι)
   (M : ι -> Fin N->Fin N->O) (w:Fin N->O) :
   qform (fun i j=>∑ k ∈ s,M k i j) w=∑ k ∈ s,qform (M k) w:=by
 classical
 induction s using Finset.induction with
 | empty =>
   simp [qform]
 | insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   rw [qform_add,ih]
def hOp {N:ℕ} (p q:Fin N->O) (X:Fin N->Fin N->O) (i j:Fin N):O :=
 (p i*p j+q i*q j)*X i j
lemma qfhOp {N:ℕ} (p q:Fin N->O) (X:Fin N->Fin N->O) (w:Fin N->O) :
   qform (hOp p q X) w =
     qform X (fun i=>p i*w i)+qform X (fun i=>q i*w i):=by
 simp only [qform,hOp]
 rw [<- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [<- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun j _ => ?_
 ring
lemma hOpNn {N:ℕ} (p q:Fin N->O) (X:Fin N->Fin N->O)
   (hX:∀ w,0<=qform X w) (w:Fin N->O) :
   0<=qform (hOp p q X) w:=by
 rw [qfhOp]
 exact add_nonneg (hX _) (hX _)
lemma hadamardOp_le_smul {N:ℕ} (p q:Fin N->O) (X:Fin N->Fin N->O) (α : O)
   (hpq:∀ i,(p i)^2+(q i)^2=1)
   (hX:∀ w,qform X w <= α * nSq w) (w:Fin N->O) :
   qform (hOp p q X) w <= α * nSq w:=by
 rw [qfhOp]
 have h1:=hX (fun i=>p i*w i)
 have h2:=hX (fun i=>q i*w i)
 have hsum:nSq (fun i=>p i*w i)+nSq (fun i=>q i*w i)=nSq w:=by
   simp only [nSq,<- Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i _ => ?_
   have hi:=hpq i
   nlinarith
 rw [<- hsum,mul_add]
 linarith
lemma hadamardOp_mono {N:ℕ} (p q:Fin N->O) (X Y:Fin N->Fin N->O)
   (hXY:∀ w,qform X w<=qform Y w) (w:Fin N->O) :
   qform (hOp p q X) w<=qform (hOp p q Y) w:=by
 rw [qfhOp,qfhOp]
 exact add_le_add (hXY _) (hXY _)
def Tpow {N:ℕ} (u v:Fin N->O):ℕ->(Fin N->Fin N->O)->(Fin N->Fin N->O)
 | k,X,i,j=>(u i*u j+v i*v j)^k*X i j
lemma Tpow_zero {N:ℕ} (u v:Fin N->O) (X:Fin N->Fin N->O) :
   Tpow u v 0 X=X:=by
 funext i j
 simp [Tpow]
lemma Tpow_succ {N:ℕ} (u v:Fin N->O) (k:ℕ) (X:Fin N->Fin N->O) :
   Tpow u v (k+1) X=hOp u v (Tpow u v k X):=by
 funext i j
 simp only [Tpow,hOp,pow_succ]
 ring
lemma Tpow_nonneg {N:ℕ} (u v:Fin N->O) (X:Fin N->Fin N->O)
   (hX:∀ w,0<=qform X w) (k:ℕ) (w:Fin N->O) :
   0<=qform (Tpow u v k X) w:=by
 induction k generalizing w with
 | zero =>
   rw [Tpow_zero]
   exact hX w
 | succ k ih =>
   rw [Tpow_succ]
   exact hOpNn u v (Tpow u v k X) ih w
lemma Tpow_le_smul {N:ℕ} (u v:Fin N->O) (X:Fin N->Fin N->O) (α : O)
   (huv:∀ i,(u i)^2+(v i)^2=1)
   (hX:∀ w,qform X w <= α * nSq w) (k:ℕ) (w:Fin N->O) :
   qform (Tpow u v k X) w <= α * nSq w:=by
 induction k generalizing w with
 | zero =>
   rw [Tpow_zero]
   exact hX w
 | succ k ih =>
   rw [Tpow_succ]
   exact hadamardOp_le_smul u v (Tpow u v k X) α huv ih w
lemma exists_row_sum_between {N:ℕ} (hN:0 < N) (P:Fin N->Fin N->O) (m:O)
   (hm:0 < m)
   (hPsym:∀ i j,P i j=P j i)
   (hP0:∀ w,0<=qform P w)
   (hPm:∀ w,qform P w<=m*nSq w) :
   ∃ i0:Fin N,0<=(∑ j:Fin N,P i0 j)/\(∑ j:Fin N,P i0 j)<=m:=by
 let r:Fin N->O:=fun i=>∑ j:Fin N,P i j
 have hq :
     qform P (fun i=>m - r i) =
       m^2*(∑ i:Fin N,r i) - 2*m*nSq r+qform P r:=by
   have hexp :
       qform P (fun i=>m - r i) =
         (∑ i:Fin N,∑ j:Fin N,m^2*P i j)
         - (∑ i:Fin N,∑ j:Fin N,m*(r i*P i j))
         - (∑ i:Fin N,∑ j:Fin N,m*(P i j*r j))
         + qform P r:=by
     simp only [qform]
     have hsub1 :
         (∑ i:Fin N,∑ j:Fin N,m^2*P i j)
         - (∑ i:Fin N,∑ j:Fin N,m*(r i*P i j))
         - (∑ i:Fin N,∑ j:Fin N,m*(P i j*r j))
         + (∑ i:Fin N,∑ j:Fin N,r i*P i j*r j) =
         ∑ i:Fin N,∑ j:Fin N,
           (m^2*P i j - m*(r i*P i j) - m*(P i j*r j)+r i*P i j*r j):=by
       simp only [<- Finset.sum_sub_distrib,<- Finset.sum_add_distrib]
     rw [hsub1]
     refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ => ?_
     ring
   have h1:(∑ i:Fin N,∑ j:Fin N,m^2*P i j)=m^2*(∑ i:Fin N,r i):=by
     simp only [<- Finset.mul_sum,r]
   have h2:(∑ i:Fin N,∑ j:Fin N,m*(r i*P i j))=m*nSq r:=by
     simp only [nSq,<- Finset.mul_sum]
     congr 1
     refine Finset.sum_congr rfl fun i _ => ?_
     change r i*r i=(r i)^2
     ring
   have h3:(∑ i:Fin N,∑ j:Fin N,m*(P i j*r j))=m*nSq r:=by
     rw [Finset.sum_comm]
     simp only [nSq,<- Finset.mul_sum]
     congr 1
     refine Finset.sum_congr rfl fun j _ => ?_
     have hs:(∑ i:Fin N,P i j*r j)=(∑ i:Fin N,P j i)*r j:=by
       rw [Finset.sum_mul]
       refine Finset.sum_congr rfl fun i _=>by rw [hPsym i j]
     rw [hs]
     change r j*r j=(r j)^2
     ring
   rw [hexp,h1,h2,h3]
   ring
 have hge0:=hP0 (fun i=>m - r i)
 have hle:=hPm r
 have hsum_nonneg:0<=m*∑ i:Fin N,r i*(m - r i):=by
   have hrew:m*∑ i:Fin N,r i*(m - r i)=m^2*(∑ i:Fin N,r i) - m*nSq r:=by
     simp only [nSq,Finset.mul_sum,<- Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun i _ => ?_
     ring
   rw [hrew]
   linarith
 have hsum_nonneg':0<=∑ i:Fin N,r i*(m - r i):=by
   nlinarith
 by_contra hcontra
 push Not at hcontra
 have hall_neg:∀ i ∈ (Finset.univ:Finset (Fin N)),r i*(m - r i) < 0:=by
   intro i _
   by_cases hri:0<=r i
   . have hgt:m < r i:=hcontra i hri
     nlinarith
   . push Not at hri
     nlinarith
 have hne:(Finset.univ:Finset (Fin N)).Nonempty :=
   ⟨⟨0,hN⟩,Finset.mem_univ _⟩
 have hsum_neg:∑ i:Fin N,r i*(m - r i) < 0 :=
   Finset.sum_neg hall_neg hne
 linarith
end QuadraticForms
section AnnihilationAndProjection
lemma uv_annihilate_of_Z {N:ℕ} (u v f:Fin N->O)
   (hZ:∀ i:Fin N,∑ j:Fin N,f j*(u i*u j+v i*v j)=0) :
   (∑ i:Fin N,f i*u i=0)/\(∑ i:Fin N,f i*v i=0):=by
 have h0:∑ i:Fin N,f i*(∑ j:Fin N,f j*(u i*u j+v i*v j))=0 :=
   Finset.sum_eq_zero fun i _=>by rw [hZ i,mul_zero]
 have hsq :
     ∑ i:Fin N,f i*(∑ j:Fin N,f j*(u i*u j+v i*v j)) =
       (∑ i:Fin N,f i*u i)^2+(∑ i:Fin N,f i*v i)^2:=by
   have hsplit :
       ∑ i:Fin N,f i*(∑ j:Fin N,f j*(u i*u j+v i*v j)) =
         (∑ i:Fin N,∑ j:Fin N,(f i*u i)*(f j*u j)) +
         (∑ i:Fin N,∑ j:Fin N,(f i*v i)*(f j*v j)):=by
     rw [<- Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finset.mul_sum,<- Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun j _ => ?_
     ring
   rw [hsplit]
   have hprod:∀ a:Fin N->O,
       (∑ i:Fin N,∑ j:Fin N,a i*a j)=(∑ i:Fin N,a i)^2:=by
     intro a
     rw [sq,Finset.sum_mul]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finset.mul_sum]
   rw [hprod (fun i=>f i*u i),hprod (fun i=>f i*v i)]
 rw [hsq] at h0
 constructor <;> nlinarith [sq_nonneg (∑ i:Fin N,f i*u i),sq_nonneg (∑ i:Fin N,f i*v i)]
lemma qfLg {N d:ℕ} (pt:Fin N->Fin d->O) (α β : O) (w:Fin N->O) :
   qform (fun i j => α + β * dotProduct (pt i) (pt j)) w =
     α * (∑ i:Fin N,w i)^2 + β * ∑ γ : Fin d,(∑ i:Fin N,pt i γ * w i)^2:=by
 simp only [qform,dotProduct]
 have h1:∀ i j:Fin N,
     w i*(α + β * ∑ γ : Fin d,pt i γ * pt j γ)*w j =
       α * (w i*w j)+∑ γ : Fin d,β * ((pt i γ * w i)*(pt j γ * w j)):=by
   intro i j
   rw [Finset.mul_sum,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
   congr 1
   . ring
   . refine Finset.sum_congr rfl fun γ _ => ?_
     ring
 simp_rw [h1,Finset.sum_add_distrib]
 have hprod:∀ f:Fin N->O,(∑ i:Fin N,∑ j:Fin N,f i*f j)=(∑ i:Fin N,f i)^2:=by
   intro f
   rw [sq,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=>by rw [Finset.mul_sum]
 congr 1
 . simp only [<- Finset.mul_sum,<- Finset.sum_mul,sq]
 . calc
     ∑ i:Fin N,∑ j:Fin N,∑ γ : Fin d,β * ((pt i γ * w i)*(pt j γ * w j))
       = ∑ i:Fin N,∑ γ : Fin d,∑ j:Fin N,β * ((pt i γ * w i)*(pt j γ * w j)):=by
           refine Finset.sum_congr rfl fun i _=>Finset.sum_comm
     _=∑ γ : Fin d,∑ i:Fin N,∑ j:Fin N,β * ((pt i γ * w i)*(pt j γ * w j)) :=
           Finset.sum_comm
     _ = β * ∑ γ : Fin d,∑ i:Fin N,∑ j:Fin N,(pt i γ * w i)*(pt j γ * w j):=by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun γ _ => ?_
           simp only [<- Finset.mul_sum]
     _ = β * ∑ γ : Fin d,(∑ i:Fin N,pt i γ * w i)^2:=by
           congr 1
           refine Finset.sum_congr rfl fun γ _=>hprod (fun i=>pt i γ * w i)
lemma proj_pythagoras {N d:ℕ} (hN_pos:(0:O) < (N:O)) (hd_pos:(0:O) < (d:O))
   (pt:Fin N->Fin d->O)
   (hpt_1:∀ α : Fin d,∑ i:Fin N,pt i α = 0)
   (hpt_2:∀ α β : Fin d,
     ∑ i:Fin N,pt i α * pt i β = (N:O)/(d:O)*OMA.S_arxiv_2609_31689.kronecker α β)
   (w:Fin N->O) :
   let PH:Fin N->Fin N->O:=fun i j =>
     (1/(N:O))+((d:O)/(N:O))*dotProduct (pt i) (pt j)
   let w0:Fin N->O:=fun i =>
     (1/(N:O))*(∑ j:Fin N,w j) +
       ((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * w j)*pt i α
   qform PH w+nSq (fun i=>w i - w0 i)=nSq w:=by
 intro PH w0
 let c0:O:=(1/(N:O))*(∑ j:Fin N,w j)
 let ca:Fin d->O:=fun α => ((d:O)/(N:O))*(∑ j:Fin N,pt j α * w j)
 have hw0:∀ i,w0 i=c0+∑ α : Fin d,ca α * pt i α := by
   intro i
   dsimp only [w0,c0,ca]
   congr 1
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun α _=>by ring
 have hPH:qform PH w =
     (1/(N:O))*(∑ i:Fin N,w i)^2 +
     ((d:O)/(N:O))*∑ α : Fin d,(∑ i:Fin N,pt i α * w i)^2 :=
   qfLg pt (1/(N:O)) ((d:O)/(N:O)) w
 have hdot:∑ i:Fin N,w0 i*w i=qform PH w:=by
   simp_rw [hw0,add_mul,Finset.sum_add_distrib]
   have hterm1:(∑ i:Fin N,c0*w i)=(1/(N:O))*(∑ i:Fin N,w i)^2:=by
     rw [<- Finset.mul_sum]
     dsimp only [c0]
     ring
   have hterm2 :
       (∑ i:Fin N,(∑ α : Fin d,ca α * pt i α)*w i) =
         ((d:O)/(N:O))*∑ α : Fin d,(∑ i:Fin N,pt i α * w i)^2:=by
     simp_rw [Finset.sum_mul]
     rw [Finset.sum_comm,Finset.mul_sum]
     refine Finset.sum_congr rfl fun α _ => ?_
     have hinner:(∑ i:Fin N,ca α * pt i α * w i)=ca α * ∑ i:Fin N,pt i α * w i:=by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _=>by ring
     rw [hinner]
     dsimp only [ca]
     ring
   rw [hterm1,hterm2,hPH]
 have hsq:∑ i:Fin N,(w0 i)^2=qform PH w:=by
   have hexp:∀ i:Fin N,
       (w0 i)^2 =
         c0^2+2*c0*(∑ α : Fin d,ca α * pt i α) +
           ∑ α : Fin d,∑ β : Fin d,ca α * ca β * (pt i α * pt i β):=by
     intro i
     rw [hw0 i]
     have hsq_sum :
         (∑ α : Fin d,ca α * pt i α)^2 =
           ∑ α : Fin d,∑ β : Fin d,ca α * ca β * (pt i α * pt i β):=by
       rw [sq,Finset.sum_mul]
       refine Finset.sum_congr rfl fun α _ => ?_
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun β _=>by ring
     linarith [hsq_sum]
   simp_rw [hexp,Finset.sum_add_distrib]
   have h1:(∑ _i:Fin N,c0^2)=(1/(N:O))*(∑ j:Fin N,w j)^2:=by
     simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c0]
     have hN_ne:(N:O)≠0:=ne_of_gt hN_pos
     field_simp
   have h2:(∑ i:Fin N,2*c0*(∑ α : Fin d,ca α * pt i α))=0:=by
     rw [<- Finset.mul_sum,Finset.sum_comm]
     have hz:(∑ α : Fin d,∑ i:Fin N,ca α * pt i α)=0:=by
       refine Finset.sum_eq_zero fun α _ => ?_
       rw [<- Finset.mul_sum,hpt_1 α,mul_zero]
     rw [hz,mul_zero]
   have h3 :
       (∑ i:Fin N,∑ α : Fin d,∑ β : Fin d,ca α * ca β * (pt i α * pt i β)) =
         ((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * w j)^2:=by
     calc
       ∑ i:Fin N,∑ α : Fin d,∑ β : Fin d,ca α * ca β * (pt i α * pt i β)
         = ∑ α : Fin d,∑ i:Fin N,∑ β : Fin d,ca α * ca β * (pt i α * pt i β) :=
             Finset.sum_comm
       _=∑ α : Fin d,∑ β : Fin d,∑ i:Fin N,ca α * ca β * (pt i α * pt i β):=by
             refine Finset.sum_congr rfl fun α _=>Finset.sum_comm
       _=∑ α : Fin d,∑ β : Fin d,
             ca α * ca β * ((N:O)/(d:O)*OMA.S_arxiv_2609_31689.kronecker α β):=by
             refine Finset.sum_congr rfl fun α _=>Finset.sum_congr rfl fun β _ => ?_
             rw [<- Finset.mul_sum,hpt_2 α β]
       _=∑ α : Fin d,ca α * ca α * ((N:O)/(d:O)):=by
             refine Finset.sum_congr rfl fun α _ => ?_
             simp [OMA.S_arxiv_2609_31689.kronecker]
       _=((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * w j)^2:=by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun α _ => ?_
             simp only [ca]
             have hN_ne:(N:O)≠0:=ne_of_gt hN_pos
             have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
             field_simp
   rw [h1,h2,h3,add_zero,hPH]
 have hdiff :
     nSq (fun i=>w i - w0 i) =
       nSq w - 2*(∑ i:Fin N,w0 i*w i)+∑ i:Fin N,(w0 i)^2:=by
   simp only [nSq,<- Finset.sum_sub_distrib,<- Finset.sum_add_distrib,Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _=>by ring
 rw [hdiff,hdot,hsq]
 ring
lemma qform_PH_mul_sub_proj {N d:ℕ} (pt:Fin N->Fin d->O) (f:Fin N->O)
   (hf0:∑ i:Fin N,f i=0)
   (hf1:∀ α : Fin d,∑ i:Fin N,pt i α * f i=0)
   (hf2:∀ α β : Fin d,∑ i:Fin N,pt i α * pt i β * f i=0)
   (w:Fin N->O) :
   let PH:Fin N->Fin N->O:=fun i j =>
     (1/(N:O))+((d:O)/(N:O))*dotProduct (pt i) (pt j)
   let w0:Fin N->O:=fun i =>
     (1/(N:O))*(∑ j:Fin N,w j) +
       ((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * w j)*pt i α
   qform PH (fun i=>f i*w i)=qform PH (fun i=>f i*(w i - w0 i)):=by
 intro PH w0
 let c0:O:=(1/(N:O))*(∑ j:Fin N,w j)
 let ca:Fin d->O:=fun α => ((d:O)/(N:O))*(∑ j:Fin N,pt j α * w j)
 have hw0:∀ i,w0 i=c0+∑ α : Fin d,ca α * pt i α := by
   intro i
   dsimp only [w0,c0,ca]
   congr 1
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun α _=>by ring
 have h0:∑ i:Fin N,f i*w0 i=0:=by
   simp_rw [hw0,mul_add,Finset.sum_add_distrib]
   have ha:∑ i:Fin N,f i*c0=0:=by
     rw [<- Finset.sum_mul,hf0,zero_mul]
   have hb:∑ i:Fin N,f i*∑ α : Fin d,ca α * pt i α = 0:=by
     simp_rw [Finset.mul_sum]
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun α _ => ?_
     have hrew:(∑ i:Fin N,f i*(ca α * pt i α))=ca α * ∑ i:Fin N,pt i α * f i:=by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _=>by ring
     rw [hrew,hf1 α,mul_zero]
   rw [ha,hb,add_zero]
 have h1:∀ α : Fin d,∑ i:Fin N,pt i α * (f i*w0 i)=0:=by
   intro α
   simp_rw [hw0,mul_add,Finset.sum_add_distrib]
   have ha:∑ i:Fin N,pt i α * (f i*c0)=0:=by
     have hrew:(∑ i:Fin N,pt i α * (f i*c0))=c0*∑ i:Fin N,pt i α * f i:=by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _=>by ring
     rw [hrew,hf1 α,mul_zero]
   have hb:∑ i:Fin N,pt i α * (f i*∑ β : Fin d,ca β * pt i β)=0:=by
     simp_rw [Finset.mul_sum]
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun β _ => ?_
     have hrew :
         (∑ i:Fin N,pt i α * (f i*(ca β * pt i β))) =
           ca β * ∑ i:Fin N,pt i α * pt i β * f i:=by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _=>by ring
     rw [hrew,hf2 α β,mul_zero]
   rw [ha,hb,add_zero]
 rw [qfLg,qfLg]
 have hsum0:(∑ i:Fin N,f i*(w i - w0 i))=∑ i:Fin N,f i*w i:=by
   simp_rw [mul_sub,Finset.sum_sub_distrib,h0,sub_zero]
 have hsum1:∀ α : Fin d,
     (∑ i:Fin N,pt i α * (f i*(w i - w0 i)))=∑ i:Fin N,pt i α * (f i*w i):=by
   intro α
   simp_rw [mul_sub,Finset.sum_sub_distrib,h1 α,sub_zero]
 rw [hsum0]
 congr 2
 refine Finset.sum_congr rfl fun α _=>by rw [hsum1 α]
lemma ata_bounds {N d:ℕ} (hN_pos:(0:O) < (N:O)) (hd_pos:(0:O) < (d:O))
   (pt:Fin N->Fin d->O) (u v:Fin N->O)
   (hpt_1:∀ α : Fin d,∑ i:Fin N,pt i α = 0)
   (hpt_2:∀ α β : Fin d,
     ∑ i:Fin N,pt i α * pt i β = (N:O)/(d:O)*OMA.S_arxiv_2609_31689.kronecker α β)
   (huv:∀ i:Fin N,(u i)^2+(v i)^2=1)
   (huv_0:(∑ i:Fin N,u i=0)/\(∑ i:Fin N,v i=0))
   (huv_1:∀ α : Fin d,(∑ i:Fin N,pt i α * u i=0)/\(∑ i:Fin N,pt i α * v i=0))
   (huv_2:∀ α β : Fin d,
     (∑ i:Fin N,pt i α * pt i β * u i=0)/\(∑ i:Fin N,pt i α * pt i β * v i=0)) :
   let A:Fin N->Fin N->O:=fun i j=>1+((d:O)+2)*dotProduct (pt i) (pt j)
   let M:O:=(N:O)*(1+2/(d:O))
   let ATA:Fin N->Fin N->O:=fun i j=>A i j+hOp u v A i j
   (∀ w,0<=qform A w)/\(∀ w,qform A w<=M*nSq w) /\
   (∀ w,0<=qform ATA w)/\(∀ w,qform ATA w<=M*nSq w):=by
 intro A M ATA
 let PH:Fin N->Fin N->O:=fun i j =>
   (1/(N:O))+((d:O)/(N:O))*dotProduct (pt i) (pt j)
 have hA_nn:∀ w,0<=qform A w:=by
   intro w
   rw [qfLg]
   have hsum_nn:0<=∑ α : Fin d,(∑ i:Fin N,pt i α * w i)^2 :=
     Finset.sum_nonneg fun α _=>sq_nonneg _
   nlinarith [sq_nonneg (∑ i:Fin N,w i)]
 have hA_le_MPH:∀ w,qform A w<=M*qform PH w:=by
   intro w
   rw [qfLg,qfLg]
   have hN_ne:(N:O)≠0:=ne_of_gt hN_pos
   have hd_ne:(d:O)≠0:=ne_of_gt hd_pos
   have h1:M*(1/(N:O))=1+2/(d:O):=by
     simp only [M]
     field_simp
   have h2:M*((d:O)/(N:O))=(d:O)+2:=by
     simp only [M]
     field_simp
   have hd2:0<=2/(d:O):=by positivity
   rw [mul_add,<- mul_assoc,<- mul_assoc,h1,h2]
   nlinarith [sq_nonneg (∑ i:Fin N,w i)]
 have hPH_le_I:∀ y:Fin N->O,qform PH y<=nSq y:=by
   intro y
   have hpyth:=proj_pythagoras hN_pos hd_pos pt hpt_1 hpt_2 y
   have hnn:0<=nSq (fun i=>y i -
       ((1/(N:O))*(∑ j:Fin N,y j) +
         ((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * y j)*pt i α)) :=
     Finset.sum_nonneg fun i _=>sq_nonneg _
   linarith
 have hPH_add_TPH:∀ w,qform PH w+qform (hOp u v PH) w<=nSq w:=by
   intro w
   let w0:Fin N->O:=fun i =>
     (1/(N:O))*(∑ j:Fin N,w j) +
       ((d:O)/(N:O))*∑ α : Fin d,(∑ j:Fin N,pt j α * w j)*pt i α
   have hpyth:qform PH w+nSq (fun i=>w i - w0 i)=nSq w :=
     proj_pythagoras hN_pos hd_pos pt hpt_1 hpt_2 w
   have hu_eq:qform PH (fun i=>u i*w i)=qform PH (fun i=>u i*(w i - w0 i)) :=
     qform_PH_mul_sub_proj pt u huv_0.1 (fun α => (huv_1 α).1) (fun α β => (huv_2 α β).1) w
   have hv_eq:qform PH (fun i=>v i*w i)=qform PH (fun i=>v i*(w i - w0 i)) :=
     qform_PH_mul_sub_proj pt v huv_0.2 (fun α => (huv_1 α).2) (fun α β => (huv_2 α β).2) w
   have hTPH:qform (hOp u v PH) w<=nSq (fun i=>w i - w0 i):=by
     rw [qfhOp,hu_eq,hv_eq]
     have h1:=hPH_le_I (fun i=>u i*(w i - w0 i))
     have h2:=hPH_le_I (fun i=>v i*(w i - w0 i))
     have hsum :
         nSq (fun i=>u i*(w i - w0 i))+nSq (fun i=>v i*(w i - w0 i)) =
           nSq (fun i=>w i - w0 i):=by
       simp only [nSq,<- Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun i _ => ?_
       have hi:=huv i
       nlinarith
     linarith
   linarith
 have hATA_nn:∀ w,0<=qform ATA w:=by
   intro w
   rw [qform_add]
   exact add_nonneg (hA_nn w) (hOpNn u v A hA_nn w)
 have hATA_le:∀ w,qform ATA w<=M*nSq w:=by
   intro w
   rw [qform_add]
   have h1:=hA_le_MPH w
   have h2:qform (hOp u v A) w<=M*qform (hOp u v PH) w:=by
     have hle:=hadamardOp_mono u v A (fun i j=>M*PH i j)
       (fun y=>by rw [qform_smul];exact hA_le_MPH y) w
     have hsmul:hOp u v (fun i j=>M*PH i j) =
         fun i j=>M*hOp u v PH i j:=by
       funext i j
       simp only [hOp]
       ring
     rw [hsmul,qform_smul] at hle
     exact hle
   have h3:=hPH_add_TPH w
   have hM_nn:0<=M:=by positivity
   nlinarith
 have hA_le:∀ w,qform A w<=M*nSq w:=by
   intro w
   have hTA:=hOpNn u v A hA_nn w
   have h:=hATA_le w
   rw [qform_add] at h
   linarith
 exact ⟨hA_nn,hA_le,hATA_nn,hATA_le⟩
end AnnihilationAndProjection
section RemainderBounds
lemma remainder_bounds {N:ℕ}
   (u v:Fin N->O) (A Target P:Fin N->Fin N->O)
   (a:ℕ->O) (b E M:O)
   (huv:∀ i:Fin N,(u i)^2+(v i)^2=1)
   (ha0:a 0=1)
   (ha_pos:∀ n,0 < a n)
   (ha_anti:∀ n,a (n+1)<=a n)
   (hb:b=1+a 2/2)
   (hM_pos:0 < M)
   (hHasSum_E:HasSum (fun k:ℕ=>a (2*k)) E)
   (hP_def:∀ i j,P i j=Target i j - b*A i j - (a 1+a 3/2)*hOp u v A i j)
   (hHasSum_entry:∀ i j,HasSum (fun n:ℕ=>a n*Tpow u v n A i j) (Target i j))
   (hA_nn:∀ w,0<=qform A w)
   (hA_le:∀ w,qform A w<=M*nSq w)
   (hATA_nn:∀ w,0<=qform (fun i j=>A i j+hOp u v A i j) w)
   (hATA_le:∀ w,qform (fun i j=>A i j+hOp u v A i j) w<=M*nSq w) :
   (∀ w,0<=qform P w)/\(∀ w,qform P w<=(M*(E - b))*nSq w):=by
 let u2:Fin N->O:=fun i=>(u i)^2 - (v i)^2
 let v2:Fin N->O:=fun i=>2*u i*v i
 have huv2:∀ i:Fin N,(u2 i)^2+(v2 i)^2=1:=fun i=>by
   have hi:=huv i
   dsimp only [u2,v2]
   nlinarith
 let T:(Fin N->Fin N->O)->(Fin N->Fin N->O):=hOp u v
 let F:(Fin N->Fin N->O)->(Fin N->Fin N->O):=hOp u2 v2
 let ATA:Fin N->Fin N->O:=fun i j=>A i j+T A i j
 have hT2_split:∀ (Xmat:Fin N->Fin N->O) (i j:Fin N),
     Tpow u v 2 Xmat i j=(Xmat i j+F Xmat i j)/2:=fun Xmat i j=>by
   have hi:=huv i
   have hj:=huv j
   simp only [Tpow,F,hOp,u2,v2]
   have hfac :
       ((u i)^2 - (v i)^2)*((u j)^2 - (v j)^2)+(2*u i*v i)*(2*u j*v j) =
         2*(u i*u j+v i*v j)^2 - ((u i)^2+(v i)^2)*((u j)^2+(v j)^2):=by
     ring
   rw [hfac,hi,hj]
   ring
 have hT3_split:∀ (Xmat:Fin N->Fin N->O) (i j:Fin N),
     Tpow u v 3 Xmat i j=(T Xmat i j+F (T Xmat) i j)/2:=fun Xmat i j=>by
   have hpow:Tpow u v 3 Xmat i j=Tpow u v 2 (T Xmat) i j:=by
     simp only [Tpow,T,hOp]
     ring
   rw [hpow,hT2_split]
 let Ppart:ℕ->Fin N->Fin N->O:=fun K i j =>
   ((a 2/2)*F A i j+(a 3/2)*F (T A) i j) +
     ∑ k ∈ Finset.range K,
       (a (2*(k+2))*Tpow u v (2*(k+2)) A i j +
         a (2*(k+2)+1)*Tpow u v (2*(k+2)+1) A i j)
 have hPpart_eq:∀ K i j,
     Ppart K i j =
       (∑ n ∈ Finset.range (2*K+4),a n*Tpow u v n A i j) -
         b*A i j - (a 1+a 3/2)*T A i j:=by
   intro K i j
   induction K with
   | zero =>
     simp only [Ppart,Finset.range_zero,Finset.sum_empty,add_zero,mul_zero,zero_add]
     have hr4 :
         (∑ n ∈ Finset.range 4,a n*Tpow u v n A i j) =
           a 0*Tpow u v 0 A i j+a 1*Tpow u v 1 A i j +
           a 2*Tpow u v 2 A i j+a 3*Tpow u v 3 A i j:=by
       simp [Finset.sum_range_succ,add_assoc]
     rw [hr4,Tpow_zero,Tpow_succ,Tpow_zero,hT2_split,hT3_split,ha0,hb]
     change (a 2/2)*F A i j+(a 3/2)*F (T A) i j =
       1*A i j+a 1*T A i j+a 2*((A i j+F A i j)/2) +
         a 3*((T A i j+F (T A) i j)/2) - (1+a 2/2)*A i j -
         (a 1+a 3/2)*T A i j
     ring
   | succ K ih =>
     have hstep:2*(K+1)+4=(2*K+4)+1+1:=by omega
     have hidx1:2*K+4=2*(K+2):=by omega
     have hidx2:2*K+4+1=2*(K+2)+1:=by omega
     dsimp only [Ppart] at ih ⊢
     rw [Finset.sum_range_succ,hstep,Finset.sum_range_succ,Finset.sum_range_succ,hidx1,hidx2]
     rw [hidx1] at ih
     linarith
 have hPpart_bounds:∀ (K:ℕ) (w:Fin N->O),
     0<=qform (Ppart K) w/\qform (Ppart K) w<=(M*(E - b))*nSq w:=by
   intro K w
   have hhead :
       0<=qform (fun i j=>(a 2/2)*F A i j+(a 3/2)*F (T A) i j) w /\
       qform (fun i j=>(a 2/2)*F A i j+(a 3/2)*F (T A) i j) w <=
         (a 2/2)*M*nSq w:=by
     have hrew :
         (fun i j=>(a 2/2)*F A i j+(a 3/2)*F (T A) i j) =
           (fun i j=>((a 2 - a 3)/2)*F A i j+(a 3/2)*F ATA i j):=by
       funext i j
       simp only [F,hOp,ATA]
       ring
     rw [hrew,qform_add,qform_smul,qform_smul]
     have hdiff_nn:0<=(a 2 - a 3)/2:=by linarith [ha_anti 2]
     have ha3_nn:0<=a 3/2:=by linarith [ha_pos 3]
     have hFA_nn:0<=qform (F A) w:=hOpNn u2 v2 A hA_nn w
     have hFATA_nn:0<=qform (F ATA) w:=hOpNn u2 v2 ATA hATA_nn w
     have hFA_le:qform (F A) w<=M*nSq w :=
       hadamardOp_le_smul u2 v2 A M huv2 hA_le w
     have hFATA_le:qform (F ATA) w<=M*nSq w :=
       hadamardOp_le_smul u2 v2 ATA M huv2 hATA_le w
     constructor <;> nlinarith
   have hpair:∀ k:ℕ,
       0<=qform (fun i j =>
         a (2*(k+2))*Tpow u v (2*(k+2)) A i j +
           a (2*(k+2)+1)*Tpow u v (2*(k+2)+1) A i j) w /\
       qform (fun i j =>
         a (2*(k+2))*Tpow u v (2*(k+2)) A i j +
           a (2*(k+2)+1)*Tpow u v (2*(k+2)+1) A i j) w <=
         a (2*(k+2))*M*nSq w:=by
     intro k
     set idx:ℕ:=2*(k+2)
     have hrew :
         (fun i j=>a idx*Tpow u v idx A i j+a (idx+1)*Tpow u v (idx+1) A i j) =
           (fun i j=>(a idx - a (idx+1))*Tpow u v idx A i j +
             a (idx+1)*Tpow u v idx ATA i j):=by
       funext i j
       simp only [Tpow,ATA,T,hOp,pow_succ]
       ring
     rw [hrew,qform_add,qform_smul,qform_smul]
     have hdiff_nn:0<=a idx - a (idx+1):=by linarith [ha_anti idx]
     have ha1_nn:0<=a (idx+1):=le_of_lt (ha_pos (idx+1))
     have h1_nn:0<=qform (Tpow u v idx A) w:=Tpow_nonneg u v A hA_nn idx w
     have h2_nn:0<=qform (Tpow u v idx ATA) w:=Tpow_nonneg u v ATA hATA_nn idx w
     have h1_le:qform (Tpow u v idx A) w<=M*nSq w :=
       Tpow_le_smul u v A M huv hA_le idx w
     have h2_le:qform (Tpow u v idx ATA) w<=M*nSq w :=
       Tpow_le_smul u v ATA M huv hATA_le idx w
     constructor <;> nlinarith
   have hqP :
       qform (Ppart K) w =
         qform (fun i j=>(a 2/2)*F A i j+(a 3/2)*F (T A) i j) w +
         ∑ k ∈ Finset.range K,
           qform (fun i j =>
             a (2*(k+2))*Tpow u v (2*(k+2)) A i j +
               a (2*(k+2)+1)*Tpow u v (2*(k+2)+1) A i j) w:=by
     dsimp only [Ppart]
     rw [qform_add,qform_finset_sum]
   rw [hqP]
   constructor
   . exact add_nonneg hhead.1 (Finset.sum_nonneg fun k _=>(hpair k).1)
   . have hsum_le :
         (∑ k ∈ Finset.range K,
           qform (fun i j =>
             a (2*(k+2))*Tpow u v (2*(k+2)) A i j +
               a (2*(k+2)+1)*Tpow u v (2*(k+2)+1) A i j) w) <=
         (∑ k ∈ Finset.range K,a (2*(k+2)))*M*nSq w:=by
       calc
         _<=∑ k ∈ Finset.range K,a (2*(k+2))*M*nSq w :=
               Finset.sum_le_sum fun k _=>(hpair k).2
         _=(∑ k ∈ Finset.range K,a (2*(k+2)))*M*nSq w:=by
               rw [Finset.sum_mul,Finset.sum_mul]
     have hcoeff_le:a 2/2+∑ k ∈ Finset.range K,a (2*(k+2))<=E - b:=by
       have htot :
           b+(a 2/2+∑ k ∈ Finset.range K,a (2*(k+2))) =
             ∑ k ∈ Finset.range (K+2),a (2*k):=by
         have hshift:∀ n:ℕ,
             ∑ k ∈ Finset.range (n+2),a (2*k) =
               a 0+a 2+∑ k ∈ Finset.range n,a (2*(k+2)):=by
           intro n
           induction n with
           | zero=>simp [Finset.sum_range_succ]
           | succ n ihn =>
             rw [show n+1+2=(n+2)+1 by omega,Finset.sum_range_succ,ihn,
               Finset.sum_range_succ]
             ring
         rw [hshift K,hb,ha0]
         ring
       have hleE:∑ k ∈ Finset.range (K+2),a (2*k)<=E :=
         sum_le_hasSum (Finset.range (K+2)) (fun k _=>le_of_lt (ha_pos (2*k))) hHasSum_E
       linarith
     have hMnorm_nn:0<=M*nSq w :=
       mul_nonneg (le_of_lt hM_pos) (Finset.sum_nonneg fun i _=>sq_nonneg _)
     have hmul:=mul_le_mul_of_nonneg_right hcoeff_le hMnorm_nn
     nlinarith
 have hP_tendsto:∀ i j:Fin N,
     Filter.Tendsto (fun K:ℕ=>Ppart K i j) Filter.atTop (nhds (P i j)):=by
   intro i j
   have hnat :
       Filter.Tendsto (fun n:ℕ=>∑ k ∈ Finset.range n,a k*Tpow u v k A i j)
         Filter.atTop (nhds (Target i j)) :=
     (hHasSum_entry i j).tendsto_sum_nat
   have hmono:Filter.Tendsto (fun K:ℕ=>2*K+4) Filter.atTop Filter.atTop:=by
     refine Filter.tendsto_atTop.mpr fun n=>Filter.eventually_atTop.mpr ⟨n,fun K hK=>by omega⟩
   have hsub :=
     ((hnat.comp hmono).sub (tendsto_const_nhds (x:=b*A i j))).sub
       (tendsto_const_nhds (x:=(a 1+a 3/2)*T A i j))
   rw [hP_def i j]
   exact hsub.congr fun K=>(hPpart_eq K i j).symm
 have hqP_tendsto:∀ w:Fin N->O,
     Filter.Tendsto (fun K:ℕ=>qform (Ppart K) w) Filter.atTop (nhds (qform P w)):=by
   intro w
   simp only [qform]
   refine tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _ => ?_
   exact (tendsto_const_nhds.mul (hP_tendsto i j)).mul tendsto_const_nhds
 exact ⟨fun w=>ge_of_tendsto' (hqP_tendsto w) (fun K=>(hPpart_bounds K w).1),
        fun w=>le_of_tendsto' (hqP_tendsto w) (fun K=>(hPpart_bounds K w).2)⟩
end RemainderBounds
section ParityCertificates
lemma parity_cert (d:ℕ) (hd8:8<=d) (hd30:d < 30)
   (h15:d≠15) (h16:d≠16) (h21:d≠21) (h23:d≠23) :
   let N:ℕ:=d*(d+3)/2+2
   let D:O:=(d:O)+3
   let B:O:=4*((d:O)+2)/(d:O)
   let c:O:=B/D
   let b:O:=1+3*c^2/16
   let M:O:=(N:O)*(1+2/(d:O))
   ∃ (k:ℕ) (r1 r2 r3:O),
     0 < r1/\0 < r2/\0 < r3 /\
     (N - 1) % 2=k % 2 /\
     D<=r1^2 /\
     r2^2<=D - B /\
     r3^2<=D+B /\
     (k:O) < (N:O)*b/r1 - D/r2 /\
     ((N:O) - M)*b/r1+(M/2 - D)/r2+(M/2)/r3 < (k:O)+2:=by
 interval_cases d
 . exact ⟨9,3317/1000,2449/1000,4000/1000,by norm_num⟩
 . exact ⟨11,3465/1000,2666/1000,4109/1000,by norm_num⟩
 . exact ⟨14,3606/1000,2863/1000,4219/1000,by norm_num⟩
 . exact ⟨16,3742/1000,3045/1000,4327/1000,by norm_num⟩
 . exact ⟨19,3873/1000,3214/1000,4434/1000,by norm_num⟩
 . exact ⟨21,4001/1000,3374/1000,4540/1000,by norm_num⟩
 . exact ⟨24,4124/1000,3525/1000,4644/1000,by norm_num⟩
 . contradiction
 . contradiction
 . exact ⟨33,4473/1000,3940/1000,4946/1000,by norm_num⟩
 . exact ⟨36,4583/1000,4068/1000,5044/1000,by norm_num⟩
 . exact ⟨40,4691/1000,4192/1000,5140/1000,by norm_num⟩
 . exact ⟨43,4796/1000,4312/1000,5234/1000,by norm_num⟩
 . contradiction
 . exact ⟨50,5001/1000,4542/1000,5418/1000,by norm_num⟩
 . contradiction
 . exact ⟨57,5197/1000,4760/1000,5597/1000,by norm_num⟩
 . exact ⟨61,5292/1000,4866/1000,5685/1000,by norm_num⟩
 . exact ⟨64,5386/1000,4969/1000,5771/1000,by norm_num⟩
 . exact ⟨68,5478/1000,5069/1000,5856/1000,by norm_num⟩
 . exact ⟨71,5568/1000,5168/1000,5940/1000,by norm_num⟩
 . exact ⟨75,5657/1000,5265/1000,6022/1000,by norm_num⟩
end ParityCertificates
theorem exclude_parity :
   ∀ d:ℕ,8<=d->d < 30->d≠15->d≠16->d≠21->d≠23 ->
   ∀ X:Finset (Fin d->O),X.card=d*(d+3)/2+2 ->
   ∀ u v:(Fin d->O)->O,
   (∀ x ∈ X,dotProduct x x=1) ->
   (∀ i:Fin d,∑ x ∈ X,x i=0) ->
   (∀ i j:Fin d,∑ x ∈ X,x i*x j=(X.card:O)/d*OMA.S_arxiv_2609_31689.kronecker i j) ->
   (∀ x ∈ X,u x^2+v x^2=1) ->
   (∀ x ∈ X,∀ y ∈ X,y≠x ->
     (1+((d:O)+2)*dotProduct x y)^2*(d:O) =
       (d:O)*(d+3) - 4*((d:O)+2)*(u x*u y+v x*v y)) ->
   (∀ x ∈ X,∑ y ∈ X,(u x*u y+v x*v y)=0) ->
   (∀ x ∈ X,∀ i:Fin d,∑ y ∈ X,y i*(u x*u y+v x*v y)=0) ->
   (∀ x ∈ X,∀ i j:Fin d,∑ y ∈ X,y i*y j*(u x*u y+v x*v y)=0)->False:=by
 intro d hd8 hd30 h15 h16 h21 h23 X hXcard uFun vFun
   hx_norm hx_1 hx_2 huv_norm hA_sq hZ_0 hZ_1 hZ_2
 set N:ℕ:=d*(d+3)/2+2 with hN_def
 have hN_pos:0 < N:=by omega
 have hN_real_pos:(0:O) < (N:O):=by exact_mod_cast hN_pos
 have hd_real_pos:(0:O) < (d:O):=by positivity
 have hd_real_ge8:(8:O)<=(d:O):=by exact_mod_cast hd8
 have hN_real_eq:(N:O)=(d:O)*((d:O)+3)/2+2:=by
   have heven:2 ∣ d*(d+3):=by
     rcases Nat.even_or_odd d with ⟨k,rfl⟩ | ⟨k,rfl⟩
     . exact ⟨k*(k+k+3),by ring⟩
     . exact ⟨(2*k+1)*(k+2),by ring⟩
   have hmul:2*(d*(d+3)/2)=d*(d+3):=Nat.mul_div_cancel' heven
   have hmulR:(2:O)*((d*(d+3)/2:ℕ):O)=(d:O)*((d:O)+3):=by
     exact_mod_cast hmul
   rw [hN_def]
   push_cast
   linarith
 let e:Fin N ≃ {x // x ∈ X}:=(X.equivFinOfCardEq hXcard).symm
 let pt:Fin N->(Fin d->O):=fun i=>(e i).val
 have hpt_mem:∀ i:Fin N,pt i ∈ X:=fun i=>(e i).property
 have hpt_inj:Function.Injective pt:=fun i j hij=>e.injective (Subtype.ext hij)
 have hsum_X:∀ F:(Fin d->O)->O,(∑ i:Fin N,F (pt i))=∑ x ∈ X,F x:=by
   intro F
   rw [<- Finset.sum_attach X F]
   exact Fintype.sum_equiv e (fun i=>F (pt i)) (fun x=>F x.val) (fun _=>rfl)
 let u:Fin N->O:=fun i=>uFun (pt i)
 let v:Fin N->O:=fun i=>vFun (pt i)
 have huv:∀ i:Fin N,(u i)^2+(v i)^2=1:=fun i=>huv_norm (pt i) (hpt_mem i)
 have hpt_norm:∀ i:Fin N,dotProduct (pt i) (pt i)=1:=fun i=>hx_norm (pt i) (hpt_mem i)
 have hpt_1:∀ α : Fin d,∑ i:Fin N,pt i α = 0:=fun α => by
   rw [hsum_X (fun x=>x α)]
   exact hx_1 α
 have hpt_2:∀ α β : Fin d,
     ∑ i:Fin N,pt i α * pt i β =
       (N:O)/(d:O)*OMA.S_arxiv_2609_31689.kronecker α β := fun α β => by
   rw [hsum_X (fun x=>x α * x β),hx_2 α β,hXcard]
 have huv_0:(∑ i:Fin N,u i=0)/\(∑ i:Fin N,v i=0):=by
   have h:=uv_annihilate_of_Z u v (fun _=>1) fun i=>by
     simp only [one_mul]
     rw [hsum_X (fun y=>u i*uFun y+v i*vFun y)]
     exact hZ_0 (pt i) (hpt_mem i)
   simpa only [one_mul] using h
 have huv_1:∀ α : Fin d,
     (∑ i:Fin N,pt i α * u i=0)/\(∑ i:Fin N,pt i α * v i=0):=fun α =>
   uv_annihilate_of_Z u v (fun i=>pt i α) fun i=>by
     rw [hsum_X (fun y=>y α * (u i*uFun y+v i*vFun y))]
     exact hZ_1 (pt i) (hpt_mem i) α
 have huv_2:∀ α β : Fin d,
     (∑ i:Fin N,pt i α * pt i β * u i=0)/\(∑ i:Fin N,pt i α * pt i β * v i=0) :=
   fun α β => uv_annihilate_of_Z u v (fun i=>pt i α * pt i β) fun i=>by
     rw [hsum_X (fun y=>y α * y β * (u i*uFun y+v i*vFun y))]
     exact hZ_2 (pt i) (hpt_mem i) α β
 set D:O:=(d:O)+3 with hD_def
 set B:O:=4*((d:O)+2)/(d:O) with hB_def
 set c:O:=B/D with hc_def
 set s:O:=Real.sqrt D with hs_def
 set M:O:=(N:O)*(1+2/(d:O)) with hM_def
 have hD_pos:0 < D:=by linarith
 have hB_pos:0 < B:=by positivity
 have hDB_pos:0 < D - B:=by
   rw [hD_def,hB_def]
   have hnum:0 < (d:O)^2 - (d:O) - 8:=by nlinarith only [hd_real_ge8]
   have heq:(d:O)+3 - 4*((d:O)+2)/(d:O)=((d:O)^2 - (d:O) - 8)/(d:O):=by
     field_simp
     ring
   rw [heq]
   exact div_pos hnum hd_real_pos
 have hDplusB_pos:0 < D+B:=by linarith
 have hc_pos:0 < c:=div_pos hB_pos hD_pos
 have hc_lt_one:c < 1:=by
   rw [hc_def,div_lt_one hD_pos]
   linarith
 have hs_pos:0 < s:=Real.sqrt_pos.mpr hD_pos
 have hM_pos:0 < M:=by positivity
 set lam:O:=D/Real.sqrt (D - B) with hlam_def
 let a:ℕ->O:=fun n=>g n*c^n
 have ha_pos:∀ n,0 < a n:=fun n=>mul_pos (g_pos n) (pow_pos hc_pos n)
 have ha_anti:∀ n,a (n+1)<=a n:=fun n=>by
   simp only [a,pow_succ]
   have hgn:g (n+1)<=g n:=g_antitone_step n
   have hgn_pos:0 < g (n+1):=g_pos (n+1)
   have hcn_pos:0 < c^n:=pow_pos hc_pos n
   have h1:g (n+1)*c<=g (n+1):=by nlinarith only [hgn_pos,hc_lt_one]
   have h2:g (n+1)*c<=g n:=by linarith only [h1,hgn]
   have h3:g (n+1)*(c^n*c)=(g (n+1)*c)*c^n:=by ring
   rw [h3]
   exact mul_le_mul_of_nonneg_right h2 (le_of_lt hcn_pos)
 have ha_vals:a 0=1/\a 1=c/2/\a 2=3*c^2/8/\a 3=5*c^3/16:=by
   rcases g_vals with ⟨hg0,hg1,hg2,hg3⟩
   refine ⟨?_,?_,?_,?_⟩ <;> simp only [a,hg0,hg1,hg2,hg3] <;> ring
 set b:O:=1+a 2/2 with hb_def
 have hb_eq:b=1+3*c^2/16:=by
   rw [hb_def,ha_vals.2.2.1]
   ring
 have hb_pos:0 < b:=by
   rw [hb_eq]
   positivity
 set E:O:=(1/Real.sqrt (1 - c)+1/Real.sqrt (1+c))/2 with hE_def
 have hHasSum_E:HasSum (fun k:ℕ=>a (2*k)) E:=hasSum_even_g_mul_pow hc_pos hc_lt_one
 have hE_gt_b:b < E:=by
   have hle:(∑ k ∈ Finset.range 2,a (2*k))<=E :=
     sum_le_hasSum (Finset.range 2) (fun k _=>le_of_lt (ha_pos (2*k))) hHasSum_E
   have hsum2:(∑ k ∈ Finset.range 2,a (2*k))=a 0+a 2:=by
     simp [Finset.sum_range_succ]
   have ha2_pos:0 < a 2:=ha_pos 2
   linarith [ha_vals.1]
 set m:O:=M*(E - b) with hm_def
 have hm_pos:0 < m:=mul_pos hM_pos (sub_pos.mpr hE_gt_b)
 let A:Fin N->Fin N->O:=fun i j=>1+((d:O)+2)*dotProduct (pt i) (pt j)
 let Z:Fin N->Fin N->O:=fun i j=>u i*u j+v i*v j
 let Sint:Fin N->Fin N->ℤ:=fun i j=>if i=j then 0 else if A i j < 0 then -1 else 1
 let S:Fin N->Fin N->O:=fun i j=>(Sint i j:O)
 let Target:Fin N->Fin N->O:=fun i j=>s*(S i j+if i=j then lam else 0)
 let P:Fin N->Fin N->O:=fun i j =>
   Target i j - b*A i j - (a 1+a 3/2)*hOp u v A i j
 obtain ⟨hA_nn,hA_le,hATA_nn,hATA_le⟩ :=
   ata_bounds hN_real_pos hd_real_pos pt u v hpt_1 hpt_2 huv huv_0 huv_1 huv_2
 have hZ_abs_le_one:∀ i j:Fin N,|Z i j| <= 1:=by
   intro i j
   have hsq:(Z i j)^2<=1:=by
     have hi:=huv i
     have hj:=huv j
     have hlag :
         (u i*u j+v i*v j)^2+(u i*v j - v i*u j)^2 =
           ((u i)^2+(v i)^2)*((u j)^2+(v j)^2):=by
       ring
     dsimp only [Z]
     nlinarith only [hi,hj,hlag,sq_nonneg (u i*v j - v i*u j)]
   exact abs_le.mpr ⟨by nlinarith only [hsq],by nlinarith only [hsq]⟩
 have hHasSum_entry:∀ i j:Fin N,
     HasSum (fun n:ℕ=>a n*Tpow u v n A i j) (Target i j):=by
   intro i j
   have hterm :
       (fun n:ℕ=>a n*Tpow u v n A i j) =
         (fun n:ℕ=>(g n*(c*Z i j)^n)*A i j):=by
     funext n
     simp only [a,Tpow,Z]
     rw [mul_pow]
     ring
   rw [hterm]
   have hcz : |c*Z i j| < 1:=by
     rw [abs_mul,abs_of_pos hc_pos]
     calc
       c * |Z i j| <= c*1:=mul_le_mul_of_nonneg_left (hZ_abs_le_one i j) (le_of_lt hc_pos)
       _=c:=mul_one c
       _ < 1:=hc_lt_one
   have hs0:=(hasSum_g_mul_pow hcz).mul_right (A i j)
   suffices hval:1/Real.sqrt (1 - c*Z i j)*A i j=Target i j by
     rwa [<- hval]
   dsimp only [Target]
   by_cases hij:i=j
   . subst hij
     have hZii:Z i i=1:=by
       dsimp only [Z]
       rw [<- sq,<- sq]
       exact huv i
     have hAii:A i i=D:=by
       simp only [A,hpt_norm i,D]
       ring
     have hSii:S i i=0:=by simp [S,Sint]
     rw [hZii,mul_one,hAii,hSii,if_pos rfl,zero_add,hlam_def,hs_def]
     have h1mc:1 - c=(D - B)/D:=by
       rw [hc_def]
       field_simp
     rw [h1mc,Real.sqrt_div (le_of_lt hDB_pos)]
     have hsqD_ne:Real.sqrt D≠0:=ne_of_gt (Real.sqrt_pos.mpr hD_pos)
     have hsqDB_ne:Real.sqrt (D - B)≠0:=ne_of_gt (Real.sqrt_pos.mpr hDB_pos)
     field_simp
   . have hpt_ne:pt j≠pt i:=fun h=>hij (hpt_inj h).symm
     have hAsq:=hA_sq (pt i) (hpt_mem i) (pt j) (hpt_mem j) hpt_ne
     have hAsq':(A i j)^2=D*(1 - c*Z i j):=by
       have h1:(A i j)^2*(d:O)=(d:O)*D - 4*((d:O)+2)*Z i j:=by
         simpa only [A,Z,D,u,v] using hAsq
       have hd_ne:(d:O)≠0:=ne_of_gt hd_real_pos
       have hD_ne:D≠0:=ne_of_gt hD_pos
       rw [hc_def,hB_def]
       apply mul_right_cancel₀ hd_ne
       rw [h1]
       field_simp
     have h1mcz_pos:0 < 1 - c*Z i j:=by
       linarith only [(abs_lt.mp hcz).2]
     have hrad_pos:0 < s*Real.sqrt (1 - c*Z i j) :=
       mul_pos hs_pos (Real.sqrt_pos.mpr h1mcz_pos)
     have hrad_sq:(s*Real.sqrt (1 - c*Z i j))^2=(A i j)^2:=by
       rw [hAsq',mul_pow,hs_def,Real.sq_sqrt (le_of_lt hD_pos),
         Real.sq_sqrt (le_of_lt h1mcz_pos)]
     have hS_eq:S i j+(if i=j then lam else 0)=if A i j < 0 then -1 else 1:=by
       simp [S,Sint,hij]
     rw [hS_eq]
     have hsq_ne:Real.sqrt (1 - c*Z i j)≠0:=ne_of_gt (Real.sqrt_pos.mpr h1mcz_pos)
     split_ifs with hlt
     . have hA_eq:A i j = -(s*Real.sqrt (1 - c*Z i j)):=by
         nlinarith only [hrad_pos,hrad_sq,hlt]
       rw [hA_eq]
       field_simp
     . push Not at hlt
       have hA_eq:A i j=s*Real.sqrt (1 - c*Z i j):=by
         nlinarith only [hrad_pos,hrad_sq,hlt]
       rw [hA_eq]
       field_simp
 obtain ⟨hP0,hPm⟩:=remainder_bounds u v A Target P a b E M huv ha_vals.1 ha_pos ha_anti
   hb_def hM_pos hHasSum_E (fun _ _=>rfl) hHasSum_entry hA_nn hA_le hATA_nn hATA_le
 have hPsym:∀ i j:Fin N,P i j=P j i:=by
   intro i j
   have hA_sym:A i j=A j i:=by
     simp only [A,dotProduct]
     congr 2
     refine Finset.sum_congr rfl fun α _=>mul_comm _ _
   have hS_sym:S i j=S j i:=by
     simp only [S,Sint,hA_sym,eq_comm]
   have hTA_sym:hOp u v A i j=hOp u v A j i:=by
     simp only [hOp,hA_sym]
     ring
   simp only [P,Target,hS_sym,hA_sym,hTA_sym,eq_comm]
 obtain ⟨i0,hi0_lo,hi0_hi⟩:=exists_row_sum_between hN_pos P m hm_pos hPsym hP0 hPm
 let y:ℤ:=∑ j:Fin N,Sint i0 j
 have hrow_A:∑ j:Fin N,A i0 j=(N:O):=by
   simp only [A,dotProduct,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one,<- Finset.mul_sum]
   have hzero:(∑ j:Fin N,∑ α : Fin d,pt i0 α * pt j α)=0:=by
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun α _ => ?_
     rw [<- Finset.mul_sum,hpt_1 α,mul_zero]
   rw [hzero,mul_zero,add_zero]
 have hrow_TA:∑ j:Fin N,hOp u v A i0 j=0:=by
   have hrew:∀ j:Fin N,
       hOp u v A i0 j =
         (u i0*u j+v i0*v j) +
           ((d:O)+2)*∑ α : Fin d,pt i0 α * (pt j α * (u i0*u j+v i0*v j)):=by
     intro j
     simp only [hOp,A,dotProduct,Finset.mul_sum]
     rw [mul_add,mul_one,Finset.mul_sum]
     congr 1
     refine Finset.sum_congr rfl fun α _=>by ring
   simp_rw [hrew,Finset.sum_add_distrib,<- Finset.mul_sum]
   have h2:∑ j:Fin N,∑ α : Fin d,pt i0 α * (pt j α * (u i0*u j+v i0*v j))=0:=by
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun α _ => ?_
     rw [<- Finset.mul_sum]
     have h3:∑ j:Fin N,pt j α * (u i0*u j+v i0*v j)=0:=by
       rw [hsum_X (fun x=>x α * (u i0*uFun x+v i0*vFun x))]
       exact hZ_1 (pt i0) (hpt_mem i0) α
     rw [h3,mul_zero]
   rw [huv_0.1,huv_0.2,h2]
   ring
 have hrow_P:∑ j:Fin N,P i0 j=s*((y:O)+lam) - b*(N:O):=by
   simp only [P,Target,Finset.sum_sub_distrib,<- Finset.mul_sum,hrow_A,hrow_TA,mul_zero,
     sub_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
   have hSy:(∑ j:Fin N,S i0 j)=(y:O):=by
     simp [S,y]
   rw [hSy]
 rw [hrow_P] at hi0_lo hi0_hi
 have hy_parity:∃ t:ℤ,y=(N:ℤ) - 1 - 2*t:=by
   let ind:Fin N->ℤ:=fun j=>if j=i0 then 0 else if A i0 j < 0 then 1 else 0
   refine ⟨∑ j:Fin N,ind j,?_⟩
   have hsum:y+2*∑ j:Fin N,ind j=(N:ℤ) - 1:=by
     simp only [y,Finset.mul_sum,<- Finset.sum_add_distrib]
     have hptwise:∀ j:Fin N,Sint i0 j+2*ind j=if j=i0 then 0 else 1:=by
       intro j
       by_cases hji:j=i0
       . subst hji
         simp [Sint,ind]
       . have hij:i0≠j:=fun h=>hji h.symm
         simp only [Sint,ind,hij,hji,↓reduceIte]
         split_ifs <;> ring
     simp_rw [hptwise]
     have hcard :
         (∑ j:Fin N,if j=i0 then (0:ℤ) else 1) =
           (∑ _j:Fin N,(1:ℤ)) - (∑ j:Fin N,if j=i0 then (1:ℤ) else 0):=by
       rw [<- Finset.sum_sub_distrib]
       refine Finset.sum_congr rfl fun j _=>by split_ifs <;> ring
     rw [hcard]
     simp
   linarith
 have hy_lo:(N:O)*b/Real.sqrt D - D/Real.sqrt (D - B)<=(y:O):=by
   have h1:(N:O)*b/s<=(y:O)+lam:=by
     rw [div_le_iff₀ hs_pos]
     linarith only [hi0_lo]
   rw [hs_def,hlam_def] at h1
   linarith only [h1]
 have hy_hi :
     (y:O) <=
       ((N:O) - M)*b/Real.sqrt D +
       (M/2 - D)/Real.sqrt (D - B) +
       (M/2)/Real.sqrt (D+B):=by
   have h1:(y:O)+lam<=(b*(N:O)+M*(E - b))/s:=by
     rw [le_div_iff₀ hs_pos]
     rw [hm_def] at hi0_hi
     linarith
   have hEs:E/s=(1/Real.sqrt (D - B)+1/Real.sqrt (D+B))/2:=by
     rw [hE_def,hs_def]
     have h1mc:1 - c=(D - B)/D:=by
       rw [hc_def]
       field_simp
     have h1pc:1+c=(D+B)/D:=by
       rw [hc_def]
       field_simp
     rw [h1mc,h1pc,Real.sqrt_div (le_of_lt hDB_pos),Real.sqrt_div (le_of_lt hDplusB_pos)]
     have hsqD_ne:Real.sqrt D≠0:=ne_of_gt (Real.sqrt_pos.mpr hD_pos)
     have hsqDB_ne:Real.sqrt (D - B)≠0:=ne_of_gt (Real.sqrt_pos.mpr hDB_pos)
     have hsqDpB_ne:Real.sqrt (D+B)≠0:=ne_of_gt (Real.sqrt_pos.mpr hDplusB_pos)
     field_simp
   have halg :
       (b*(N:O)+M*(E - b))/s - lam =
         ((N:O) - M)*b/Real.sqrt D +
         (M/2 - D)/Real.sqrt (D - B) +
         (M/2)/Real.sqrt (D+B):=by
     have hstep1 :
         (b*(N:O)+M*(E - b))/s - lam =
           ((N:O) - M)*b/s+M*(E/s) - lam:=by
       ring
     rw [hstep1,hEs,hs_def,hlam_def]
     ring
   linarith
 obtain ⟨k,r1,r2,r3,hr1_pos,hr2_pos,hr3_pos,hk_par,hr1_sq,hr2_sq,hr3_sq,hk_lo,hk_hi⟩ :=
   parity_cert d hd8 hd30 h15 h16 h21 h23
 have hsqrt1:Real.sqrt D<=r1:=Real.sqrt_le_iff.mpr ⟨le_of_lt hr1_pos,hr1_sq⟩
 have hsqrt2:r2<=Real.sqrt (D - B):=Real.le_sqrt_of_sq_le hr2_sq
 have hsqrt3:r3<=Real.sqrt (D+B):=Real.le_sqrt_of_sq_le hr3_sq
 have hinv1:1/r1<=1/Real.sqrt D :=
   one_div_le_one_div_of_le (Real.sqrt_pos.mpr hD_pos) hsqrt1
 have hinv2:1/Real.sqrt (D - B)<=1/r2 :=
   one_div_le_one_div_of_le hr2_pos hsqrt2
 have hinv3:1/Real.sqrt (D+B)<=1/r3 :=
   one_div_le_one_div_of_le hr3_pos hsqrt3
 have hNM_le:(N:O) - M<=0:=by
   rw [hM_def]
   have h2:0<=(N:O)*(2/(d:O)):=by positivity
   linarith
 have hMD_ge:0<=M/2 - D:=by
   rw [hM_def,hD_def,hN_real_eq]
   have hmul :
       (((d:O)*((d:O)+3)/2+2)*(1+2/(d:O))/2 - ((d:O)+3))*(4*(d:O)) =
         (d:O)^3+(d:O)^2 - 2*(d:O)+8:=by
     field_simp
     ring
   have hpoly:0<=(d:O)^3+(d:O)^2 - 2*(d:O)+8:=by nlinarith only [hd_real_ge8]
   nlinarith only [hmul,hpoly,hd_real_pos]
 have hNb_nn:0<=(N:O)*b:=mul_nonneg (le_of_lt hN_real_pos) (le_of_lt hb_pos)
 have hL_mono :
     (N:O)*b/r1 - D/r2<=(N:O)*b/Real.sqrt D - D/Real.sqrt (D - B):=by
   have h1:(N:O)*b*(1/r1)<=(N:O)*b*(1/Real.sqrt D) :=
     mul_le_mul_of_nonneg_left hinv1 hNb_nn
   have h2:D*(1/Real.sqrt (D - B))<=D*(1/r2) :=
     mul_le_mul_of_nonneg_left hinv2 (le_of_lt hD_pos)
   simp only [mul_one_div] at h1 h2
   linarith only [h1,h2]
 have hU_mono :
     ((N:O) - M)*b/Real.sqrt D+(M/2 - D)/Real.sqrt (D - B)+(M/2)/Real.sqrt (D+B) <=
       ((N:O) - M)*b/r1+(M/2 - D)/r2+(M/2)/r3:=by
   have h1:((N:O) - M)*b*(1/Real.sqrt D)<=((N:O) - M)*b*(1/r1) :=
     mul_le_mul_of_nonpos_left hinv1 (mul_nonpos_of_nonpos_of_nonneg hNM_le (le_of_lt hb_pos))
   have h2:(M/2 - D)*(1/Real.sqrt (D - B))<=(M/2 - D)*(1/r2) :=
     mul_le_mul_of_nonneg_left hinv2 hMD_ge
   have h3:(M/2)*(1/Real.sqrt (D+B))<=(M/2)*(1/r3) :=
     mul_le_mul_of_nonneg_left hinv3 (by linarith only [hM_pos])
   simp only [mul_one_div] at h1 h2 h3
   linarith only [h1,h2,h3]
 have hk_lt_y_R:(k:O) < (y:O):=by
   rw [hb_eq] at hL_mono hy_lo
   linarith only [hk_lo,hL_mono,hy_lo]
 have hy_lt_k2_R:(y:O) < (k:O)+2:=by
   rw [hb_eq] at hU_mono hy_hi
   linarith only [hk_hi,hU_mono,hy_hi]
 have hk_lt_y:(k:ℤ) < y:=by exact_mod_cast hk_lt_y_R
 have hy_lt_k2:y < (k:ℤ)+2:=by exact_mod_cast hy_lt_k2_R
 have hk_par':(N - 1) % 2=k % 2:=hk_par
 rcases hy_parity with ⟨t,ht⟩
 omega
end S4D.PartB

open Finset
namespace S4D.Engine
lemma exAng {u v:O} (h:u^2+v^2=1) :
   ∃ θ : O,Real.cos θ = u/\Real.sin θ = v:=by
 have hu_le:u<=1:=by nlinarith [sq_nonneg v]
 have hu_ge : -1<=u:=by nlinarith [sq_nonneg v]
 have h1u:1 - u^2=v^2:=by linarith
 by_cases hv:0<=v
 . refine ⟨Real.arccos u,Real.cos_arccos hu_ge hu_le,?_⟩
   rw [Real.sin_arccos,h1u,Real.sqrt_sq hv]
 . refine ⟨-Real.arccos u,?_,?_⟩
   . rw [Real.cos_neg,Real.cos_arccos hu_ge hu_le]
   . rw [Real.sin_neg,Real.sin_arccos,h1u,Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge hv)]
     ring
noncomputable def delta (M_half:ℕ):O:=Real.pi/M_half
def iCl (M_half k:ℕ) (t:O):Prop :=
 ∃ m:ℤ,(k:O)*delta M_half<=t - 2*Real.pi*(m:O) /\
   t - 2*Real.pi*(m:O)<=((k+1:ℕ):O)*delta M_half
lemma delta_pos {M_half:ℕ} (hM:0 < M_half):0 < delta M_half:=by
 unfold delta
 exact div_pos Real.pi_pos (Nat.cast_pos.mpr hM)
lemma tpMd {M_half:ℕ} (hM:0 < M_half) :
   2*Real.pi=((2*M_half:ℕ):O)*delta M_half:=by
 unfold delta
 have hM':(M_half:O)≠0:=Nat.cast_ne_zero.mpr hM.ne'
 push_cast
 field_simp
lemma exists_inCell {M_half:ℕ} (hM:0 < M_half) (t:O) :
   ∃ k < 2*M_half,iCl M_half k t:=by
 have h2pi:0 < 2*Real.pi:=by positivity
 have hd:0 < delta M_half:=delta_pos hM
 let m:ℤ := ⌊t/(2*Real.pi)⌋
 let r:O:=t - 2*Real.pi*(m:O)
 have hr0:0<=r:=by
   have hm:=Int.floor_le (t/(2*Real.pi))
   have hmul:(m:O)*(2*Real.pi)<=t:=(le_div_iff₀ h2pi).mp hm
   dsimp only [r];linarith
 have hr1:r < 2*Real.pi:=by
   have hm:=Int.lt_floor_add_one (t/(2*Real.pi))
   have hmul:t < ((m:O)+1)*(2*Real.pi):=(div_lt_iff₀ h2pi).mp hm
   dsimp only [r];linarith
 let k:ℕ:=Nat.floor (r/delta M_half)
 have hk_lt:k < 2*M_half:=by
   have hlt:r/delta M_half < ((2*M_half:ℕ):O):=by
     rw [div_lt_iff₀ hd,<- tpMd hM]
     exact hr1
   exact (Nat.floor_lt (div_nonneg hr0 hd.le)).mpr hlt
 refine ⟨k,hk_lt,m,?_,?_⟩
 . have hle:=Nat.floor_le (div_nonneg hr0 hd.le)
   exact (le_div_iff₀ hd).mp hle
 . have hlt:=Nat.lt_floor_add_one (r/delta M_half)
   have hmul:r < ((k:O)+1)*delta M_half:=(div_lt_iff₀ hd).mp hlt
   push_cast
   exact hmul.le
lemma inCell_neg {M_half k:ℕ} (hM:0 < M_half) (hk:k < 2*M_half) {t:O}
   (ht:iCl M_half k t):iCl M_half (2*M_half - 1 - k) (-t):=by
 obtain ⟨m,hlo,hhi⟩:=ht
 have h2:=tpMd hM
 refine ⟨-m - 1,?_,?_⟩
 . have hsub:((2*M_half - 1 - k:ℕ):O)=((2*M_half:ℕ):O) - ((k+1:ℕ):O):=by
     have:2*M_half - 1 - k+(k+1)=2*M_half:=by omega
     have h':((2*M_half - 1 - k:ℕ):O)+((k+1:ℕ):O)=((2*M_half:ℕ):O):=by
       exact_mod_cast this
     linarith
   rw [hsub,sub_mul,<- h2]
   push_cast at hhi ⊢
   linarith
 . have hsub:(((2*M_half - 1 - k)+1:ℕ):O)=((2*M_half:ℕ):O) - (k:O):=by
     have:(2*M_half - 1 - k+1)+k=2*M_half:=by omega
     have h':(((2*M_half - 1 - k)+1:ℕ):O)+(k:O)=((2*M_half:ℕ):O):=by
       exact_mod_cast this
     linarith
   rw [hsub,sub_mul,<- h2]
   push_cast at hlo ⊢
   linarith
lemma inCell_sub {M_half a0 b:ℕ} (hM:0 < M_half)
   (ha0:a0 < 2*M_half) (hb:b < 2*M_half) {α β : O}
   (hα : iCl M_half a0 α) (hβ : iCl M_half b β) :
   iCl M_half ((b+2*M_half - a0) % (2*M_half)) (β - α) \/
   iCl M_half ((b+2*M_half - a0 - 1) % (2*M_half)) (β - α):=by
 obtain ⟨ma,ha_lo,ha_hi⟩:=hα
 obtain ⟨mb,hb_lo,hb_hi⟩:=hβ
 have h2:=tpMd hM
 let M:=2*M_half
 have hM_eq:2*M_half=M:=rfl
 let r:=(β - α) - 2*Real.pi*((mb - ma:ℤ):O)
 have hr_lo:(((b:O) - (a0:O) - 1))*delta M_half<=r:=by
   dsimp only [r];push_cast at ha_hi hb_lo ⊢;linarith
 have hr_hi:r<=(((b:O) - (a0:O)+1))*delta M_half:=by
   dsimp only [r];push_cast at ha_lo hb_hi ⊢;linarith
 by_cases hmid:((b:O) - (a0:O))*delta M_half<=r
 . left
   by_cases hge:a0<=b
   . have hk1:(b+2*M_half - a0) % (2*M_half)=b - a0:=by
       rw [show b+2*M_half - a0=(b - a0)+2*M_half by omega,Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega)]
     rw [hk1]
     refine ⟨mb - ma,?_,?_⟩
     . have hcast:((b - a0:ℕ):O)=(b:O) - (a0:O):=by
         rw [Nat.cast_sub hge]
       rw [hcast];exact hmid
     . have hcast:(((b - a0)+1:ℕ):O)=(b:O) - (a0:O)+1:=by
         push_cast;rw [Nat.cast_sub hge]
       rw [hcast];exact hr_hi
   . have hk1:(b+2*M_half - a0) % (2*M_half)=b+2*M_half - a0 :=
       Nat.mod_eq_of_lt (by omega)
     rw [hk1]
     refine ⟨mb - ma - 1,?_,?_⟩
     . have hcast:((b+2*M_half - a0:ℕ):O)=((b:O) - (a0:O))+((2*M_half:ℕ):O):=by
         rw [Nat.cast_sub (by omega),Nat.cast_add];ring
       rw [hcast,add_mul,<- h2]
       dsimp only [r] at hmid;push_cast at hmid ⊢;linarith
     . have hcast:(((b+2*M_half - a0)+1:ℕ):O)=((b:O) - (a0:O)+1)+((2*M_half:ℕ):O):=by
         push_cast;rw [Nat.cast_sub (by omega),Nat.cast_add];push_cast;ring
       rw [hcast,add_mul,<- h2]
       dsimp only [r] at hr_hi;push_cast at hr_hi ⊢;linarith
 . right
   have hmid':r<=((b:O) - (a0:O))*delta M_half:=le_of_not_ge hmid
   by_cases hgt:a0 < b
   . have hk2:(b+2*M_half - a0 - 1) % (2*M_half)=b - a0 - 1:=by
       rw [show b+2*M_half - a0 - 1=(b - a0 - 1)+2*M_half by omega,Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega)]
     rw [hk2]
     refine ⟨mb - ma,?_,?_⟩
     . have hcast:((b - a0 - 1:ℕ):O)=(b:O) - (a0:O) - 1:=by
         rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
       rw [hcast];exact hr_lo
     . have hcast:(((b - a0 - 1)+1:ℕ):O)=(b:O) - (a0:O):=by
         rw [show b - a0 - 1+1=b - a0 by omega,Nat.cast_sub (by omega)]
       rw [hcast];exact hmid'
   . have hk2:(b+2*M_half - a0 - 1) % (2*M_half)=b+2*M_half - a0 - 1 :=
       Nat.mod_eq_of_lt (by omega)
     rw [hk2]
     refine ⟨mb - ma - 1,?_,?_⟩
     . have hcast:((b+2*M_half - a0 - 1:ℕ):O)=((b:O) - (a0:O) - 1)+((2*M_half:ℕ):O):=by
         rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one];ring
       rw [hcast,add_mul,<- h2]
       dsimp only [r] at hr_lo;push_cast at hr_lo ⊢;linarith
     . have hcast:(((b+2*M_half - a0 - 1)+1:ℕ):O)=((b:O) - (a0:O))+((2*M_half:ℕ):O):=by
         rw [show b+2*M_half - a0 - 1+1=b+2*M_half - a0 by omega,
           Nat.cast_sub (by omega),Nat.cast_add];ring
       rw [hcast,add_mul,<- h2]
       dsimp only [r] at hmid';push_cast at hmid' ⊢;linarith
lemma interp1D_upper {f f' f'':O->O} {a b M2:O} (hlt:a < b) (hM2:0<=M2)
   (hf1:∀ t ∈ Set.Icc a b,HasDerivAt f (f' t) t)
   (hf2:∀ t ∈ Set.Icc a b,HasDerivAt f' (f'' t) t)
   (hbnd:∀ t ∈ Set.Icc a b,-M2<=f'' t) :
   ∀ t ∈ Set.Icc a b,
     f t - ((1 - (t - a)/(b - a))*f a+((t - a)/(b - a))*f b) <=
       M2*(b - a)^2/8:=by
 intro t ht
 have hab:a<=b:=hlt.le
 let L (x:O):=f a+(f b - f a)/(b - a)*(x - a)
 let g (x:O):=f x - L x - M2/2*(x - a)*(b - x)
 let g' (x:O):=f' x - (f b - f a)/(b - a) - M2/2*(a+b - 2*x)
 let g'' (x:O):=f'' x+M2
 have hg1:∀ x ∈ Set.Icc a b,HasDerivAt g (g' x) x:=by
   intro x hx
   have hL:HasDerivAt L ((f b - f a)/(b - a)) x:=by
     have h1:HasDerivAt (fun y:O=>y - a) 1 x:=(hasDerivAt_id x).sub_const a
     have h2:=(h1.const_mul ((f b - f a)/(b - a))).const_add (f a)
     simpa only [L,mul_one] using h2
   have hQ:HasDerivAt (fun y:O=>M2/2*(y - a)*(b - y)) (M2/2*(a+b - 2*x)) x:=by
     have h1:HasDerivAt (fun y:O=>M2/2*(y - a)) (M2/2) x:=by
       simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul (M2/2)
     have h2:HasDerivAt (fun y:O=>b - y) (-1) x:=(hasDerivAt_id' x).const_sub b
     have hp:HasDerivAt (fun y:O=>M2/2*(y - a)*(b - y))
         (M2/2*(b - x)+M2/2*(x - a)*(-1)) x:=h1.mul h2
     have heq:M2/2*(b - x)+M2/2*(x - a)*(-1)=M2/2*(a+b - 2*x):=by ring
     rwa [heq] at hp
   exact ((hf1 x hx).sub hL).sub hQ
 have hg2:∀ x ∈ Set.Icc a b,HasDerivAt g' (g'' x) x:=by
   intro x hx
   have hQ2:HasDerivAt (fun y:O=>M2/2*(a+b - 2*y)) (-M2) x:=by
     have h1:HasDerivAt (fun y:O=>a+b - 2*y) (-2) x:=by
       have h2:HasDerivAt (fun y:O=>2*y) 2 x:=by
         simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2:O)
       exact h2.const_sub (a+b)
     have h3:=h1.const_mul (M2/2)
     have heq:M2/2*(-2) = -M2:=by ring
     rwa [heq] at h3
   have hsub:=((hf2 x hx).sub_const ((f b - f a)/(b - a))).sub hQ2
   have heq:f'' x - (-M2)=g'' x:=by dsimp only [g''];ring
   rwa [heq] at hsub
 have hg_cont:ContinuousOn g (Set.Icc a b) :=
   fun x hx=>(hg1 x hx).continuousAt.continuousWithinAt
 have hg'_mono:MonotoneOn g' (Set.Icc a b):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
   . exact fun x hx=>(hg2 x hx).continuousAt.continuousWithinAt
   . intro x hx
     exact (hg2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
   . intro x hx
     rw [(hg2 x (interior_subset hx)).deriv]
     dsimp only [g'']
     linarith [hbnd x (interior_subset hx)]
 have hga:g a=0:=by dsimp only [g,L];ring
 have hgb:g b=0:=by
   dsimp only [g,L]
   have hba:b - a≠0:=sub_ne_zero.mpr hlt.ne'
   field_simp;ring
 have hgt:g t<=0:=by
   by_contra hpos
   have hgt_pos:0 < g t:=not_le.mp hpos
   obtain ⟨c,hc_mem,hc_max⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg_cont
   have hgc_pos:0 < g c:=lt_of_lt_of_le hgt_pos (hc_max ht)
   have hca:a < c:=lt_of_le_of_ne hc_mem.1 (fun h=>by subst h;linarith)
   have hcb:c < b:=lt_of_le_of_ne hc_mem.2 (fun h=>by subst h;linarith)
   have hloc:IsLocalMax g c:=hc_max.isLocalMax (Icc_mem_nhds hca hcb)
   have hg'c:g' c=0:=hloc.hasDerivAt_eq_zero (hg1 c hc_mem)
   have hmono_cb:MonotoneOn g (Set.Icc c b):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc c b)
     . exact hg_cont.mono (Set.Icc_subset_Icc_left hca.le)
     . intro x hx
       have hx':x ∈ Set.Icc a b:=⟨le_trans hca.le (interior_subset hx).1,(interior_subset hx).2⟩
       exact (hg1 x hx').differentiableAt.differentiableWithinAt
     . intro x hx
       have hxcb:x ∈ Set.Icc c b:=interior_subset hx
       have hx':x ∈ Set.Icc a b:=⟨le_trans hca.le hxcb.1,hxcb.2⟩
       rw [(hg1 x hx').deriv,<- hg'c]
       exact hg'_mono hc_mem hx' hxcb.1
   have hgc_le_gb:g c<=g b :=
     hmono_cb (Set.left_mem_Icc.mpr hcb.le) (Set.right_mem_Icc.mpr hcb.le) hcb.le
   linarith
 have hL_eq:L t=(1 - (t - a)/(b - a))*f a+((t - a)/(b - a))*f b:=by
   dsimp only [L];field_simp [(sub_pos.mpr hlt).ne'];ring
 have hquad:(t - a)*(b - t)<=(b - a)^2/4:=by
   nlinarith [sq_nonneg ((t - a) - (b - t))]
 dsimp only [g] at hgt
 rw [hL_eq] at hgt
 nlinarith
lemma interp1D_abs {f f' f'':O->O} {a b M2:O} (hab:a < b) (hM2:0<=M2)
   (hf1:∀ t ∈ Set.Icc a b,HasDerivAt f (f' t) t)
   (hf2:∀ t ∈ Set.Icc a b,HasDerivAt f' (f'' t) t)
   (hbnd:∀ t ∈ Set.Icc a b,|f'' t| <= M2) :
   ∀ t ∈ Set.Icc a b,
     |f t - ((1 - (t - a)/(b - a))*f a+((t - a)/(b - a))*f b)| <=
       M2*(b - a)^2/8:=by
 intro t ht
 have hup:=interp1D_upper hab hM2 hf1 hf2 (fun x hx=>(abs_le.mp (hbnd x hx)).1) t ht
 have hdn:=interp1D_upper (f:=fun x => -f x) (f':=fun x => -f' x) (f'':=fun x => -f'' x)
   hab hM2 (fun x hx=>(hf1 x hx).neg) (fun x hx=>(hf2 x hx).neg)
   (fun x hx=>by linarith [(abs_le.mp (hbnd x hx)).2]) t ht
 rw [abs_le];constructor <;> linarith
lemma interp1D {f f' f'':O->O} {a b M2:O} (hab:a<=b) (hM2:0<=M2)
   (hf1:∀ t ∈ Set.Icc a b,HasDerivAt f (f' t) t)
   (hf2:∀ t ∈ Set.Icc a b,HasDerivAt f' (f'' t) t)
   (hbnd:∀ t ∈ Set.Icc a b,-M2<=f'' t) :
   ∀ t ∈ Set.Icc a b,f t<=max (f a) (f b)+M2*(b - a)^2/8:=by
 intro t ht
 rcases eq_or_lt_of_le hab with rfl | hlt
 . have hta:t=a:=le_antisymm ht.2 ht.1
   subst hta;simp
 have hup:=interp1D_upper hlt hM2 hf1 hf2 hbnd t ht
 have hs0:0<=(t - a)/(b - a):=div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le
 have hs1:(t - a)/(b - a)<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 a)
 nlinarith [le_max_left (f a) (f b),le_max_right (f a) (f b)]
noncomputable def fFun (d:ℕ) (sgn:O) (t:O):O :=
 (sgn*Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t) - 1)/((d:O)+2)
noncomputable def fFun' (d:ℕ) (sgn:O) (t:O):O :=
 sgn*(4*((d:O)+2)/d)*Real.sin t /
   (2*((d:O)+2)*Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t))
noncomputable def fFun'' (d:ℕ) (sgn:O) (t:O):O :=
 let D:O:=(d:O)+3
 let B:O:=4*((d:O)+2)/d
 let g:=D - B*Real.cos t
 sgn*B/(2*((d:O)+2)*Real.sqrt g)*(Real.cos t - B*Real.sin t^2/(2*g))
lemma rad_pos {d:ℕ} (hd:4<=d) (t:O) :
   0 < ((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t:=by
 have hd_pos:(0:O) < d:=by positivity
 have h4:(4:O)<=d:=by exact_mod_cast hd
 have hcos:Real.cos t<=1:=Real.cos_le_one t
 have hB:0 < 4*((d:O)+2)/d:=by positivity
 have hmin:0 < ((d:O)+3) - 4*((d:O)+2)/d:=by
   rw [sub_pos,div_lt_iff₀ hd_pos];nlinarith
 nlinarith
lemma hdFF {d:ℕ} (hd:4<=d) (sgn t:O) :
   HasDerivAt (fFun d sgn) (fFun' d sgn t) t:=by
 let D:O:=(d:O)+3
 let B:O:=4*((d:O)+2)/d
 have hg:0 < D - B*Real.cos t:=rad_pos hd t
 have h1:HasDerivAt (fun x=>D - B*Real.cos x) (B*Real.sin t) t:=by
   have hc:HasDerivAt (fun x=>B*Real.cos x) (B*(-Real.sin t)) t :=
     (Real.hasDerivAt_cos t).const_mul B
   have hsub:=hc.const_sub D
   have heq : -(B * -Real.sin t)=B*Real.sin t:=by ring
   rwa [heq] at hsub
 have h2:=h1.sqrt hg.ne'
 have h3:=((h2.const_mul sgn).sub_const 1).div_const ((d:O)+2)
 have heq:sgn*(B*Real.sin t/(2*Real.sqrt (D - B*Real.cos t)))/((d:O)+2) =
     fFun' d sgn t:=by
   unfold fFun'
   have hsne:Real.sqrt (D - B*Real.cos t)≠0:=(Real.sqrt_pos.mpr hg).ne'
   have hd2:(d:O)+2≠0:=by positivity
   dsimp only [D,B]
   field_simp
 rw [heq] at h3
 exact h3
lemma hdFF' {d:ℕ} (hd:4<=d) (sgn t:O) :
   HasDerivAt (fFun' d sgn) (fFun'' d sgn t) t:=by
 let D:O:=(d:O)+3
 let B:O:=4*((d:O)+2)/d
 have hg:0 < D - B*Real.cos t:=rad_pos hd t
 have hsq:0 < Real.sqrt (D - B*Real.cos t):=Real.sqrt_pos.mpr hg
 have hd2:(d:O)+2≠0:=by positivity
 have hnum:HasDerivAt (fun x=>sgn*B*Real.sin x) (sgn*B*Real.cos t) t :=
   (Real.hasDerivAt_sin t).const_mul (sgn*B)
 have hrad:HasDerivAt (fun x=>D - B*Real.cos x) (B*Real.sin t) t:=by
   have hc:HasDerivAt (fun x=>B*Real.cos x) (B*(-Real.sin t)) t :=
     (Real.hasDerivAt_cos t).const_mul B
   have hsub:=hc.const_sub D
   have heq : -(B * -Real.sin t)=B*Real.sin t:=by ring
   rwa [heq] at hsub
 have hden:HasDerivAt (fun x=>2*((d:O)+2)*Real.sqrt (D - B*Real.cos x))
     (2*((d:O)+2)*(B*Real.sin t/(2*Real.sqrt (D - B*Real.cos t)))) t :=
   (hrad.sqrt hg.ne').const_mul (2*((d:O)+2))
 have hq:=hnum.div hden (by positivity)
 have heq:(sgn*B*Real.cos t*(2*((d:O)+2)*Real.sqrt (D - B*Real.cos t)) -
     sgn*B*Real.sin t *
       (2*((d:O)+2)*(B*Real.sin t/(2*Real.sqrt (D - B*Real.cos t))))) /
     (2*((d:O)+2)*Real.sqrt (D - B*Real.cos t))^2=fFun'' d sgn t:=by
   unfold fFun''
   have hsq2:Real.sqrt (D - B*Real.cos t)^2=D - B*Real.cos t:=Real.sq_sqrt hg.le
   change (sgn*B*Real.cos t*(2*((d:O)+2)*Real.sqrt (D - B*Real.cos t)) -
     sgn*B*Real.sin t *
       (2*((d:O)+2)*(B*Real.sin t/(2*Real.sqrt (D - B*Real.cos t))))) /
     (2*((d:O)+2)*Real.sqrt (D - B*Real.cos t))^2 =
     sgn*B/(2*((d:O)+2)*Real.sqrt (D - B*Real.cos t)) *
       (Real.cos t - B*Real.sin t^2/(2*(D - B*Real.cos t)))
   field_simp [hsq.ne',hg.ne',hd2]
   rw [hsq2]
 rw [heq] at hq
 exact hq
lemma abs_fFun'_le {d:ℕ} (hd:4<=d) {sgn:O} (hsgn : |sgn| = 1) (t:O) :
   |fFun' d sgn t| <= (4*((d:O)+2)/d) /
     (2*((d:O)+2)*Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d)):=by
 let D:O:=(d:O)+3
 let B:O:=4*((d:O)+2)/d
 have hB:0 < B:=by dsimp only [B];positivity
 have hd2:0 < (d:O)+2:=by positivity
 have hmin_pos:0 < D - B:=by
   have hd_pos:(0:O) < d:=by positivity
   have h4:(4:O)<=d:=by exact_mod_cast hd
   dsimp only [D,B];rw [sub_pos,div_lt_iff₀ hd_pos];nlinarith
 have hle_g:D - B<=D - B*Real.cos t:=by nlinarith [Real.cos_le_one t]
 have hsq_le:Real.sqrt (D - B)<=Real.sqrt (D - B*Real.cos t):=Real.sqrt_le_sqrt hle_g
 have hsq_min:0 < Real.sqrt (D - B):=Real.sqrt_pos.mpr hmin_pos
 have hsq_g:0 < Real.sqrt (D - B*Real.cos t):=Real.sqrt_pos.mpr (lt_of_lt_of_le hmin_pos hle_g)
 unfold fFun'
 rw [abs_div,abs_mul,abs_mul,hsgn,one_mul,abs_of_pos hB,
   abs_of_pos (by positivity:0 < 2*((d:O)+2)*Real.sqrt (D - B*Real.cos t))]
 calc B * |Real.sin t| / (2*((d:O)+2)*Real.sqrt (D - B*Real.cos t))
     <= B*1/(2*((d:O)+2)*Real.sqrt (D - B*Real.cos t)):=by
       gcongr;exact Real.abs_sin_le_one t
   _=B/(2*((d:O)+2)*Real.sqrt (D - B*Real.cos t)):=by rw [mul_one]
   _<=B/(2*((d:O)+2)*Real.sqrt (D - B)):=by gcongr
lemma abs_fFun''_le {d:ℕ} (hd:4<=d) {sgn:O} (hsgn : |sgn| = 1) (t:O) :
   |fFun'' d sgn t| <= (4*((d:O)+2)/d) /
     (2*((d:O)+2)*Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d)):=by
 let D:O:=(d:O)+3
 let B:O:=4*((d:O)+2)/d
 let g:=D - B*Real.cos t
 have hB:0 < B:=by dsimp only [B];positivity
 have hd2:0 < (d:O)+2:=by positivity
 have hmin_pos:0 < D - B:=by
   have hd_pos:(0:O) < d:=by positivity
   have h4:(4:O)<=d:=by exact_mod_cast hd
   dsimp only [D,B];rw [sub_pos,div_lt_iff₀ hd_pos];nlinarith
 have hle_g:D - B<=g:=by dsimp only [g];nlinarith [Real.cos_le_one t]
 have hg_pos:0 < g:=lt_of_lt_of_le hmin_pos hle_g
 have hsq_le:Real.sqrt (D - B)<=Real.sqrt g:=Real.sqrt_le_sqrt hle_g
 have hsq_min:0 < Real.sqrt (D - B):=Real.sqrt_pos.mpr hmin_pos
 have hsq_g:0 < Real.sqrt g:=Real.sqrt_pos.mpr hg_pos
 have hfac : |Real.cos t - B*Real.sin t^2/(2*g)| <= 1:=by
   rw [abs_le]
   have hc1 : -1<=Real.cos t:=Real.neg_one_le_cos t
   have hc2:Real.cos t<=1:=Real.cos_le_one t
   have hs2:Real.sin t^2=1 - Real.cos t^2:=by
     linarith [Real.sin_sq_add_cos_sq t]
   constructor
   . have hdiv:B*Real.sin t^2/(2*g)<=Real.cos t+1:=by
       rw [div_le_iff₀ (by positivity:0 < 2*g),hs2]
       dsimp only [g]
       nlinarith
     linarith
   . have:0<=B*Real.sin t^2/(2*g):=by positivity
     linarith
 unfold fFun''
 dsimp only
 rw [abs_mul,abs_div,abs_mul,hsgn,one_mul,abs_of_pos hB,
   abs_of_pos (by positivity:0 < 2*((d:O)+2)*Real.sqrt g)]
 calc B/(2*((d:O)+2)*Real.sqrt g) * |Real.cos t - B*Real.sin t^2/(2*g)|
     <= B/(2*((d:O)+2)*Real.sqrt g)*1:=by gcongr
   _=B/(2*((d:O)+2)*Real.sqrt g):=by rw [mul_one]
   _<=B/(2*((d:O)+2)*Real.sqrt (D - B)):=by gcongr
def Q:ℕ:=100000000
def Qc:ℕ:=1000000000000000
def WSc:ℕ:=10000
lemma leSqNn {a b:O} (h:a^2<=b^2) (hb:0<=b):a<=b:=by
 nlinarith [sq_nonneg (a - b)]
lemma haCos {t:O} (ht0:0<=t) (ht1:t<=Real.pi)
   {lo hi bLo bHi:ℕ}
   (hlo:(lo:O)/(Qc:O)<=Real.cos t)
   (hhi:Real.cos t<=(hi:O)/(Qc:O))
   (hb1:2*bLo^2<=Qc*(Qc+lo))
   (hb2:Qc*(Qc+hi)<=2*bHi^2) :
   (bLo:O)/(Qc:O)<=Real.cos (t/2)/\Real.cos (t/2)<=(bHi:O)/(Qc:O):=by
 have hQc:(0:O) < (Qc:O):=by norm_num [Qc]
 have h2:Real.cos t=2*Real.cos (t/2)^2 - 1:=by
   have:=Real.cos_two_mul (t/2)
   rwa [show 2*(t/2)=t by ring] at this
 have hc_nn:0<=Real.cos (t/2) :=
   Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
 have hb1R:(2:O)*(bLo:O)^2<=(Qc:O)*((Qc:O)+(lo:O)):=by exact_mod_cast hb1
 have hb2R:(Qc:O)*((Qc:O)+(hi:O))<=(2:O)*(bHi:O)^2:=by exact_mod_cast hb2
 have hlo':(lo:O)<=(Qc:O)*Real.cos t:=by rwa [div_le_iff₀ hQc,mul_comm] at hlo
 have hhi':(Qc:O)*Real.cos t<=(hi:O):=by rwa [le_div_iff₀ hQc,mul_comm] at hhi
 have hsq1:(bLo:O)^2<=(Real.cos (t/2)*(Qc:O))^2:=by
   have hmul:(Qc:O)*((Qc:O)+(lo:O))<=2*(Real.cos (t/2)*(Qc:O))^2:=by
     have:(Qc:O)*((Qc:O)+(Qc:O)*Real.cos t)=2*(Real.cos (t/2)*(Qc:O))^2:=by
       rw [h2];ring
     nlinarith
   linarith
 have hsq2:(Real.cos (t/2)*(Qc:O))^2<=(bHi:O)^2:=by
   have hmul:2*(Real.cos (t/2)*(Qc:O))^2<=(Qc:O)*((Qc:O)+(hi:O)):=by
     have:(Qc:O)*((Qc:O)+(Qc:O)*Real.cos t)=2*(Real.cos (t/2)*(Qc:O))^2:=by
       rw [h2];ring
     nlinarith
   linarith
 constructor
 . rw [div_le_iff₀ hQc]
   exact leSqNn hsq1 (mul_nonneg hc_nn hQc.le)
 . rw [le_div_iff₀ hQc]
   exact leSqNn hsq2 (Nat.cast_nonneg _)
lemma sfCb {t:O} (ht0:0<=t) (ht1:t<=Real.pi)
   {cLo cHi sLo sHi:ℕ}
   (hlo:(cLo:O)/(Qc:O)<=Real.cos t)
   (hhi:Real.cos t<=(cHi:O)/(Qc:O))
   (hs1:sLo^2+cHi^2<=Qc^2)
   (hs2:Qc^2<=sHi^2+cLo^2) :
   (sLo:O)/(Qc:O)<=Real.sin t/\Real.sin t<=(sHi:O)/(Qc:O):=by
 have hQc:(0:O) < (Qc:O):=by norm_num [Qc]
 have hs_nn:0<=Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
 have hpy:Real.sin t^2+Real.cos t^2=1:=Real.sin_sq_add_cos_sq t
 have hlo':(cLo:O)<=(Qc:O)*Real.cos t:=by rwa [div_le_iff₀ hQc,mul_comm] at hlo
 have hhi':(Qc:O)*Real.cos t<=(cHi:O):=by rwa [le_div_iff₀ hQc,mul_comm] at hhi
 have hs1R:(sLo:O)^2+(cHi:O)^2<=(Qc:O)^2:=by exact_mod_cast hs1
 have hs2R:(Qc:O)^2<=(sHi:O)^2+(cLo:O)^2:=by exact_mod_cast hs2
 have hc_nn:0<=Real.cos t:=by
   have:(0:O)<=(cLo:O)/(Qc:O):=by positivity
   linarith
 have hsq_lo:(sLo:O)^2<=(Real.sin t*(Qc:O))^2:=by
   nlinarith [mul_le_mul hhi' hhi' (by positivity) (Nat.cast_nonneg (α := O) cHi)]
 have hsq_hi:(Real.sin t*(Qc:O))^2<=(sHi:O)^2:=by
   nlinarith [mul_le_mul hlo' hlo' (Nat.cast_nonneg (α := O) cLo) (by positivity)]
 constructor
 . rw [div_le_iff₀ hQc]
   exact leSqNn hsq_lo (mul_nonneg hs_nn hQc.le)
 . rw [le_div_iff₀ hQc]
   exact leSqNn hsq_hi (Nat.cast_nonneg _)
lemma pi_div_64_cs :
   ((998795456205172:ℕ):O)/(Qc:O)<=Real.cos (delta 64) /\
   Real.cos (delta 64)<=((998795456205173:ℕ):O)/(Qc:O) /\
   ((49067674327405:ℕ):O)/(Qc:O)<=Real.sin (delta 64) /\
   Real.sin (delta 64)<=((49067674327427:ℕ):O)/(Qc:O):=by
 have hpi:=Real.pi_pos
 have h0:((0:ℕ):O)/(Qc:O)<=Real.cos (Real.pi/2) /\
     Real.cos (Real.pi/2)<=((0:ℕ):O)/(Qc:O):=by
   simp [Real.cos_pi_div_two]
 have h1:=haCos (by linarith) (by linarith) h0.1 h0.2
   (bLo:=707106781186547) (bHi:=707106781186548) (by norm_num [Qc]) (by norm_num [Qc])
 have h2:=haCos (by linarith) (by linarith) h1.1 h1.2
   (bLo:=923879532511286) (bHi:=923879532511287) (by norm_num [Qc]) (by norm_num [Qc])
 have h3:=haCos (by linarith) (by linarith) h2.1 h2.2
   (bLo:=980785280403230) (bHi:=980785280403231) (by norm_num [Qc]) (by norm_num [Qc])
 have h4:=haCos (by linarith) (by linarith) h3.1 h3.2
   (bLo:=995184726672196) (bHi:=995184726672198) (by norm_num [Qc]) (by norm_num [Qc])
 have h5:=haCos (by linarith) (by linarith) h4.1 h4.2
   (bLo:=998795456205172) (bHi:=998795456205173) (by norm_num [Qc]) (by norm_num [Qc])
 have heq:Real.pi/2/2/2/2/2/2=delta 64:=by unfold delta;push_cast;ring
 rw [heq] at h5
 have hs:=sfCb (by unfold delta;positivity)
   (by unfold delta;nlinarith) h5.1 h5.2
   (sLo:=49067674327405) (sHi:=49067674327427) (by norm_num [Qc]) (by norm_num [Qc])
 exact ⟨h5.1,h5.2,hs.1,hs.2⟩
lemma pi_div_128_cs :
   ((999698818696204:ℕ):O)/(Qc:O)<=Real.cos (delta 128) /\
   Real.cos (delta 128)<=((999698818696205:ℕ):O)/(Qc:O) /\
   ((24541228522880:ℕ):O)/(Qc:O)<=Real.sin (delta 128) /\
   Real.sin (delta 128)<=((24541228522922:ℕ):O)/(Qc:O):=by
 have hpi:=Real.pi_pos
 have h5:=pi_div_64_cs
 have h6:=haCos (by unfold delta;positivity) (by unfold delta;nlinarith) h5.1 h5.2.1
   (bLo:=999698818696204) (bHi:=999698818696205) (by norm_num [Qc]) (by norm_num [Qc])
 have heq:delta 64/2=delta 128:=by unfold delta;push_cast;ring
 rw [heq] at h6
 have hs:=sfCb (by unfold delta;positivity)
   (by unfold delta;nlinarith) h6.1 h6.2
   (sLo:=24541228522880) (sHi:=24541228522922) (by norm_num [Qc]) (by norm_num [Qc])
 exact ⟨h6.1,h6.2,hs.1,hs.2⟩
lemma pi_div_192_cs :
   ((999866137909561:ℕ):O)/(Qc:O)<=Real.cos (delta 192) /\
   Real.cos (delta 192)<=((999866137909562:ℕ):O)/(Qc:O) /\
   ((16361731626473:ℕ):O)/(Qc:O)<=Real.sin (delta 192) /\
   Real.sin (delta 192)<=((16361731626535:ℕ):O)/(Qc:O):=by
 have hpi:=Real.pi_pos
 have h0:((500000000000000:ℕ):O)/(Qc:O)<=Real.cos (Real.pi/3) /\
     Real.cos (Real.pi/3)<=((500000000000000:ℕ):O)/(Qc:O):=by
   rw [Real.cos_pi_div_three];norm_num [Qc]
 have h1:=haCos (by linarith) (by linarith) h0.1 h0.2
   (bLo:=866025403784438) (bHi:=866025403784439) (by norm_num [Qc]) (by norm_num [Qc])
 have h2:=haCos (by linarith) (by linarith) h1.1 h1.2
   (bLo:=965925826289068) (bHi:=965925826289069) (by norm_num [Qc]) (by norm_num [Qc])
 have h3:=haCos (by linarith) (by linarith) h2.1 h2.2
   (bLo:=991444861373810) (bHi:=991444861373811) (by norm_num [Qc]) (by norm_num [Qc])
 have h4:=haCos (by linarith) (by linarith) h3.1 h3.2
   (bLo:=997858923238603) (bHi:=997858923238604) (by norm_num [Qc]) (by norm_num [Qc])
 have h5:=haCos (by linarith) (by linarith) h4.1 h4.2
   (bLo:=999464587476365) (bHi:=999464587476366) (by norm_num [Qc]) (by norm_num [Qc])
 have h6:=haCos (by linarith) (by linarith) h5.1 h5.2
   (bLo:=999866137909561) (bHi:=999866137909562) (by norm_num [Qc]) (by norm_num [Qc])
 have heq:Real.pi/3/2/2/2/2/2/2=delta 192:=by unfold delta;push_cast;ring
 rw [heq] at h6
 have hs:=sfCb (by unfold delta;positivity)
   (by unfold delta;nlinarith) h6.1 h6.2
   (sLo:=16361731626473) (sHi:=16361731626535) (by norm_num [Qc]) (by norm_num [Qc])
 exact ⟨h6.1,h6.2,hs.1,hs.2⟩
lemma pi_div_256_cs :
   ((999924701839144:ℕ):O)/(Qc:O)<=Real.cos (delta 256) /\
   Real.cos (delta 256)<=((999924701839145:ℕ):O)/(Qc:O) /\
   ((12271538285682:ℕ):O)/(Qc:O)<=Real.sin (delta 256) /\
   Real.sin (delta 256)<=((12271538285765:ℕ):O)/(Qc:O):=by
 have hpi:=Real.pi_pos
 have h6:=pi_div_128_cs
 have h7:=haCos (by unfold delta;positivity) (by unfold delta;nlinarith) h6.1 h6.2.1
   (bLo:=999924701839144) (bHi:=999924701839145) (by norm_num [Qc]) (by norm_num [Qc])
 have heq:delta 128/2=delta 256:=by unfold delta;push_cast;ring
 rw [heq] at h7
 have hs:=sfCb (by unfold delta;positivity)
   (by unfold delta;nlinarith) h7.1 h7.2
   (sLo:=12271538285682) (sHi:=12271538285765) (by norm_num [Qc]) (by norm_num [Qc])
 exact ⟨h7.1,h7.2,hs.1,hs.2⟩
def min4 (a b c d:ℤ):ℤ:=min (min a b) (min c d)
def max4 (a b c d:ℤ):ℤ:=max (max a b) (max c d)
def mulIntLo (aLo aHi bLo bHi:ℤ):ℤ :=
 Int.ediv (min4 (aLo*bLo) (aLo*bHi) (aHi*bLo) (aHi*bHi)) (Qc:ℤ)
def mulIntHi (aLo aHi bLo bHi:ℤ):ℤ :=
 Int.ediv (max4 (aLo*bLo) (aLo*bHi) (aHi*bLo) (aHi*bHi)+(Qc:ℤ) - 1) (Qc:ℤ)
lemma mul_mem_Icc_bounds {u v a b:O} (ha:a<=u) (hb:u<=b) :
   min (a*v) (b*v)<=u*v/\u*v<=max (a*v) (b*v):=by
 by_cases hv:0<=v
 . exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right ha hv),
     le_trans (mul_le_mul_of_nonneg_right hb hv) (le_max_right _ _)⟩
 . have hv':v<=0:=le_of_not_ge hv
   exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hb hv'),
     le_trans (mul_le_mul_of_nonpos_right ha hv') (le_max_left _ _)⟩
lemma mulInt_sound {x y:O} {aLo aHi bLo bHi:ℤ}
   (hx1:(aLo:O)/(Qc:O)<=x) (hx2:x<=(aHi:O)/(Qc:O))
   (hy1:(bLo:O)/(Qc:O)<=y) (hy2:y<=(bHi:O)/(Qc:O)) :
   (mulIntLo aLo aHi bLo bHi:O)/(Qc:O)<=x*y /\
   x*y<=(mulIntHi aLo aHi bLo bHi:O)/(Qc:O):=by
 have hQc:(0:O) < (Qc:O):=by norm_num [Qc]
 have hQcZ:(0:ℤ) < (Qc:ℤ):=by norm_num [Qc]
 have hx1':(aLo:O)<=x*(Qc:O):=by rwa [div_le_iff₀ hQc] at hx1
 have hx2':x*(Qc:O)<=(aHi:O):=by rwa [le_div_iff₀ hQc] at hx2
 have hy1':(bLo:O)<=y*(Qc:O):=by rwa [div_le_iff₀ hQc] at hy1
 have hy2':y*(Qc:O)<=(bHi:O):=by rwa [le_div_iff₀ hQc] at hy2
 let mLo:=min4 (aLo*bLo) (aLo*bHi) (aHi*bLo) (aHi*bHi)
 let mHi:=max4 (aLo*bLo) (aLo*bHi) (aHi*bLo) (aHi*bHi)
 have h1R:(mLo:O)<=(aLo:O)*(bLo:O):=by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
 have h2R:(mLo:O)<=(aLo:O)*(bHi:O):=by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
 have h3R:(mLo:O)<=(aHi:O)*(bLo:O):=by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
 have h4R:(mLo:O)<=(aHi:O)*(bHi:O):=by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
 have g1R:(aLo:O)*(bLo:O)<=(mHi:O):=by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
 have g2R:(aLo:O)*(bHi:O)<=(mHi:O):=by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
 have g3R:(aHi:O)*(bLo:O)<=(mHi:O):=by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
 have g4R:(aHi:O)*(bHi:O)<=(mHi:O):=by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
 have hx_bd:=mul_mem_Icc_bounds (v:=y*(Qc:O)) hx1' hx2'
 have hy_aLo:=mul_mem_Icc_bounds (v:=(aLo:O)) hy1' hy2'
 have hy_aHi:=mul_mem_Icc_bounds (v:=(aHi:O)) hy1' hy2'
 have hmLo_le:(mLo:O)<=(x*(Qc:O))*(y*(Qc:O)):=by
   have hA:(mLo:O)<=(aLo:O)*(y*(Qc:O)):=by
     rw [mul_comm];exact le_trans (le_min (by linarith) (by linarith)) hy_aLo.1
   have hB:(mLo:O)<=(aHi:O)*(y*(Qc:O)):=by
     rw [mul_comm];exact le_trans (le_min (by linarith) (by linarith)) hy_aHi.1
   exact le_trans (le_min hA hB) hx_bd.1
 have hmHi_ge:(x*(Qc:O))*(y*(Qc:O))<=(mHi:O):=by
   have hA:(aLo:O)*(y*(Qc:O))<=(mHi:O):=by
     rw [mul_comm];exact le_trans hy_aLo.2 (max_le (by linarith) (by linarith))
   have hB:(aHi:O)*(y*(Qc:O))<=(mHi:O):=by
     rw [mul_comm];exact le_trans hy_aHi.2 (max_le (by linarith) (by linarith))
   exact le_trans hx_bd.2 (max_le hA hB)
 constructor
 . have hd:Int.ediv mLo (Qc:ℤ)*(Qc:ℤ)<=mLo:=Int.ediv_mul_le mLo hQcZ.ne'
   have hdR:(mulIntLo aLo aHi bLo bHi:O)*(Qc:O)<=(mLo:O):=by exact_mod_cast hd
   rw [div_le_iff₀ hQc]
   nlinarith
 . have hd:mHi<=Int.ediv (mHi+(Qc:ℤ) - 1) (Qc:ℤ)*(Qc:ℤ):=by
     have hdiv:(Qc:ℤ)*Int.ediv (mHi+(Qc:ℤ) - 1) (Qc:ℤ) +
         Int.emod (mHi+(Qc:ℤ) - 1) (Qc:ℤ)=mHi+(Qc:ℤ) - 1 :=
       Int.mul_ediv_add_emod (mHi+(Qc:ℤ) - 1) (Qc:ℤ)
     have hrem:Int.emod (mHi+(Qc:ℤ) - 1) (Qc:ℤ) < (Qc:ℤ) :=
       Int.emod_lt_of_pos (mHi+(Qc:ℤ) - 1) hQcZ
     linarith
   have hdR:(mHi:O)<=(mulIntHi aLo aHi bLo bHi:O)*(Qc:O):=by exact_mod_cast hd
   rw [le_div_iff₀ hQc]
   nlinarith
structure RotState where
 cLo:ℤ
 cHi:ℤ
 sLo:ℤ
 sHi:ℤ
def rotNext (c1Lo c1Hi s1Lo s1Hi:ℤ) (st:RotState):RotState :=
 let ccLo:=mulIntLo st.cLo st.cHi c1Lo c1Hi
 let ccHi:=mulIntHi st.cLo st.cHi c1Lo c1Hi
 let ssLo:=mulIntLo st.sLo st.sHi s1Lo s1Hi
 let ssHi:=mulIntHi st.sLo st.sHi s1Lo s1Hi
 let scLo:=mulIntLo st.sLo st.sHi c1Lo c1Hi
 let scHi:=mulIntHi st.sLo st.sHi c1Lo c1Hi
 let csLo:=mulIntLo st.cLo st.cHi s1Lo s1Hi
 let csHi:=mulIntHi st.cLo st.cHi s1Lo s1Hi
 ⟨max (-(Qc:ℤ)) (ccLo - ssHi),min (Qc:ℤ) (ccHi - ssLo),
  max (-(Qc:ℤ)) (scLo+csLo),min (Qc:ℤ) (scHi+csHi)⟩
def rotAt (c1Lo c1Hi s1Lo s1Hi:ℤ):ℕ->RotState
 | 0=>⟨Qc,Qc,0,0⟩
 | k+1=>rotNext c1Lo c1Hi s1Lo s1Hi (rotAt c1Lo c1Hi s1Lo s1Hi k)
lemma rotAt_sound {δ : O} {c1Lo c1Hi s1Lo s1Hi:ℤ}
   (hc1:(c1Lo:O)/(Qc:O)<=Real.cos δ /\ Real.cos δ <= (c1Hi:O)/(Qc:O))
   (hs1:(s1Lo:O)/(Qc:O)<=Real.sin δ /\ Real.sin δ <= (s1Hi:O)/(Qc:O))
   (k:ℕ) :
   let st:=rotAt c1Lo c1Hi s1Lo s1Hi k
   (st.cLo:O)/(Qc:O)<=Real.cos ((k:O) * δ) /\
   Real.cos ((k:O) * δ)<=(st.cHi:O)/(Qc:O) /\
   (st.sLo:O)/(Qc:O)<=Real.sin ((k:O) * δ) /\
   Real.sin ((k:O) * δ)<=(st.sHi:O)/(Qc:O):=by
 have hQc:(0:O) < (Qc:O):=by norm_num [Qc]
 induction k with
 | zero =>
   simp [rotAt,div_self hQc.ne']
 | succ k ih =>
   dsimp only [rotAt,rotNext] at ih ⊢
   obtain ⟨hcLo,hcHi,hsLo,hsHi⟩:=ih
   have hcc:=mulInt_sound hcLo hcHi hc1.1 hc1.2
   have hss:=mulInt_sound hsLo hsHi hs1.1 hs1.2
   have hsc:=mulInt_sound hsLo hsHi hc1.1 hc1.2
   have hcs:=mulInt_sound hcLo hcHi hs1.1 hs1.2
   have hcos_add:Real.cos (((k+1:ℕ):O) * δ) =
       Real.cos ((k:O) * δ)*Real.cos δ - Real.sin ((k:O) * δ)*Real.sin δ := by
     rw [Nat.cast_succ,add_mul,one_mul,Real.cos_add]
   have hsin_add:Real.sin (((k+1:ℕ):O) * δ) =
       Real.sin ((k:O) * δ)*Real.cos δ + Real.cos ((k:O) * δ)*Real.sin δ := by
     rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
   have hc_bd:=Real.neg_one_le_cos (((k+1:ℕ):O) * δ)
   have hc_bd2:=Real.cos_le_one (((k+1:ℕ):O) * δ)
   have hs_bd:=Real.neg_one_le_sin (((k+1:ℕ):O) * δ)
   have hs_bd2:=Real.sin_le_one (((k+1:ℕ):O) * δ)
   refine ⟨?_,?_,?_,?_⟩
   . rw [div_le_iff₀ hQc]
     have h1:(-(Qc:ℤ):O)<=Real.cos (((k+1:ℕ):O) * δ)*(Qc:O):=by
       push_cast at hc_bd ⊢;nlinarith
     have h2:((mulIntLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cHi c1Lo c1Hi -
         mulIntHi (rotAt c1Lo c1Hi s1Lo s1Hi k).sLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sHi s1Lo s1Hi:ℤ):O) <=
         Real.cos (((k+1:ℕ):O) * δ)*(Qc:O):=by
       rw [hcos_add];push_cast
       have:=(div_le_iff₀ hQc).mp hcc.1
       have:=(le_div_iff₀ hQc).mp hss.2
       linarith
     exact_mod_cast max_le h1 h2
   . rw [le_div_iff₀ hQc]
     have h1:Real.cos (((k+1:ℕ):O) * δ)*(Qc:O)<=((Qc:ℤ):O):=by
       push_cast at hc_bd2 ⊢;nlinarith
     have h2:Real.cos (((k+1:ℕ):O) * δ)*(Qc:O) <=
         ((mulIntHi (rotAt c1Lo c1Hi s1Lo s1Hi k).cLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cHi c1Lo c1Hi -
         mulIntLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sHi s1Lo s1Hi:ℤ):O):=by
       rw [hcos_add];push_cast
       have:=(le_div_iff₀ hQc).mp hcc.2
       have:=(div_le_iff₀ hQc).mp hss.1
       linarith
     exact_mod_cast le_min h1 h2
   . rw [div_le_iff₀ hQc]
     have h1:(-(Qc:ℤ):O)<=Real.sin (((k+1:ℕ):O) * δ)*(Qc:O):=by
       push_cast at hs_bd ⊢;nlinarith
     have h2:((mulIntLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sHi c1Lo c1Hi +
         mulIntLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cHi s1Lo s1Hi:ℤ):O) <=
         Real.sin (((k+1:ℕ):O) * δ)*(Qc:O):=by
       rw [hsin_add];push_cast
       have:=(div_le_iff₀ hQc).mp hsc.1
       have:=(div_le_iff₀ hQc).mp hcs.1
       linarith
     exact_mod_cast max_le h1 h2
   . rw [le_div_iff₀ hQc]
     have h1:Real.sin (((k+1:ℕ):O) * δ)*(Qc:O)<=((Qc:ℤ):O):=by
       push_cast at hs_bd2 ⊢;nlinarith
     have h2:Real.sin (((k+1:ℕ):O) * δ)*(Qc:O) <=
         ((mulIntHi (rotAt c1Lo c1Hi s1Lo s1Hi k).sLo (rotAt c1Lo c1Hi s1Lo s1Hi k).sHi c1Lo c1Hi +
         mulIntHi (rotAt c1Lo c1Hi s1Lo s1Hi k).cLo (rotAt c1Lo c1Hi s1Lo s1Hi k).cHi s1Lo s1Hi:ℤ):O):=by
       rw [hsin_add];push_cast
       have:=(le_div_iff₀ hQc).mp hsc.2
       have:=(le_div_iff₀ hQc).mp hcs.2
       linarith
     exact_mod_cast le_min h1 h2
def checkOneF (d:ℕ) (st:RotState) (fn fp:ℕ):Bool :=
 let dZ:ℤ:=d
 let radLo:ℤ:=dZ*(dZ+3)*(Qc:ℤ) - 4*(dZ+2)*st.cHi
 let radHi:ℤ:=dZ*(dZ+3)*(Qc:ℤ) - 4*(dZ+2)*st.cLo
 let anLo:ℤ:=(dZ+2)*((fn:ℤ) - 1) - (Q:ℤ)
 let anHi:ℤ:=(dZ+2)*((fn:ℤ)+1) - (Q:ℤ)
 let apLo:ℤ:=max 0 ((dZ+2)*((fp:ℤ) - 1)+(Q:ℤ))
 let apHi:ℤ:=(dZ+2)*((fp:ℤ)+1)+(Q:ℤ)
 decide (0 < radLo/\0<=anLo /\
   anLo*anLo*dZ*(Qc:ℤ)<=(Q:ℤ)*(Q:ℤ)*radLo /\
   (Q:ℤ)*(Q:ℤ)*radHi<=anHi*anHi*dZ*(Qc:ℤ) /\
   apLo*apLo*dZ*(Qc:ℤ)<=(Q:ℤ)*(Q:ℤ)*radLo /\
   (Q:ℤ)*(Q:ℤ)*radHi<=apHi*apHi*dZ*(Qc:ℤ))
def checkFTblAux (d:ℕ) (c1Lo c1Hi s1Lo s1Hi:ℤ) (st:RotState) :
   List ℕ->List ℕ->Bool
 | [],[]=>true
 | fn :: fns,fp :: fps =>
   if checkOneF d st fn fp then
     checkFTblAux d c1Lo c1Hi s1Lo s1Hi (rotNext c1Lo c1Hi s1Lo s1Hi st) fns fps
   else false
 | _,_=>false
def checkFTbl (d:ℕ) (c1Lo c1Hi s1Lo s1Hi:ℤ) (fNeg fPos:List ℕ):Bool :=
 checkFTblAux d c1Lo c1Hi s1Lo s1Hi ⟨Qc,Qc,0,0⟩ fNeg fPos
lemma checkOneF_sound {d:ℕ} (hd:4<=d) {t:O} {st:RotState} {fn fp:ℕ}
   (hcLo:(st.cLo:O)/(Qc:O)<=Real.cos t)
   (hcHi:Real.cos t<=(st.cHi:O)/(Qc:O))
   (hok:checkOneF d st fn fp=true) :
   |fFun d (-1) t - (-(fn:O)/(Q:O))| <= 1/(Q:O) /\
   |fFun d 1 t - ((fp:O)/(Q:O))| <= 1/(Q:O):=by
 unfold checkOneF at hok
 simp only [decide_eq_true_eq] at hok
 obtain ⟨hrad,hanLo,hn1,hn2,hp1,hp2⟩:=hok
 have hQ:(0:O) < (Q:O):=by norm_num [Q]
 have hQc:(0:O) < (Qc:O):=by norm_num [Qc]
 have hd_pos:(0:O) < (d:O):=by positivity
 have hd2_pos:(0:O) < (d:O)+2:=by positivity
 let R:=Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t)
 have hR_nn:0<=R:=Real.sqrt_nonneg _
 have hR_sq:R^2=((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t :=
   Real.sq_sqrt (rad_pos hd t).le
 have hrad_lo:((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cHi:O)) <=
     R^2*(d:O)*(Qc:O):=by
   rw [hR_sq]
   have h1:Real.cos t*(Qc:O)<=(st.cHi:O):=by rwa [le_div_iff₀ hQc] at hcHi
   have h2:(((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t)*(d:O)*(Qc:O) =
       (d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(Real.cos t*(Qc:O)):=by
     field_simp
   rw [h2];nlinarith
 have hrad_hi:R^2*(d:O)*(Qc:O) <=
     ((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cLo:O)):=by
   rw [hR_sq]
   have h1:(st.cLo:O)<=Real.cos t*(Qc:O):=by rwa [div_le_iff₀ hQc] at hcLo
   have h2:(((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t)*(d:O)*(Qc:O) =
       (d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(Real.cos t*(Qc:O)):=by
     field_simp
   rw [h2];nlinarith
 have hn1R:(((d:O)+2)*((fn:O) - 1) - (Q:O))^2*(d:O)*(Qc:O) <=
     (Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cHi:O)):=by
   have hcast:(((((d:ℤ)+2)*((fn:ℤ) - 1) - (Q:ℤ))*(((d:ℤ)+2)*((fn:ℤ) - 1) - (Q:ℤ)) *
       (d:ℤ)*(Qc:ℤ):ℤ):O) <=
       ((((Q:ℤ)*(Q:ℤ)*((d:ℤ)*((d:ℤ)+3)*(Qc:ℤ) - 4*((d:ℤ)+2)*st.cHi):ℤ):O)):=by
     exact_mod_cast hn1
   push_cast at hcast;linarith only [hcast]
 have hn2R:(Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cLo:O)) <=
     (((d:O)+2)*((fn:O)+1) - (Q:O))^2*(d:O)*(Qc:O):=by
   have hcast:((((Q:ℤ)*(Q:ℤ)*((d:ℤ)*((d:ℤ)+3)*(Qc:ℤ) - 4*((d:ℤ)+2)*st.cLo):ℤ):O)) <=
       (((((d:ℤ)+2)*((fn:ℤ)+1) - (Q:ℤ))*(((d:ℤ)+2)*((fn:ℤ)+1) - (Q:ℤ)) *
       (d:ℤ)*(Qc:ℤ):ℤ):O):=by exact_mod_cast hn2
   push_cast at hcast;linarith only [hcast]
 have hanLoR:0<=((d:O)+2)*((fn:O) - 1) - (Q:O):=by
   have hcast:(0:O)<=((((d:ℤ)+2)*((fn:ℤ) - 1) - (Q:ℤ):ℤ):O):=by exact_mod_cast hanLo
   push_cast at hcast;exact hcast
 have hanHiR:0<=((d:O)+2)*((fn:O)+1) - (Q:O):=by linarith only [hanLoR,hd2_pos]
 have hQ2_nn:0<=(Q:O)^2:=sq_nonneg _
 have hdQc_pos:0 < (d:O)*(Qc:O):=mul_pos hd_pos hQc
 have hQR_nn:0<=(Q:O)*R:=mul_nonneg hQ.le hR_nn
 have hRn1:((d:O)+2)*((fn:O) - 1) - (Q:O)<=(Q:O)*R:=by
   have h1:(Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cHi:O)) <=
       (Q:O)^2*(R^2*(d:O)*(Qc:O)):=mul_le_mul_of_nonneg_left hrad_lo hQ2_nn
   have hmul:(((d:O)+2)*((fn:O) - 1) - (Q:O))^2*((d:O)*(Qc:O)) <=
       ((Q:O)*R)^2*((d:O)*(Qc:O)):=by linarith only [hn1R,h1]
   exact leSqNn (le_of_mul_le_mul_right hmul hdQc_pos) hQR_nn
 have hRn2:(Q:O)*R<=((d:O)+2)*((fn:O)+1) - (Q:O):=by
   have h1:(Q:O)^2*(R^2*(d:O)*(Qc:O)) <=
       (Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cLo:O)) :=
     mul_le_mul_of_nonneg_left hrad_hi hQ2_nn
   have hmul:((Q:O)*R)^2*((d:O)*(Qc:O)) <=
       (((d:O)+2)*((fn:O)+1) - (Q:O))^2*((d:O)*(Qc:O)):=by linarith only [hn2R,h1]
   exact leSqNn (le_of_mul_le_mul_right hmul hdQc_pos) hanHiR
 have hp1R:(max (0:O) (((d:O)+2)*((fp:O) - 1)+(Q:O)))^2*(d:O)*(Qc:O) <=
     (Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cHi:O)):=by
   have hcast:(((max (0:ℤ) (((d:ℤ)+2)*((fp:ℤ) - 1)+(Q:ℤ))) *
       (max (0:ℤ) (((d:ℤ)+2)*((fp:ℤ) - 1)+(Q:ℤ)))*(d:ℤ)*(Qc:ℤ):ℤ):O) <=
       ((((Q:ℤ)*(Q:ℤ)*((d:ℤ)*((d:ℤ)+3)*(Qc:ℤ) - 4*((d:ℤ)+2)*st.cHi):ℤ):O)):=by
     exact_mod_cast hp1
   push_cast at hcast;linarith only [hcast]
 have hp2R:(Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cLo:O)) <=
     (((d:O)+2)*((fp:O)+1)+(Q:O))^2*(d:O)*(Qc:O):=by
   have hcast:((((Q:ℤ)*(Q:ℤ)*((d:ℤ)*((d:ℤ)+3)*(Qc:ℤ) - 4*((d:ℤ)+2)*st.cLo):ℤ):O)) <=
       (((((d:ℤ)+2)*((fp:ℤ)+1)+(Q:ℤ))*(((d:ℤ)+2)*((fp:ℤ)+1)+(Q:ℤ)) *
       (d:ℤ)*(Qc:ℤ):ℤ):O):=by exact_mod_cast hp2
   push_cast at hcast;linarith only [hcast]
 have hRp1:((d:O)+2)*((fp:O) - 1)+(Q:O)<=(Q:O)*R:=by
   have h1:(Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cHi:O)) <=
       (Q:O)^2*(R^2*(d:O)*(Qc:O)):=mul_le_mul_of_nonneg_left hrad_lo hQ2_nn
   have hmul:(max (0:O) (((d:O)+2)*((fp:O) - 1)+(Q:O)))^2*((d:O)*(Qc:O)) <=
       ((Q:O)*R)^2*((d:O)*(Qc:O)):=by linarith only [hp1R,h1]
   exact le_trans (le_max_right _ _) (leSqNn (le_of_mul_le_mul_right hmul hdQc_pos) hQR_nn)
 have hRp2:(Q:O)*R<=((d:O)+2)*((fp:O)+1)+(Q:O):=by
   have hnn:0<=((d:O)+2)*((fp:O)+1)+(Q:O):=by positivity
   have h1:(Q:O)^2*(R^2*(d:O)*(Qc:O)) <=
       (Q:O)^2*((d:O)*((d:O)+3)*(Qc:O) - 4*((d:O)+2)*(st.cLo:O)) :=
     mul_le_mul_of_nonneg_left hrad_hi hQ2_nn
   have hmul:((Q:O)*R)^2*((d:O)*(Qc:O)) <=
       (((d:O)+2)*((fp:O)+1)+(Q:O))^2*((d:O)*(Qc:O)):=by linarith only [hp2R,h1]
   exact leSqNn (le_of_mul_le_mul_right hmul hdQc_pos) hnn
 constructor
 . rw [abs_le]
   have hf:fFun d (-1) t=(-R - 1)/((d:O)+2):=by unfold fFun;dsimp only [R];ring
   rw [hf]
   constructor
   . rw [le_sub_iff_add_le,le_div_iff₀ hd2_pos]
     have hmul:(-(fn:O) - 1)/(Q:O)*((d:O)+2) <= -R - 1:=by
       rw [div_mul_eq_mul_div,div_le_iff₀ hQ];linarith only [hRn2]
     have heq:(-(1/(Q:O))+(-(fn:O))/(Q:O))*((d:O)+2) =
         (-(fn:O) - 1)/(Q:O)*((d:O)+2):=by ring
     linarith only [hmul,heq]
   . rw [sub_le_iff_le_add,div_le_iff₀ hd2_pos]
     have hmul : -R - 1<=(1 - (fn:O))/(Q:O)*((d:O)+2):=by
       rw [div_mul_eq_mul_div,le_div_iff₀ hQ];linarith only [hRn1]
     have heq:(1/(Q:O)+(-(fn:O))/(Q:O))*((d:O)+2) =
         (1 - (fn:O))/(Q:O)*((d:O)+2):=by ring
     linarith only [hmul,heq]
 . rw [abs_le]
   have hf:fFun d 1 t=(R - 1)/((d:O)+2):=by unfold fFun;dsimp only [R];ring
   rw [hf]
   constructor
   . rw [le_sub_iff_add_le,le_div_iff₀ hd2_pos]
     have hmul:((fp:O) - 1)/(Q:O)*((d:O)+2)<=R - 1:=by
       rw [div_mul_eq_mul_div,div_le_iff₀ hQ];linarith only [hRp1]
     have heq:(-(1/(Q:O))+(fp:O)/(Q:O))*((d:O)+2) =
         ((fp:O) - 1)/(Q:O)*((d:O)+2):=by ring
     linarith only [hmul,heq]
   . rw [sub_le_iff_le_add,div_le_iff₀ hd2_pos]
     have hmul:R - 1<=((fp:O)+1)/(Q:O)*((d:O)+2):=by
       rw [div_mul_eq_mul_div,le_div_iff₀ hQ];linarith only [hRp2]
     have heq:(1/(Q:O)+(fp:O)/(Q:O))*((d:O)+2) =
         ((fp:O)+1)/(Q:O)*((d:O)+2):=by ring
     linarith only [hmul,heq]
lemma checkFTblAux_get {d:ℕ} (hd:4<=d) {δ : O} {c1Lo c1Hi s1Lo s1Hi:ℤ}
   (hc1:(c1Lo:O)/(Qc:O)<=Real.cos δ /\ Real.cos δ <= (c1Hi:O)/(Qc:O))
   (hs1:(s1Lo:O)/(Qc:O)<=Real.sin δ /\ Real.sin δ <= (s1Hi:O)/(Qc:O)) :
   ∀ (k0:ℕ) (fns fps:List ℕ),
     checkFTblAux d c1Lo c1Hi s1Lo s1Hi (rotAt c1Lo c1Hi s1Lo s1Hi k0) fns fps=true ->
     ∀ j (hj1:j < fns.length) (hj2:j < fps.length),
       |fFun d (-1) (((k0+j:ℕ):O) * δ) - (-(fns[j]:O)/(Q:O))| <= 1/(Q:O) /\
       |fFun d 1 (((k0+j:ℕ):O) * δ) - ((fps[j]:O)/(Q:O))| <= 1/(Q:O):=by
 intro k0 fns
 induction fns generalizing k0 with
 | nil=>intro fps _ j hj1;simp at hj1
 | cons fn fns ih =>
   intro fps hok j hj1 hj2
   cases fps with
   | nil=>simp at hj2
   | cons fp fps =>
     unfold checkFTblAux at hok
     split_ifs at hok with h1
     cases j with
     | zero =>
       simp only [Nat.add_zero,List.getElem_cons_zero]
       have hrot:=rotAt_sound hc1 hs1 k0
       exact checkOneF_sound hd hrot.1 hrot.2.1 h1
     | succ j =>
       simp only [List.getElem_cons_succ]
       have heq:k0+(j+1)=(k0+1)+j:=by omega
       rw [heq]
       exact ih (k0+1) fps hok j (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
lemma fFun_symm {d M_half k:ℕ} (hM:0 < M_half) (hk:k<=2*M_half) (sgn:O) :
   fFun d sgn (((2*M_half - k:ℕ):O)*delta M_half)=fFun d sgn ((k:O)*delta M_half):=by
 unfold fFun
 have hcos:Real.cos (((2*M_half - k:ℕ):O)*delta M_half) =
     Real.cos ((k:O)*delta M_half):=by
   rw [Nat.cast_sub hk,sub_mul,<- tpMd hM,Real.cos_two_pi_sub]
 rw [hcos]
lemma fFun_neg_nonpos {d:ℕ} (hd:4<=d) (t:O):fFun d (-1) t<=0:=by
 unfold fFun
 have hsq:0<=Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t) :=
   Real.sqrt_nonneg _
 have hd2:(0:O) < (d:O)+2:=by positivity
 exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
lemma fFun_pos_nonneg {d:ℕ} (hd:4<=d) (t:O):0<=fFun d 1 t:=by
 unfold fFun
 have hd_pos:(0:O) < d:=by positivity
 have hd2:(0:O) < (d:O)+2:=by positivity
 have h4:(4:O)<=d:=by exact_mod_cast hd
 have hrad:1<=((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t:=by
   have hc:Real.cos t<=1:=Real.cos_le_one t
   have hB:0<=4*((d:O)+2)/d:=by positivity
   have h1:(4*((d:O)+2)/d)*Real.cos t<=4*((d:O)+2)/d:=by nlinarith
   have h2:4*((d:O)+2)/d<=(d:O)+2:=by
     rw [div_le_iff₀ hd_pos];nlinarith
   linarith
 have hsq:1<=Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t):=by
   rw [<- Real.sqrt_one];exact Real.sqrt_le_sqrt hrad
 exact div_nonneg (by linarith) hd2.le
lemma fFsa {d:ℕ} (hd:4<=d) {e:ℤ} (he:e = -1\/e=1) (t:O) :
   fFun d (e:O) t=(e:O) * |fFun d (e:O) t| := by
 rcases he with rfl | rfl
 . simp only [Int.cast_neg,Int.cast_one,abs_of_nonpos (fFun_neg_nonpos hd t)];ring
 . simp only [Int.cast_one,one_mul,abs_of_nonneg (fFun_pos_nonneg hd t)]
lemma fFper {d:ℕ} (sgn t:O) (m:ℤ) :
   fFun d sgn (t - 2*Real.pi*(m:O))=fFun d sgn t:=by
 unfold fFun
 have hcos:Real.cos (t - 2*Real.pi*(m:O))=Real.cos t:=by
   rw [show t - 2*Real.pi*(m:O)=t+((-m:ℤ):O)*(2*Real.pi) by push_cast;ring]
   exact Real.cos_add_int_mul_two_pi t (-m)
 rw [hcos]
structure DBd (d:ℕ) where
 uNeg:O
 uPos:O
 v:O
 huNeg_nn:0<=uNeg
 huNeg_le:uNeg<=1
 huPos_nn:0<=uPos
 huPos_le:uPos<=1
 hv_nn:0<=v
 hfNeg:∀ t,|fFun d (-1) t| <= uNeg
 hfPos:∀ t,|fFun d 1 t| <= uPos
 hf1:∀ e:ℤ,(e = -1\/e=1)->∀ t,|fFun' d (e:O) t| <= v
 hf2:∀ e:ℤ,(e = -1\/e=1)->∀ t,|fFun'' d (e:O) t| <= v
def DBd.uOf {d:ℕ} (B:DBd d) (e:ℤ):O :=
 if e = -1 then B.uNeg else B.uPos
lemma DBd.uOf_nn {d:ℕ} (B:DBd d) (e:ℤ):0<=B.uOf e:=by
 unfold DBd.uOf;split_ifs <;> [exact B.huNeg_nn;exact B.huPos_nn]
lemma DBd.uOf_le {d:ℕ} (B:DBd d) (e:ℤ):B.uOf e<=1:=by
 unfold DBd.uOf;split_ifs <;> [exact B.huNeg_le;exact B.huPos_le]
lemma DBd.hf_abs {d:ℕ} (B:DBd d) {e:ℤ} (he:e = -1\/e=1) (t:O) :
   |fFun d (e:O) t| <= B.uOf e:=by
 rcases he with rfl | rfl
 . simpa [DBd.uOf] using B.hfNeg t
 . simpa [DBd.uOf] using B.hfPos t
def Tp (p:ℕ) (u v:O):O :=
 match p with
 | 0=>0
 | 1=>v
 | p=>(p:O)*v*u^(p - 1)+(p:O)*((p - 1:ℕ):O)*v^2*u^(p - 2)
def D1p (p:ℕ) (u v:O):O :=
 match p with
 | 0=>0
 | p=>(p:O)*v*u^(p - 1)
lemma Tp_nonneg (p:ℕ) {u v:O} (hu:0<=u) (hv:0<=v):0<=Tp p u v:=by
 cases p with
 | zero=>simp [Tp]
 | succ p =>
   cases p with
   | zero=>simpa [Tp] using hv
   | succ p=>simp only [Tp];positivity
lemma D1p_nonneg (p:ℕ) {u v:O} (hu:0<=u) (hv:0<=v):0<=D1p p u v:=by
 cases p with
 | zero=>simp [D1p]
 | succ p=>simp only [D1p];positivity
noncomputable def fPow1 (d p:ℕ) (sgn t:O):O :=
 match p with
 | 0=>0
 | p=>(p:O)*fFun d sgn t^(p - 1)*fFun' d sgn t
noncomputable def fPow2 (d p:ℕ) (sgn t:O):O :=
 match p with
 | 0=>0
 | 1=>fFun'' d sgn t
 | p=>(p:O)*fFun d sgn t^(p - 1)*fFun'' d sgn t +
     (p:O)*((p - 1:ℕ):O)*fFun d sgn t^(p - 2)*fFun' d sgn t^2
lemma hdFP {d:ℕ} (hd:4<=d) (p:ℕ) (sgn t:O) :
   HasDerivAt (fun x=>fFun d sgn x^p) (fPow1 d p sgn t) t:=by
 cases p with
 | zero=>simpa [fPow1] using hasDerivAt_const t (1:O)
 | succ p =>
   have h1:HasDerivAt (fun x=>fFun d sgn x^(p+1))
       (((p+1:ℕ):O)*fFun d sgn t^p*fFun' d sgn t) t :=
     (hdFF hd sgn t).pow (p+1)
   exact h1.congr_deriv (by simp [fPow1,mul_assoc])
lemma hdFP1 {d:ℕ} (hd:4<=d) (p:ℕ) (sgn t:O) :
   HasDerivAt (fun x=>fPow1 d p sgn x) (fPow2 d p sgn t) t:=by
 cases p with
 | zero=>simpa [fPow1,fPow2] using hasDerivAt_const t (0:O)
 | succ p =>
   cases p with
   | zero =>
     have h1:(fun x=>fPow1 d 1 sgn x)=(fun x=>fFun' d sgn x):=by
       funext x;simp [fPow1]
     rw [h1]
     exact (hdFF' hd sgn t).congr_deriv (by simp [fPow2])
   | succ p =>
     have hP:HasDerivAt (fun x=>fFun d sgn x^(p+1))
         (((p+1:ℕ):O)*fFun d sgn t^p*fFun' d sgn t) t :=
       (hdFF hd sgn t).pow (p+1)
     have hA:HasDerivAt (fun x=>((p+2:ℕ):O)*fFun d sgn x^(p+1))
         (((p+2:ℕ):O)*(((p+1:ℕ):O)*fFun d sgn t^p*fFun' d sgn t)) t :=
       hP.const_mul ((p+2:ℕ):O)
     have hM:HasDerivAt (fun x=>((p+2:ℕ):O)*fFun d sgn x^(p+1)*fFun' d sgn x)
         ((((p+2:ℕ):O)*(((p+1:ℕ):O)*fFun d sgn t^p*fFun' d sgn t))*fFun' d sgn t +
           (((p+2:ℕ):O)*fFun d sgn t^(p+1))*fFun'' d sgn t) t :=
       hA.mul (hdFF' hd sgn t)
     have hfn:(fun x=>fPow1 d (p+2) sgn x) =
         (fun x=>((p+2:ℕ):O)*fFun d sgn x^(p+1)*fFun' d sgn x):=rfl
     rw [hfn]
     exact hM.congr_deriv (by simp only [fPow2,show p+2 - 1=p+1 by omega,show p+2 - 2=p by omega];ring)
lemma abs_fPow1_le {d:ℕ} (B:DBd d) {e:ℤ} (he:e = -1\/e=1) (p:ℕ) (t:O) :
   |fPow1 d p (e:O) t| <= D1p p (B.uOf e) B.v:=by
 cases p with
 | zero=>simp [fPow1,D1p]
 | succ p =>
   unfold fPow1 D1p
   simp only [Nat.succ_sub_one,abs_mul,abs_pow,Nat.abs_cast]
   have h1 : |fFun d (e:O) t| ^ p<=B.uOf e^p :=
     pow_le_pow_left₀ (abs_nonneg _) (B.hf_abs he t) p
   have h2 : |fFun' d (e:O) t| <= B.v:=B.hf1 e he t
   have hnn:0<=B.uOf e:=B.uOf_nn e
   have hv:0<=B.v:=B.hv_nn
   have hp:(0:O)<=((p+1:ℕ):O):=by positivity
   calc ((p+1:ℕ):O) * |fFun d (e:O) t| ^ p * |fFun' d (e:O) t|
       <= ((p+1:ℕ):O)*B.uOf e^p*B.v:=by gcongr
     _=((p+1:ℕ):O)*B.v*B.uOf e^p:=by ring
lemma afP2 {d:ℕ} (B:DBd d) {e:ℤ} (he:e = -1\/e=1) (p:ℕ) (t:O) :
   |fPow2 d p (e:O) t| <= Tp p (B.uOf e) B.v:=by
 cases p with
 | zero=>simp [fPow2,Tp]
 | succ p =>
   cases p with
   | zero=>simpa [fPow2,Tp] using B.hf2 e he t
   | succ p =>
     unfold fPow2 Tp
     simp only [show p+2 - 1=p+1 by omega,show p+2 - 2=p by omega]
     have hf : |fFun d (e:O) t| <= B.uOf e:=B.hf_abs he t
     have hf1 : |fFun' d (e:O) t| <= B.v:=B.hf1 e he t
     have hf2 : |fFun'' d (e:O) t| <= B.v:=B.hf2 e he t
     have hu_nn:0<=B.uOf e:=B.uOf_nn e
     have hv_nn:0<=B.v:=B.hv_nn
     have h1 : |((p+2:ℕ):O)*fFun d (e:O) t^(p+1)*fFun'' d (e:O) t| <=
         ((p+2:ℕ):O)*B.v*B.uOf e^(p+1):=by
       rw [abs_mul,abs_mul,abs_pow,Nat.abs_cast]
       have:=pow_le_pow_left₀ (abs_nonneg _) hf (p+1)
       calc ((p+2:ℕ):O) * |fFun d (e:O) t| ^ (p+1) * |fFun'' d (e:O) t|
           <= ((p+2:ℕ):O)*B.uOf e^(p+1)*B.v:=by gcongr
         _=((p+2:ℕ):O)*B.v*B.uOf e^(p+1):=by ring
     have h2 : |((p+2:ℕ):O)*((p+1:ℕ):O)*fFun d (e:O) t^p*fFun' d (e:O) t^2| <=
         ((p+2:ℕ):O)*((p+1:ℕ):O)*B.v^2*B.uOf e^p:=by
       rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,Nat.abs_cast,Nat.abs_cast]
       have ha:=pow_le_pow_left₀ (abs_nonneg _) hf p
       have hb:=pow_le_pow_left₀ (abs_nonneg _) hf1 2
       calc ((p+2:ℕ):O)*((p+1:ℕ):O) * |fFun d (e:O) t| ^ p * |fFun' d (e:O) t| ^ 2
           <= ((p+2:ℕ):O)*((p+1:ℕ):O)*B.uOf e^p*B.v^2:=by gcongr
         _=((p+2:ℕ):O)*((p+1:ℕ):O)*B.v^2*B.uOf e^p:=by ring
     exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
def mPm:Fin 14->ℕ
 | ⟨0,_⟩=>1 | ⟨1,_⟩=>0
 | ⟨2,_⟩=>2 | ⟨3,_⟩=>1 | ⟨4,_⟩=>0
 | ⟨5,_⟩=>3 | ⟨6,_⟩=>2 | ⟨7,_⟩=>1 | ⟨8,_⟩=>0
 | ⟨9,_⟩=>4 | ⟨10,_⟩=>3 | ⟨11,_⟩=>2 | ⟨12,_⟩=>1 | ⟨13,_⟩=>0
def mQm:Fin 14->ℕ
 | ⟨0,_⟩=>0 | ⟨1,_⟩=>1
 | ⟨2,_⟩=>0 | ⟨3,_⟩=>1 | ⟨4,_⟩=>2
 | ⟨5,_⟩=>0 | ⟨6,_⟩=>1 | ⟨7,_⟩=>2 | ⟨8,_⟩=>3
 | ⟨9,_⟩=>0 | ⟨10,_⟩=>1 | ⟨11,_⟩=>2 | ⟨12,_⟩=>3 | ⟨13,_⟩=>4
def mVl (k:Fin 14) (x y:O):O:=x^mPm k*y^mQm k
noncomputable def muVal (d:ℕ) (k:Fin 14) (a:O):O :=
 match k.val with
 | 2=>1/(d:O)
 | 3=>a/(d:O)
 | 4=>1/(d:O)
 | 9=>3/((d:O)*((d:O)+2))
 | 10=>3*a/((d:O)*((d:O)+2))
 | 11=>(1+2*a^2)/((d:O)*((d:O)+2))
 | 12=>3*a/((d:O)*((d:O)+2))
 | 13=>3/((d:O)*((d:O)+2))
 | _=>0
noncomputable def mVal (d N K:ℕ) (k:Fin 14) (a:O):O :=
 ((N:O)*muVal d k a - a^mPm k - a^mQm k)/(K:O)
noncomputable def muD2Bound (d:ℕ) (k:Fin 14) (ue v:O):O :=
 match k.val with
 | 3=>v/(d:O)
 | 10=>3*v/((d:O)*((d:O)+2))
 | 11=>2*Tp 2 ue v/((d:O)*((d:O)+2))
 | 12=>3*v/((d:O)*((d:O)+2))
 | _=>0
noncomputable def d2mB (d N K:ℕ) (k:Fin 14) (ue v:O):O :=
 ((N:O)*muD2Bound d k ue v+Tp (mPm k) ue v+Tp (mQm k) ue v)/(K:O)
noncomputable def d2aB (k:Fin 14) (ui uj v:O):O :=
 ui^mPm k*Tp (mQm k) uj v
noncomputable def d2bB (k:Fin 14) (ui uj v:O):O :=
 Tp (mPm k) ui v*uj^mQm k +
 2*D1p (mPm k) ui v*D1p (mQm k) uj v +
 ui^mPm k*Tp (mQm k) uj v
noncomputable def eIR (d N K M_half:ℕ) (uNeg uPos v:O) (e i_s j_s:ℤ) (k:Fin 14):O :=
 let δ := (31416:O)/(10000*(M_half:O))
 let ue:=if e = -1 then uNeg else uPos
 let ui:=if i_s = -1 then uNeg else uPos
 let uj:=if j_s = -1 then uNeg else uPos
 (δ ^ 2/8)*(d2mB d N K k ue v+d2aB k ui uj v+d2bB k ui uj v)+20/(Q:O)
noncomputable def gTR (M_half:ℕ) (uNeg uPos v:O) (e i_s j_s:ℤ):O :=
 let δ := (31416:O)/(10000*(M_half:O))
 let ue:=if e = -1 then uNeg else uPos
 let ui:=if i_s = -1 then uNeg else uPos
 let uj:=if j_s = -1 then uNeg else uPos
 let da:=v * δ / 2+v * δ ^ 2/8
 let dy:=v * δ
 (2*(ue+ui*uj)*da+2*(ui+ue*uj)*da+2*(uj+ue*ui)*dy)+20/(Q:O)
lemma dApp {M_half:ℕ} (hM:0 < M_half) :
   delta M_half<=(31416:O)/(10000*(M_half:O)):=by
 unfold delta
 have hpi:Real.pi<=31416/10000:=by linarith [Real.pi_lt_d4]
 have hM':(0:O) < M_half:=Nat.cast_pos.mpr hM
 rw [show (31416:O)/(10000*(M_half:O))=(31416/10000)/(M_half:O) by ring]
 exact div_le_div_of_nonneg_right hpi hM'.le
lemma hasDerivAt_muVal {d:ℕ} (hd:4<=d) (k:Fin 14) (sgn:O) :
   ∃ g1 g2:O->O,
     (∀ x,HasDerivAt (fun y=>muVal d k (fFun d sgn y)) (g1 x) x) /\
     (∀ x,HasDerivAt g1 (g2 x) x) /\
     ∀ B:DBd d,∀ e:ℤ,(e = -1\/e=1)->sgn=(e:O) ->
       ∀ x,|g2 x| <= muD2Bound d k (B.uOf e) B.v:=by
 fin_cases k
 all_goals
   simp only [muVal,muD2Bound]
 case «0» | «1» | «2» | «4» | «5» | «6» | «7» | «8» | «9» | «13» =>
   refine ⟨fun _=>0,fun _=>0,fun x=>hasDerivAt_const x _,fun x=>hasDerivAt_const x _,?_⟩
   intro _ _ _ _ _;simp
 case «3» =>
   refine ⟨fun x=>fFun' d sgn x/(d:O),fun x=>fFun'' d sgn x/(d:O),
     fun x=>(hdFF hd sgn x).div_const (d:O),
     fun x=>(hdFF' hd sgn x).div_const (d:O),?_⟩
   intro B e he hse x
   rw [hse,abs_div,Nat.abs_cast]
   exact div_le_div_of_nonneg_right (B.hf2 e he x) (Nat.cast_nonneg d)
 case «10» | «12» =>
   refine ⟨fun x=>3*fFun' d sgn x/((d:O)*((d:O)+2)),
     fun x=>3*fFun'' d sgn x/((d:O)*((d:O)+2)),
     fun x=>((hdFF hd sgn x).const_mul 3).div_const _,
     fun x=>((hdFF' hd sgn x).const_mul 3).div_const _,?_⟩
   intro B e he hse x
   have hden:(0:O) < (d:O)*((d:O)+2):=by positivity
   rw [hse,abs_div,abs_mul,abs_of_pos (by norm_num:(0:O) < 3),abs_of_pos hden]
   gcongr;exact B.hf2 e he x
 case «11» =>
   refine ⟨fun x=>2*fPow1 d 2 sgn x/((d:O)*((d:O)+2)),
     fun x=>2*fPow2 d 2 sgn x/((d:O)*((d:O)+2)),?_,?_,?_⟩
   . intro x
     have h1:=((hdFP hd 2 sgn x).const_mul 2).const_add (1:O)
     simpa using h1.div_const ((d:O)*((d:O)+2))
   . intro x
     exact ((hdFP1 hd 2 sgn x).const_mul 2).div_const _
   . intro B e he hse x
     have hden:(0:O) < (d:O)*((d:O)+2):=by positivity
     rw [hse,abs_div,abs_mul,abs_of_pos (by norm_num:(0:O) < 2),abs_of_pos hden]
     gcongr;exact afP2 B he 2 x
lemma monom_interp_2D {d N K M_half:ℕ} (hd:4<=d) (hK:0 < K) (hM:0 < M_half)
   (B:DBd d) {e i_s j_s:ℤ}
   (he:e = -1\/e=1) (hi:i_s = -1\/i_s=1) (hj:j_s = -1\/j_s=1)
   (k:Fin 14) {a0 b:ℕ} {α β : O}
   (hα0:(a0:O)*delta M_half <= α) (hα1 : α <= ((a0+1:ℕ):O)*delta M_half)
   (hβ0:(b:O)*delta M_half <= β) (hβ1 : β <= ((b+1:ℕ):O)*delta M_half) :
   let δ := delta M_half
   let s:=(α - (a0:O) * δ) / δ
   let t:=(β - (b:O) * δ) / δ
   let H (u v:O):=mVal d N K k (fFun d (e:O) u) -
     mVl k (fFun d (i_s:O) v) (fFun d (j_s:O) (v - u))
   |H α β - ((1 - s)*(1 - t)*H ((a0:O) * δ) ((b:O) * δ) +
     (1 - s)*t*H ((a0:O) * δ) (((b+1:ℕ):O) * δ) +
     s*(1 - t)*H (((a0+1:ℕ):O) * δ) ((b:O) * δ) +
     s*t*H (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ))| <=
   (δ ^ 2/8)*(d2mB d N K k (B.uOf e) B.v +
     d2aB k (B.uOf i_s) (B.uOf j_s) B.v +
     d2bB k (B.uOf i_s) (B.uOf j_s) B.v):=by
 dsimp only
 set δ := delta M_half
 have hδ : 0 < δ := delta_pos hM
 set s:=(α - (a0:O) * δ) / δ
 set t:=(β - (b:O) * δ) / δ
 have hs0:0<=s:=div_nonneg (by linarith) hδ.le
 have hs1:s<=1:=by
   rw [div_le_one hδ];push_cast at hα1;linarith
 have ht0:0<=t:=div_nonneg (by linarith) hδ.le
 have ht1:t<=1:=by
   rw [div_le_one hδ];push_cast at hβ1;linarith
 have hα_end:((a0+1:ℕ):O) * δ - (a0:O) * δ = δ := by push_cast;ring
 have hβ_end:((b+1:ℕ):O) * δ - (b:O) * δ = δ := by push_cast;ring
 set H:O->O->O:=fun u v=>mVal d N K k (fFun d (e:O) u) -
   mVl k (fFun d (i_s:O) v) (fFun d (j_s:O) (v - u))
 have hstepB : |H α β - ((1 - t)*H α ((b:O) * δ)+t*H α (((b+1:ℕ):O) * δ))| <=
     δ ^ 2/8*d2bB k (B.uOf i_s) (B.uOf j_s) B.v:=by
   let p:=mPm k
   let q:=mQm k
   let g:=fun v=>H α v
   let g1:=fun v => -(fPow1 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
     fFun d (i_s:O) v^p*fPow1 d q (j_s:O) (v - α))
   let g2:=fun v => -(fPow2 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
     2*fPow1 d p (i_s:O) v*fPow1 d q (j_s:O) (v - α) +
     fFun d (i_s:O) v^p*fPow2 d q (j_s:O) (v - α))
   have hg1:∀ v,HasDerivAt g (g1 v) v:=fun v=>by
     have hsub:HasDerivAt (fun y=>y - α) 1 v:=(hasDerivAt_id' v).sub_const α
     have hfq:HasDerivAt (fun y=>fFun d (j_s:O) (y - α)^q)
         (fPow1 d q (j_s:O) (v - α)) v:=by
       have h1:=(hdFP hd q (j_s:O) (v - α)).comp v hsub
       exact h1.congr_deriv (mul_one _)
     have hm:HasDerivAt (fun y=>fFun d (i_s:O) y^p*fFun d (j_s:O) (y - α)^q)
         (fPow1 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
           fFun d (i_s:O) v^p*fPow1 d q (j_s:O) (v - α)) v :=
       (hdFP hd p (i_s:O) v).mul hfq
     have hc:HasDerivAt g (-(fPow1 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
         fFun d (i_s:O) v^p*fPow1 d q (j_s:O) (v - α))) v :=
       hm.const_sub (mVal d N K k (fFun d (e:O) α))
     exact hc
   have hg2:∀ v,HasDerivAt g1 (g2 v) v:=fun v=>by
     have hsub:HasDerivAt (fun y=>y - α) 1 v:=(hasDerivAt_id' v).sub_const α
     have hfq:HasDerivAt (fun y=>fFun d (j_s:O) (y - α)^q)
         (fPow1 d q (j_s:O) (v - α)) v:=by
       have h1:=(hdFP hd q (j_s:O) (v - α)).comp v hsub
       exact h1.congr_deriv (mul_one _)
     have hfq1:HasDerivAt (fun y=>fPow1 d q (j_s:O) (y - α))
         (fPow2 d q (j_s:O) (v - α)) v:=by
       have h1:=(hdFP1 hd q (j_s:O) (v - α)).comp v hsub
       exact h1.congr_deriv (mul_one _)
     have hm1:HasDerivAt (fun y=>fPow1 d p (i_s:O) y*fFun d (j_s:O) (y - α)^q)
         (fPow2 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
           fPow1 d p (i_s:O) v*fPow1 d q (j_s:O) (v - α)) v :=
       (hdFP1 hd p (i_s:O) v).mul hfq
     have hm2:HasDerivAt (fun y=>fFun d (i_s:O) y^p*fPow1 d q (j_s:O) (y - α))
         (fPow1 d p (i_s:O) v*fPow1 d q (j_s:O) (v - α) +
           fFun d (i_s:O) v^p*fPow2 d q (j_s:O) (v - α)) v :=
       (hdFP hd p (i_s:O) v).mul hfq1
     have hsum:HasDerivAt g1
         (-((fPow2 d p (i_s:O) v*fFun d (j_s:O) (v - α)^q +
             fPow1 d p (i_s:O) v*fPow1 d q (j_s:O) (v - α)) +
           (fPow1 d p (i_s:O) v*fPow1 d q (j_s:O) (v - α) +
             fFun d (i_s:O) v^p*fPow2 d q (j_s:O) (v - α)))) v :=
       (hm1.add hm2).neg
     exact hsum.congr_deriv (by dsimp only [g2];ring)
   have hTpI:0<=Tp (mPm k) (B.uOf i_s) B.v:=Tp_nonneg _ (B.uOf_nn i_s) B.hv_nn
   have hTpJ:0<=Tp (mQm k) (B.uOf j_s) B.v:=Tp_nonneg _ (B.uOf_nn j_s) B.hv_nn
   have hD1I:0<=D1p (mPm k) (B.uOf i_s) B.v:=D1p_nonneg _ (B.uOf_nn i_s) B.hv_nn
   have hD1J:0<=D1p (mQm k) (B.uOf j_s) B.v:=D1p_nonneg _ (B.uOf_nn j_s) B.hv_nn
   have huI:0<=B.uOf i_s:=B.uOf_nn i_s
   have huJ:0<=B.uOf j_s:=B.uOf_nn j_s
   have hbd:∀ v ∈ Set.Icc ((b:O) * δ) (((b+1:ℕ):O) * δ),
       |g2 v| <= d2bB k (B.uOf i_s) (B.uOf j_s) B.v:=fun v _=>by
     dsimp only [g2,d2bB,p,q]
     rw [abs_neg]
     have hA : |fPow2 d (mPm k) (i_s:O) v*fFun d (j_s:O) (v - α)^mQm k| <=
         Tp (mPm k) (B.uOf i_s) B.v*B.uOf j_s^mQm k:=by
       rw [abs_mul,abs_pow]
       have:=afP2 B hi (mPm k) v
       have:=pow_le_pow_left₀ (abs_nonneg _) (B.hf_abs hj (v - α)) (mQm k)
       gcongr
     have hB : |2*fPow1 d (mPm k) (i_s:O) v*fPow1 d (mQm k) (j_s:O) (v - α)| <=
         2*D1p (mPm k) (B.uOf i_s) B.v*D1p (mQm k) (B.uOf j_s) B.v:=by
       rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:O) < 2)]
       have:=abs_fPow1_le B hi (mPm k) v
       have:=abs_fPow1_le B hj (mQm k) (v - α)
       gcongr
     have hC : |fFun d (i_s:O) v^mPm k*fPow2 d (mQm k) (j_s:O) (v - α)| <=
         B.uOf i_s^mPm k*Tp (mQm k) (B.uOf j_s) B.v:=by
       rw [abs_mul,abs_pow]
       have:=pow_le_pow_left₀ (abs_nonneg _) (B.hf_abs hi v) (mPm k)
       have:=afP2 B hj (mQm k) (v - α)
       gcongr
     exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hA hB)) hC)
   have hM2b:0<=d2bB k (B.uOf i_s) (B.uOf j_s) B.v:=by unfold d2bB;positivity
   have hint:=interp1D_abs (a:=(b:O) * δ) (b:=((b+1:ℕ):O) * δ)
     (by push_cast;linarith) hM2b (fun v _=>hg1 v) (fun v _=>hg2 v) hbd β ⟨hβ0,hβ1⟩
   rw [hβ_end] at hint
   dsimp only [g,t] at hint ⊢
   linarith only [hint,show d2bB k (B.uOf i_s) (B.uOf j_s) B.v * δ ^ 2/8 =
     δ ^ 2/8*d2bB k (B.uOf i_s) (B.uOf j_s) B.v by ring]
 have hstepA:∀ β':O,
     |H α β' - ((1 - s)*H ((a0:O) * δ) β'+s*H (((a0+1:ℕ):O) * δ) β')| <=
     δ ^ 2/8*(d2mB d N K k (B.uOf e) B.v+d2aB k (B.uOf i_s) (B.uOf j_s) B.v):=by
   intro β'
   obtain ⟨m1,m2,hm1,hm2,hmbd⟩:=hasDerivAt_muVal hd k (e:O)
   let p:=mPm k
   let q:=mQm k
   let g:=fun u=>H u β'
   let g1:=fun u=>((N:O)*m1 u - fPow1 d p (e:O) u - fPow1 d q (e:O) u)/(K:O) +
     fFun d (i_s:O) β'^p*fPow1 d q (j_s:O) (β' - u)
   let g2:=fun u=>((N:O)*m2 u - fPow2 d p (e:O) u - fPow2 d q (e:O) u)/(K:O) -
     fFun d (i_s:O) β'^p*fPow2 d q (j_s:O) (β' - u)
   have hg1:∀ u,HasDerivAt g (g1 u) u:=fun u=>by
     have hsub:HasDerivAt (fun y => β' - y) (-1) u:=(hasDerivAt_id' u).const_sub β'
     have hfq:HasDerivAt (fun y=>fFun d (j_s:O) (β' - y)^q)
         (fPow1 d q (j_s:O) (β' - u)*(-1)) u :=
       (hdFP hd q (j_s:O) (β' - u)).comp u hsub
     have hm:HasDerivAt (fun y=>mVal d N K k (fFun d (e:O) y))
         (((N:O)*m1 u - fPow1 d p (e:O) u - fPow1 d q (e:O) u)/(K:O)) u :=
       ((((hm1 u).const_mul (N:O)).sub (hdFP hd p (e:O) u)).sub
         (hdFP hd q (e:O) u)).div_const (K:O)
     have hr:HasDerivAt (fun y=>fFun d (i_s:O) β'^p*fFun d (j_s:O) (β' - y)^q)
         (fFun d (i_s:O) β'^p*(fPow1 d q (j_s:O) (β' - u)*(-1))) u :=
       hfq.const_mul (fFun d (i_s:O) β'^p)
     exact (hm.sub hr).congr_deriv (by dsimp only [g1];ring)
   have hg2:∀ u,HasDerivAt g1 (g2 u) u:=fun u=>by
     have hsub:HasDerivAt (fun y => β' - y) (-1) u:=(hasDerivAt_id' u).const_sub β'
     have hfq1:HasDerivAt (fun y=>fPow1 d q (j_s:O) (β' - y))
         (fPow2 d q (j_s:O) (β' - u)*(-1)) u :=
       (hdFP1 hd q (j_s:O) (β' - u)).comp u hsub
     have hm:HasDerivAt (fun y=>((N:O)*m1 y - fPow1 d p (e:O) y - fPow1 d q (e:O) y)/(K:O))
         (((N:O)*m2 u - fPow2 d p (e:O) u - fPow2 d q (e:O) u)/(K:O)) u :=
       ((((hm2 u).const_mul (N:O)).sub (hdFP1 hd p (e:O) u)).sub
         (hdFP1 hd q (e:O) u)).div_const (K:O)
     have hr:HasDerivAt (fun y=>fFun d (i_s:O) β'^p*fPow1 d q (j_s:O) (β' - y))
         (fFun d (i_s:O) β'^p*(fPow2 d q (j_s:O) (β' - u)*(-1))) u :=
       hfq1.const_mul (fFun d (i_s:O) β'^p)
     exact (hm.add hr).congr_deriv (by dsimp only [g2];ring)
   have hTpJ:0<=Tp (mQm k) (B.uOf j_s) B.v:=Tp_nonneg _ (B.uOf_nn j_s) B.hv_nn
   have huI:0<=B.uOf i_s:=B.uOf_nn i_s
   have hbd:∀ u ∈ Set.Icc ((a0:O) * δ) (((a0+1:ℕ):O) * δ),
       |g2 u| <= d2mB d N K k (B.uOf e) B.v+d2aB k (B.uOf i_s) (B.uOf j_s) B.v:=fun u _=>by
     dsimp only [g2,d2mB,d2aB,p,q]
     have hK':(0:O) < K:=Nat.cast_pos.mpr hK
     have hA : |((N:O)*m2 u - fPow2 d (mPm k) (e:O) u - fPow2 d (mQm k) (e:O) u)/(K:O)| <=
         ((N:O)*muD2Bound d k (B.uOf e) B.v+Tp (mPm k) (B.uOf e) B.v +
           Tp (mQm k) (B.uOf e) B.v)/(K:O):=by
       rw [abs_div,abs_of_pos hK']
       apply div_le_div_of_nonneg_right _ hK'.le
       have h1 : |(N:O)*m2 u| <= (N:O)*muD2Bound d k (B.uOf e) B.v:=by
         rw [abs_mul,Nat.abs_cast]
         exact mul_le_mul_of_nonneg_left (hmbd B e he rfl u) (Nat.cast_nonneg N)
       have h2:=afP2 B he (mPm k) u
       have h3:=afP2 B he (mQm k) u
       exact le_trans (abs_sub _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add h1 h2)) h3)
     have hB : |fFun d (i_s:O) β'^mPm k*fPow2 d (mQm k) (j_s:O) (β' - u)| <=
         B.uOf i_s^mPm k*Tp (mQm k) (B.uOf j_s) B.v:=by
       rw [abs_mul,abs_pow]
       have:=pow_le_pow_left₀ (abs_nonneg _) (B.hf_abs hi β') (mPm k)
       have:=afP2 B hj (mQm k) (β' - u)
       gcongr
     exact le_trans (abs_sub _ _) (add_le_add hA hB)
   have hM2a:0<=d2mB d N K k (B.uOf e) B.v+d2aB k (B.uOf i_s) (B.uOf j_s) B.v :=
     le_trans (abs_nonneg (g2 ((a0:O) * δ))) (hbd ((a0:O) * δ) ⟨le_refl _,by push_cast;linarith⟩)
   have hint:=interp1D_abs (a:=(a0:O) * δ) (b:=((a0+1:ℕ):O) * δ)
     (by push_cast;linarith) hM2a (fun u _=>hg1 u) (fun u _=>hg2 u) hbd α ⟨hα0,hα1⟩
   rw [hα_end] at hint
   dsimp only [g,s] at hint ⊢
   linarith only [hint,show (d2mB d N K k (B.uOf e) B.v+d2aB k (B.uOf i_s) (B.uOf j_s) B.v) * δ ^ 2/8 =
     δ ^ 2/8*(d2mB d N K k (B.uOf e) B.v+d2aB k (B.uOf i_s) (B.uOf j_s) B.v) by ring]
 have hA0:=hstepA ((b:O) * δ)
 have hA1:=hstepA (((b+1:ℕ):O) * δ)
 let E0:=H α ((b:O) * δ) - ((1 - s)*H ((a0:O) * δ) ((b:O) * δ) +
   s*H (((a0+1:ℕ):O) * δ) ((b:O) * δ))
 let E1:=H α (((b+1:ℕ):O) * δ) - ((1 - s)*H ((a0:O) * δ) (((b+1:ℕ):O) * δ) +
   s*H (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ))
 let EB:=H α β - ((1 - t)*H α ((b:O) * δ)+t*H α (((b+1:ℕ):O) * δ))
 have hsplit:H α β - ((1 - s)*(1 - t)*H ((a0:O) * δ) ((b:O) * δ) +
     (1 - s)*t*H ((a0:O) * δ) (((b+1:ℕ):O) * δ) +
     s*(1 - t)*H (((a0+1:ℕ):O) * δ) ((b:O) * δ) +
     s*t*H (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ)) =
     EB+(1 - t)*E0+t*E1:=by
   dsimp only [EB,E0,E1];ring
 rw [hsplit]
 have hcomb : |EB+(1 - t)*E0+t*E1| <= |EB| + (1 - t) * |E0| + t * |E1| := by
   have h1:=abs_add_le (EB+(1 - t)*E0) (t*E1)
   have h2:=abs_add_le EB ((1 - t)*E0)
   rw [abs_mul,abs_of_nonneg (by linarith:0<=1 - t)] at h2
   rw [abs_mul,abs_of_nonneg ht0] at h1
   linarith
 have hM0:(1 - t) * |E0| <= (1 - t)*(δ ^ 2/8*(d2mB d N K k (B.uOf e) B.v +
     d2aB k (B.uOf i_s) (B.uOf j_s) B.v)) :=
   mul_le_mul_of_nonneg_left hA0 (by linarith)
 have hM1:t * |E1| <= t*(δ ^ 2/8*(d2mB d N K k (B.uOf e) B.v +
     d2aB k (B.uOf i_s) (B.uOf j_s) B.v)) :=
   mul_le_mul_of_nonneg_left hA1 ht0
 linarith
structure Pow4 where
 x1:ℕ
 x2:ℕ
 x3:ℕ
 x4:ℕ
structure W14 where
 w0:ℕ
 w1:ℕ
 w2:ℕ
 w3:ℕ
 w4:ℕ
 w5:ℕ
 w6:ℕ
 w7:ℕ
 w8:ℕ
 w9:ℕ
 w10:ℕ
 w11:ℕ
 w12:ℕ
 w13:ℕ
def W14.get (w:W14):Fin 14->ℕ
 | ⟨0,_⟩=>w.w0 | ⟨1,_⟩=>w.w1 | ⟨2,_⟩=>w.w2 | ⟨3,_⟩=>w.w3
 | ⟨4,_⟩=>w.w4 | ⟨5,_⟩=>w.w5 | ⟨6,_⟩=>w.w6 | ⟨7,_⟩=>w.w7
 | ⟨8,_⟩=>w.w8 | ⟨9,_⟩=>w.w9 | ⟨10,_⟩=>w.w10 | ⟨11,_⟩=>w.w11
 | ⟨12,_⟩=>w.w12 | ⟨13,_⟩=>w.w13
def dot14 (w:W14) (x y:Pow4):ℕ :=
 let sQ:=w.w0*x.x1+w.w1*y.x1+w.w2*x.x2+w.w4*y.x2 +
   w.w5*x.x3+w.w8*y.x3+w.w9*x.x4+w.w13*y.x4
 let s1:=w.w3*x.x1+w.w6*x.x2+w.w10*x.x3
 let s2:=w.w7*x.x1+w.w11*x.x2
 let s3:=w.w12*x.x1
 sQ*Q+s1*y.x1+s2*y.x2+s3*y.x3
def evalY (w:W14) (sx s1 s2 s3:ℕ) (y:Pow4):ℕ :=
 let sQ:=Nat.add (Nat.add (Nat.add (Nat.add sx (Nat.mul w.w1 y.x1)) (Nat.mul w.w4 y.x2)) (Nat.mul w.w8 y.x3)) (Nat.mul w.w13 y.x4)
 Nat.add (Nat.add (Nat.add (Nat.mul sQ Q) (Nat.mul s1 y.x1)) (Nat.mul s2 y.x2)) (Nat.mul s3 y.x3)
lemma evalY_eq_dot14 (w:W14) (x y:Pow4) :
   evalY w
     (Nat.add (Nat.add (Nat.add (Nat.mul w.w0 x.x1) (Nat.mul w.w2 x.x2)) (Nat.mul w.w5 x.x3)) (Nat.mul w.w9 x.x4))
     (Nat.add (Nat.add (Nat.mul w.w3 x.x1) (Nat.mul w.w6 x.x2)) (Nat.mul w.w10 x.x3))
     (Nat.add (Nat.mul w.w7 x.x1) (Nat.mul w.w11 x.x2))
     (Nat.mul w.w12 x.x1) y=dot14 w x y:=by
 dsimp only [evalY,dot14];simp only [Nat.add_eq,Nat.mul_eq]
 have h:w.w0*x.x1+w.w2*x.x2+w.w5*x.x3+w.w9*x.x4+w.w1*y.x1+w.w4*y.x2+w.w8*y.x3+w.w13*y.x4 =
     w.w0*x.x1+w.w1*y.x1+w.w2*x.x2+w.w4*y.x2+w.w5*x.x3+w.w8*y.x3+w.w9*x.x4+w.w13*y.x4:=by omega
 rw [h]
def cCP (cL0 cR0 cL1 cR1:ℕ) (kwPos kwNeg:W14) (x yHi yLo:Pow4):Bool :=
 let sxN:=Nat.add (Nat.add (Nat.add (Nat.mul kwNeg.w0 x.x1) (Nat.mul kwNeg.w2 x.x2)) (Nat.mul kwNeg.w5 x.x3)) (Nat.mul kwNeg.w9 x.x4)
 let s1N:=Nat.add (Nat.add (Nat.mul kwNeg.w3 x.x1) (Nat.mul kwNeg.w6 x.x2)) (Nat.mul kwNeg.w10 x.x3)
 let s2N:=Nat.add (Nat.mul kwNeg.w7 x.x1) (Nat.mul kwNeg.w11 x.x2)
 let s3N:=Nat.mul kwNeg.w12 x.x1
 let sxP:=Nat.add (Nat.add (Nat.add (Nat.mul kwPos.w0 x.x1) (Nat.mul kwPos.w2 x.x2)) (Nat.mul kwPos.w5 x.x3)) (Nat.mul kwPos.w9 x.x4)
 let s1P:=Nat.add (Nat.add (Nat.mul kwPos.w3 x.x1) (Nat.mul kwPos.w6 x.x2)) (Nat.mul kwPos.w10 x.x3)
 let s2P:=Nat.add (Nat.mul kwPos.w7 x.x1) (Nat.mul kwPos.w11 x.x2)
 let s3P:=Nat.mul kwPos.w12 x.x1
 Bool.and (Nat.ble (Nat.add cL0 (evalY kwNeg sxN s1N s2N s3N yHi)) (Nat.add cR0 (evalY kwPos sxP s1P s2P s3P yHi)))
   (Nat.ble (Nat.add cL1 (evalY kwNeg sxN s1N s2N s3N yLo)) (Nat.add cR1 (evalY kwPos sxP s1P s2P s3P yLo)))
lemma cCPs {cL0 cR0 cL1 cR1:ℕ} {kwPos kwNeg:W14} {x yHi yLo:Pow4}
   (hok:cCP cL0 cR0 cL1 cR1 kwPos kwNeg x yHi yLo=true) :
   cL0+dot14 kwNeg x yHi<=cR0+dot14 kwPos x yHi /\
   cL1+dot14 kwNeg x yLo<=cR1+dot14 kwPos x yLo:=by
 unfold cCP at hok;dsimp only at hok
 have ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp hok
 rw [evalY_eq_dot14,evalY_eq_dot14] at h1
 rw [evalY_eq_dot14,evalY_eq_dot14] at h2
 exact ⟨Nat.ble_eq.mp h1,Nat.ble_eq.mp h2⟩
def mQ2:Fin 14->Pow4->Pow4->ℕ
 | ⟨0,_⟩,x,_=>x.x1*Q
 | ⟨1,_⟩,_,y=>y.x1*Q
 | ⟨2,_⟩,x,_=>x.x2*Q
 | ⟨3,_⟩,x,y=>x.x1*y.x1
 | ⟨4,_⟩,_,y=>y.x2*Q
 | ⟨5,_⟩,x,_=>x.x3*Q
 | ⟨6,_⟩,x,y=>x.x2*y.x1
 | ⟨7,_⟩,x,y=>x.x1*y.x2
 | ⟨8,_⟩,_,y=>y.x3*Q
 | ⟨9,_⟩,x,_=>x.x4*Q
 | ⟨10,_⟩,x,y=>x.x3*y.x1
 | ⟨11,_⟩,x,y=>x.x2*y.x2
 | ⟨12,_⟩,x,y=>x.x1*y.x3
 | ⟨13,_⟩,_,y=>y.x4*Q
lemma dot14_eq_sum (w:W14) (x y:Pow4) :
   (dot14 w x y:O)=∑ k:Fin 14,(w.get k:O)*(mQ2 k x y:O):=by
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,dot14,W14.get,mQ2]
 push_cast;ring
def mkP4 (x1:ℕ):Pow4 :=
 let x2:=(x1*x1)/Q
 let x3:=(x2*x1)/Q
 let x4:=(x2*x2)/Q
 ⟨x1,x2,x3,x4⟩
def mkFP4 (M_half:ℕ) (fAbs:List ℕ):List Pow4 :=
 let full:=fAbs.take M_half ++ (fAbs.drop 1).reverse
 full.map mkP4
lemma mkFP4L {M_half:ℕ} {fAbs:List ℕ} (hlen:fAbs.length=M_half+1) :
   (mkFP4 M_half fAbs).length=2*M_half:=by
 unfold mkFP4
 simp [hlen];omega
lemma mkFullPow4_getElem {M_half:ℕ} {fAbs:List ℕ} (hlen:fAbs.length=M_half+1)
   {k:ℕ} (hk:k < 2*M_half) :
   (mkFP4 M_half fAbs)[k]'(by rw [mkFP4L hlen];exact hk) =
     mkP4 (fAbs[if k<=M_half then k else 2*M_half - k]'(by split_ifs <;> omega)):=by
 unfold mkFP4
 rw [List.getElem_map]
 congr 1
 by_cases h1:k < M_half
 . have hle:k<=M_half:=le_of_lt h1
   simp only [hle,↓reduceIte]
   rw [List.getElem_append_left (by simp [hlen];omega),List.getElem_take]
 . have hge:M_half<=k:=Nat.le_of_not_lt h1
   rw [List.getElem_append_right (by simp [hlen];omega)]
   rw [List.getElem_reverse,List.getElem_drop]
   have hidx:(fAbs.drop 1).length=M_half:=by simp [hlen]
   simp only [hidx]
   by_cases h2:k=M_half
   . subst h2
     simp only [le_refl,↓reduceIte]
     congr 1;simp [hlen];omega
   . have hgt:¬ k<=M_half:=by omega
     simp only [hgt,↓reduceIte]
     congr 1;simp [hlen];omega
lemma nat_div_err (a:ℕ) :
   ((a:O)/(Q:O)) - 1<=((a/Q:ℕ):O)/\((a/Q:ℕ):O)<=(a:O)/(Q:O):=by
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hQp:0 < Q:=by norm_num [Q]
 have h1:(a/Q)*Q<=a:=Nat.div_mul_le_self a Q
 have h2:a < (a/Q+1)*Q:=by
   have:=Nat.div_add_mod a Q
   have:=Nat.mod_lt a hQp
   nlinarith
 have h1R:((a/Q:ℕ):O)*(Q:O)<=(a:O):=by exact_mod_cast h1
 have h2R:(a:O) < (((a/Q:ℕ):O)+1)*(Q:O):=by exact_mod_cast h2
 constructor
 . rw [sub_le_iff_le_add,div_le_iff₀ hQ];linarith
 . rw [le_div_iff₀ hQ];exact h1R
lemma int_ediv_err (a:ℤ) {b:ℤ} (hb:0 < b) :
   ((a:O)/(b:O)) - 1 < ((Int.ediv a b:ℤ):O)/\((Int.ediv a b:ℤ):O)<=(a:O)/(b:O):=by
 have hbR:(0:O) < (b:O):=by exact_mod_cast hb
 have h1:Int.ediv a b*b<=a:=Int.ediv_mul_le a hb.ne'
 have h2:a < (Int.ediv a b+1)*b:=by
   have hdiv:b*Int.ediv a b+Int.emod a b=a:=Int.mul_ediv_add_emod a b
   have hrem:Int.emod a b < b:=Int.emod_lt_of_pos a hb
   have hcomm:(Int.ediv a b+1)*b=b*Int.ediv a b+b:=by ring
   linarith
 have h1R:((Int.ediv a b:ℤ):O)*(b:O)<=(a:O):=by exact_mod_cast h1
 have h2R:(a:O) < (((Int.ediv a b:ℤ):O)+1)*(b:O):=by exact_mod_cast h2
 constructor
 . rw [sub_lt_iff_lt_add,div_lt_iff₀ hbR];linarith
 . rw [le_div_iff₀ hbR];exact h1R
lemma pow4_err {u:O} {x1:ℕ} (hu0:0<=u) (hu1:u<=1)
   (hx : |u - (x1:O)/(Q:O)| <= 1/(Q:O)) (hx1_le:(x1:O)<=(Q:O)) :
   let p:=mkP4 x1
   |u - (p.x1:O)/(Q:O)| <= 1/(Q:O) /\
   |u^2 - (p.x2:O)/(Q:O)| <= 3/(Q:O) /\
   |u^3 - (p.x3:O)/(Q:O)| <= 5/(Q:O) /\
   |u^4 - (p.x4:O)/(Q:O)| <= 7/(Q:O):=by
 dsimp only [mkP4]
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hQinv:0<=1/(Q:O):=by positivity
 set r1:O:=(x1:O)/(Q:O)
 have hr1_nn:0<=r1:=by positivity
 have hr1_le:r1<=1:=(div_le_one hQ).mpr hx1_le
 have h2d:=nat_div_err (x1*x1)
 have h2_approx : |(((x1*x1/Q:ℕ):O)/(Q:O)) - r1^2| <= 1/(Q:O):=by
   have heq:((x1*x1:ℕ):O)/(Q:O)/(Q:O)=r1^2:=by
     dsimp only [r1];push_cast;ring
   rw [abs_le];constructor
   . have:=div_le_div_of_nonneg_right h2d.1 hQ.le
     rw [sub_div,heq] at this;linarith
   . have:=div_le_div_of_nonneg_right h2d.2 hQ.le
     rw [heq] at this;linarith
 have h2_err : |u^2 - ((x1*x1/Q:ℕ):O)/(Q:O)| <= 3/(Q:O):=by
   have hdiff : |u^2 - r1^2| <= 2/(Q:O):=by
     rw [show u^2 - r1^2=(u - r1)*(u+r1) by ring,abs_mul,
       abs_of_nonneg (show 0<=u+r1 by linarith)]
     have : |u - r1| * (u+r1)<=(1/(Q:O))*2 :=
       mul_le_mul hx (by linarith) (by linarith) hQinv
     linarith [show (1/(Q:O))*2=2/(Q:O) by ring]
   have h2_approx' : |r1^2 - ((x1*x1/Q:ℕ):O)/(Q:O)| <= 1/(Q:O):=by
     rwa [abs_sub_comm]
   have htri:=abs_add_le (u^2 - r1^2) (r1^2 - ((x1*x1/Q:ℕ):O)/(Q:O))
   rw [show u^2 - r1^2+(r1^2 - ((x1*x1/Q:ℕ):O)/(Q:O)) =
     u^2 - ((x1*x1/Q:ℕ):O)/(Q:O) by ring] at htri
   linarith [show 2/(Q:O)+1/(Q:O)=3/(Q:O) by ring]
 set r2:O:=((x1*x1/Q:ℕ):O)/(Q:O)
 have hr2_nn:0<=r2:=by positivity
 have hr2_le:r2<=1:=by
   have:r2<=r1^2:=by
     have:=div_le_div_of_nonneg_right h2d.2 hQ.le
     have heq:((x1*x1:ℕ):O)/(Q:O)/(Q:O)=r1^2:=by
       dsimp only [r1];push_cast;ring
     linarith
   nlinarith
 have h3d:=nat_div_err (x1*x1/Q*x1)
 have h3_approx : |(((x1*x1/Q*x1/Q:ℕ):O)/(Q:O)) - r2*r1| <= 1/(Q:O):=by
   have heq:((x1*x1/Q*x1:ℕ):O)/(Q:O)/(Q:O)=r2*r1:=by
     dsimp only [r2,r1];rw [Nat.cast_mul];ring
   rw [abs_le];constructor
   . have:=div_le_div_of_nonneg_right h3d.1 hQ.le
     rw [sub_div,heq] at this;linarith
   . have:=div_le_div_of_nonneg_right h3d.2 hQ.le
     rw [heq] at this;linarith
 have h3_err : |u^3 - ((x1*x1/Q*x1/Q:ℕ):O)/(Q:O)| <= 5/(Q:O):=by
   have hdiff : |u^3 - r2*r1| <= 4/(Q:O):=by
     have hsp:u^3 - r2*r1=(u^2 - r2)*r1+u^2*(u - r1):=by ring
     rw [hsp]
     have hA : |(u^2 - r2)*r1| <= 3/(Q:O):=by
       rw [abs_mul,abs_of_nonneg hr1_nn]
       have:=mul_le_mul h2_err hr1_le hr1_nn (by positivity)
       linarith
     have hB : |u^2*(u - r1)| <= 1/(Q:O):=by
       rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
       have hu2:u^2<=1:=by nlinarith
       have:=mul_le_mul hu2 hx (abs_nonneg _) (by norm_num)
       linarith
     have htri:=abs_add_le ((u^2 - r2)*r1) (u^2*(u - r1))
     linarith [show 3/(Q:O)+1/(Q:O)=4/(Q:O) by ring]
   have htri:=abs_add_le (u^3 - r2*r1) (r2*r1 - ((x1*x1/Q*x1/Q:ℕ):O)/(Q:O))
   rw [show u^3 - r2*r1+(r2*r1 - ((x1*x1/Q*x1/Q:ℕ):O)/(Q:O)) =
     u^3 - ((x1*x1/Q*x1/Q:ℕ):O)/(Q:O) by ring] at htri
   rw [abs_sub_comm] at h3_approx
   linarith [show 4/(Q:O)+1/(Q:O)=5/(Q:O) by ring]
 have h4d:=nat_div_err (x1*x1/Q*(x1*x1/Q))
 have h4_approx : |(((x1*x1/Q*(x1*x1/Q)/Q:ℕ):O)/(Q:O)) - r2^2| <= 1/(Q:O):=by
   have heq:((x1*x1/Q*(x1*x1/Q):ℕ):O)/(Q:O)/(Q:O)=r2^2:=by
     dsimp only [r2];rw [Nat.cast_mul];ring
   rw [abs_le];constructor
   . have:=div_le_div_of_nonneg_right h4d.1 hQ.le
     rw [sub_div,heq] at this;linarith
   . have:=div_le_div_of_nonneg_right h4d.2 hQ.le
     rw [heq] at this;linarith
 have h4_err : |u^4 - ((x1*x1/Q*(x1*x1/Q)/Q:ℕ):O)/(Q:O)| <= 7/(Q:O):=by
   have hdiff : |u^4 - r2^2| <= 6/(Q:O):=by
     have hu2:u^2<=1:=by nlinarith
     rw [show u^4 - r2^2=(u^2 - r2)*(u^2+r2) by ring,abs_mul,
       abs_of_nonneg (add_nonneg (sq_nonneg u) hr2_nn)]
     have:=mul_le_mul h2_err (show u^2+r2<=2 by linarith) (add_nonneg (sq_nonneg u) hr2_nn) (by positivity)
     linarith [show (3/(Q:O))*2=6/(Q:O) by ring]
   have htri:=abs_add_le (u^4 - r2^2) (r2^2 - ((x1*x1/Q*(x1*x1/Q)/Q:ℕ):O)/(Q:O))
   rw [show u^4 - r2^2+(r2^2 - ((x1*x1/Q*(x1*x1/Q)/Q:ℕ):O)/(Q:O)) =
     u^4 - ((x1*x1/Q*(x1*x1/Q)/Q:ℕ):O)/(Q:O) by ring] at htri
   rw [abs_sub_comm] at h4_approx
   linarith [show 6/(Q:O)+1/(Q:O)=7/(Q:O) by ring]
 exact ⟨hx,h2_err,h3_err,h4_err⟩
lemma monomQ2_err {ux uy:O} {x1 y1:ℕ}
   (hux0:0<=ux) (hux1:ux<=1) (huy0:0<=uy) (huy1:uy<=1)
   (hx : |ux - (x1:O)/(Q:O)| <= 1/(Q:O)) (hx_le:(x1:O)<=(Q:O))
   (hy : |uy - (y1:O)/(Q:O)| <= 1/(Q:O)) (hy_le:(y1:O)<=(Q:O))
   (k:Fin 14) :
   |mVl k ux uy - (mQ2 k (mkP4 x1) (mkP4 y1):O)/((Q:O)^2)| <= 7/(Q:O):=by
 obtain ⟨hx1,hx2,hx3,hx4⟩:=pow4_err hux0 hux1 hx hx_le
 obtain ⟨hy1,hy2,hy3,hy4⟩:=pow4_err huy0 huy1 hy hy_le
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hprod:∀ {a b a' b' ea eb:O},0<=a->a<=1->0<=b'->b'<=1 ->
     |a - a'| <= ea -> |b - b'| <= eb -> |a*b - a'*b'| <= ea+eb:=by
   intro a b a' b' ea eb ha0 ha1 hb0 hb1 hea heb
   have hsp:a*b - a'*b'=a*(b - b')+(a - a')*b':=by ring
   rw [hsp]
   have h1 : |a*(b - b')| <= eb:=by rw [abs_mul,abs_of_nonneg ha0];nlinarith [abs_nonneg (b - b')]
   have h2 : |(a - a')*b'| <= ea:=by rw [abs_mul,abs_of_nonneg hb0];nlinarith [abs_nonneg (a - a')]
   exact le_trans (abs_add_le _ _) (by linarith)
 have hpx1_le:((mkP4 x1).x1:O)/(Q:O)<=1:=(div_le_one hQ).mpr hx_le
 have hpy1_le:((mkP4 y1).x1:O)/(Q:O)<=1:=(div_le_one hQ).mpr hy_le
 have hpy2_le:((mkP4 y1).x2:O)/(Q:O)<=1:=by
   have hd:=(nat_div_err (y1*y1)).2
   have h1:=div_le_div_of_nonneg_right hd hQ.le
   have heq:((y1*y1:ℕ):O)/(Q:O)/(Q:O)=((y1:O)/(Q:O))^2:=by push_cast;ring
   have h2:((y1:O)/(Q:O))^2<=1:=by
     rw [sq];exact mul_le_one₀ hpy1_le (by positivity) hpy1_le
   rw [heq] at h1
   dsimp only [mkP4];linarith
 have hpy3_le:((mkP4 y1).x3:O)/(Q:O)<=1:=by
   have hd:=(nat_div_err (y1*y1/Q*y1)).2
   have h1:=div_le_div_of_nonneg_right hd hQ.le
   have heq:((y1*y1/Q*y1:ℕ):O)/(Q:O)/(Q:O) =
       (((mkP4 y1).x2:O)/(Q:O))*(((mkP4 y1).x1:O)/(Q:O)):=by
     dsimp only [mkP4];rw [Nat.cast_mul];ring
   have h2:(((mkP4 y1).x2:O)/(Q:O))*(((mkP4 y1).x1:O)/(Q:O))<=1 :=
     mul_le_one₀ hpy2_le (by positivity) hpy1_le
   dsimp only [mkP4] at *;linarith
 have hq_pos:0 < 1/(Q:O):=by positivity
 have hle_q:∀ c:O,c<=7->c/(Q:O)<=7/(Q:O):=fun c hc =>
   div_le_div_of_nonneg_right hc hQ.le
 fin_cases k
 all_goals
   simp only [mVl,mPm,mQm,mQ2,pow_zero,pow_one,mul_one,one_mul]
 case «0» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x1:O)*(Q:O)/(Q:O)^2=((mkP4 x1).x1:O)/(Q:O) by field_simp]
   exact le_trans hx1 (hle_q 1 (by norm_num))
 case «1» =>
   rw [Nat.cast_mul,show ((mkP4 y1).x1:O)*(Q:O)/(Q:O)^2=((mkP4 y1).x1:O)/(Q:O) by field_simp]
   exact le_trans hy1 (hle_q 1 (by norm_num))
 case «2» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x2:O)*(Q:O)/(Q:O)^2=((mkP4 x1).x2:O)/(Q:O) by field_simp]
   exact le_trans hx2 (hle_q 3 (by norm_num))
 case «3» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x1:O)*((mkP4 y1).x1:O)/(Q:O)^2 =
     (((mkP4 x1).x1:O)/(Q:O))*(((mkP4 y1).x1:O)/(Q:O)) by ring]
   exact le_trans (hprod hux0 hux1 (by positivity) hpy1_le hx1 hy1) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «4» =>
   rw [Nat.cast_mul,show ((mkP4 y1).x2:O)*(Q:O)/(Q:O)^2=((mkP4 y1).x2:O)/(Q:O) by field_simp]
   exact le_trans hy2 (hle_q 3 (by norm_num))
 case «5» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x3:O)*(Q:O)/(Q:O)^2=((mkP4 x1).x3:O)/(Q:O) by field_simp]
   exact le_trans hx3 (hle_q 5 (by norm_num))
 case «6» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x2:O)*((mkP4 y1).x1:O)/(Q:O)^2 =
     (((mkP4 x1).x2:O)/(Q:O))*(((mkP4 y1).x1:O)/(Q:O)) by ring]
   exact le_trans (hprod (sq_nonneg ux) (by nlinarith) (by positivity) hpy1_le hx2 hy1) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «7» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x1:O)*((mkP4 y1).x2:O)/(Q:O)^2 =
     (((mkP4 x1).x1:O)/(Q:O))*(((mkP4 y1).x2:O)/(Q:O)) by ring]
   exact le_trans (hprod hux0 hux1 (by positivity) hpy2_le hx1 hy2) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «8» =>
   rw [Nat.cast_mul,show ((mkP4 y1).x3:O)*(Q:O)/(Q:O)^2=((mkP4 y1).x3:O)/(Q:O) by field_simp]
   exact le_trans hy3 (hle_q 5 (by norm_num))
 case «9» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x4:O)*(Q:O)/(Q:O)^2=((mkP4 x1).x4:O)/(Q:O) by field_simp]
   exact hx4
 case «10» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x3:O)*((mkP4 y1).x1:O)/(Q:O)^2 =
     (((mkP4 x1).x3:O)/(Q:O))*(((mkP4 y1).x1:O)/(Q:O)) by ring]
   exact le_trans (hprod (by positivity) (by nlinarith [sq_nonneg ux]) (by positivity) hpy1_le hx3 hy1) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «11» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x2:O)*((mkP4 y1).x2:O)/(Q:O)^2 =
     (((mkP4 x1).x2:O)/(Q:O))*(((mkP4 y1).x2:O)/(Q:O)) by ring]
   exact le_trans (hprod (sq_nonneg ux) (by nlinarith) (by positivity) hpy2_le hx2 hy2) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «12» =>
   rw [Nat.cast_mul,show ((mkP4 x1).x1:O)*((mkP4 y1).x3:O)/(Q:O)^2 =
     (((mkP4 x1).x1:O)/(Q:O))*(((mkP4 y1).x3:O)/(Q:O)) by ring]
   exact le_trans (hprod hux0 hux1 (by positivity) hpy3_le hx1 hy3) (by rw [<- add_div];exact hle_q _ (by norm_num))
 case «13» =>
   rw [Nat.cast_mul,show ((mkP4 y1).x4:O)*(Q:O)/(Q:O)^2=((mkP4 y1).x4:O)/(Q:O) by field_simp]
   exact hy4
structure MRow where
 m0:ℤ
 m1:ℤ
 m2:ℤ
 m3:ℤ
 m4:ℤ
 m5:ℤ
 m6:ℤ
 m7:ℤ
 m8:ℤ
 m9:ℤ
 m10:ℤ
 m11:ℤ
 m12:ℤ
 m13:ℤ
 m14:ℤ
 m15:ℤ
def MRow.get14 (m:MRow):Fin 14->ℤ
 | ⟨0,_⟩=>m.m0 | ⟨1,_⟩=>m.m1 | ⟨2,_⟩=>m.m2 | ⟨3,_⟩=>m.m3
 | ⟨4,_⟩=>m.m4 | ⟨5,_⟩=>m.m5 | ⟨6,_⟩=>m.m6 | ⟨7,_⟩=>m.m7
 | ⟨8,_⟩=>m.m8 | ⟨9,_⟩=>m.m9 | ⟨10,_⟩=>m.m10 | ⟨11,_⟩=>m.m11
 | ⟨12,_⟩=>m.m12 | ⟨13,_⟩=>m.m13
def mkMQ (q d N K:ℕ) (r t e:ℤ) (aAbs:ℕ):MRow :=
 let QZ:ℤ:=q
 let Q2:ℤ:=QZ*QZ
 let dZ:ℤ:=d
 let NZ:ℤ:=N
 let KZ:ℤ:=K
 let a:ℤ:=e*(aAbs:ℤ)
 let a2:ℤ:=Int.ediv (a*a) QZ
 let a3:ℤ:=Int.ediv (a2*a) QZ
 let a4:ℤ:=Int.ediv (a2*a2) QZ
 let m10:=Int.ediv (-Q2 - a*QZ) KZ
 let m20:=Int.ediv (Int.ediv (NZ*Q2) dZ - Q2 - a*a) KZ
 let m11:=Int.ediv ((NZ - 2*dZ)*a*QZ) (dZ*KZ)
 let m30:=Int.ediv (-Q2 - a3*QZ) KZ
 let m21:=Int.ediv (-a*a - a*QZ) KZ
 let m40:=Int.ediv (Int.ediv (3*NZ*Q2) (dZ*(dZ+2)) - Q2 - a4*QZ) KZ
 let m31:=Int.ediv (Int.ediv (3*NZ*a*QZ) (dZ*(dZ+2)) - a*QZ - a3*QZ) KZ
 let m22:=Int.ediv (Int.ediv (NZ*(Q2+2*a*a)) (dZ*(dZ+2)) - 2*a*a) KZ
 ⟨m10,m10,m20,m11,m20,m30,m21,m21,m30,m40,m31,m22,m31,m40,
  Int.ediv ((r - e)*Q2) KZ,Int.ediv ((t - e)*Q2) KZ⟩
def mkMRow (d N K:ℕ) (r t e:ℤ) (aAbs:ℕ):MRow :=
 mkMQ Q d N K r t e aAbs
lemma mR49 {q d N K:ℕ} (hQ:(0:O) < q) (hQ2_le:1/(q:O)^2<=1/(q:O))
   (hdd2Z:(0:ℤ) < (d:ℤ)*((d:ℤ)+2)) {aReal:O} {a4I:ℤ}
   (ha4_err : |aReal^4 - (a4I:O)/(q:O)| <= 7/(q:O))
   (hedQ2:∀ (numZ denZ:ℤ),0 < denZ ->
     |(numZ:O)/(denZ:O)/(q:O)^2 - ((Int.ediv numZ denZ:ℤ):O)/(q:O)^2| <= 1/(q:O)^2)
   (hdivK:∀ (numR:O) (numZ:ℤ),
     |numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       |numR - (numZ:O)/(q:O)^2| / (K:O)+1/(q:O)^2)
   (hfinish:∀ {x y b:O},x=y -> |y| <= b/(q:O)->b+1<=13 ->
     |x| / (K:O)+1/(q:O)^2<=13/(q:O)) :
   |((N:O)*(3/((d:O)*((d:O)+2))) - aReal^4 - 1)/(K:O) -
     ((Int.ediv (Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)) - (q:ℤ)*(q:ℤ) - a4I*(q:ℤ)) (K:ℤ):ℤ):O)/(q:O)^2| <=
     13/(q:O):=by
 refine le_trans (hdivK _ _) ?_
 have hdiv_d : |(N:O)*(3/((d:O)*((d:O)+2))) -
     ((Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2| <=
     1/(q:O)^2:=by
   have h:=hedQ2 (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)) hdd2Z
   have heq:((3*(N:ℤ)*((q:ℤ)*(q:ℤ)):ℤ):O)/(((d:ℤ)*((d:ℤ)+2):ℤ):O)/(q:O)^2 =
       (N:O)*(3/((d:O)*((d:O)+2))):=by push_cast;field_simp
   rwa [heq] at h
 have hnum : |(N:O)*(3/((d:O)*((d:O)+2))) - aReal^4 - 1 -
     ((Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)) - (q:ℤ)*(q:ℤ) - a4I*(q:ℤ):ℤ):O)/(q:O)^2| <=
     8/(q:O):=by
   have heq:(N:O)*(3/((d:O)*((d:O)+2))) - aReal^4 - 1 -
       ((Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)) - (q:ℤ)*(q:ℤ) - a4I*(q:ℤ):ℤ):O)/(q:O)^2 =
       ((N:O)*(3/((d:O)*((d:O)+2))) -
         ((Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2) -
       (aReal^4 - (a4I:O)/(q:O)):=by push_cast;field_simp;ring
   rw [heq]
   have htri:=abs_sub ((N:O)*(3/((d:O)*((d:O)+2))) -
     ((Int.ediv (3*(N:ℤ)*((q:ℤ)*(q:ℤ))) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2)
     (aReal^4 - (a4I:O)/(q:O))
   linarith only [htri,hdiv_d,hQ2_le,ha4_err,show (1:O)/(q:O)+7/(q:O)=8/(q:O) by ring]
 exact hfinish (by ring) hnum (by norm_num)
lemma mR40 {q d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2)
   (hQ:(0:O) < q) (hQ2_le:1/(q:O)^2<=1/(q:O))
   (hdd2_pos:(0:O) < (d:O)*((d:O)+2)) (hdd2Z:(0:ℤ) < (d:ℤ)*((d:ℤ)+2))
   {aReal:O} {aI a3I:ℤ}
   (ha1_err : |aReal - (aI:O)/(q:O)| <= 1/(q:O))
   (ha3_err : |aReal^3 - (a3I:O)/(q:O)| <= 5/(q:O))
   (hedQ2:∀ (numZ denZ:ℤ),0 < denZ ->
     |(numZ:O)/(denZ:O)/(q:O)^2 - ((Int.ediv numZ denZ:ℤ):O)/(q:O)^2| <= 1/(q:O)^2)
   (hdivK:∀ (numR:O) (numZ:ℤ),
     |numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       |numR - (numZ:O)/(q:O)^2| / (K:O)+1/(q:O)^2)
   (hfinish:∀ {x y b:O},x=y -> |y| <= b/(q:O)->b+1<=13 ->
     |x| / (K:O)+1/(q:O)^2<=13/(q:O)) :
   |((N:O)*(3*aReal/((d:O)*((d:O)+2))) - aReal^3 - aReal)/(K:O) -
     ((Int.ediv (Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)) - aI*(q:ℤ) - a3I*(q:ℤ)) (K:ℤ):ℤ):O)/(q:O)^2| <=
     13/(q:O):=by
 set aR:O:=(aI:O)/(q:O)
 refine le_trans (hdivK _ _) ?_
 have hdiv_d : |(N:O)*(3*aR/((d:O)*((d:O)+2))) -
     ((Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2| <=
     1/(q:O)^2:=by
   have h:=hedQ2 (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)) hdd2Z
   have heq:((3*(N:ℤ)*aI*(q:ℤ):ℤ):O)/(((d:ℤ)*((d:ℤ)+2):ℤ):O)/(q:O)^2 =
       (N:O)*(3*aR/((d:O)*((d:O)+2))):=by dsimp only [aR];push_cast;field_simp
   rwa [heq] at h
 have hcoef:(N:O)*3/((d:O)*((d:O)+2))<=3:=by
   rw [div_le_iff₀ hdd2_pos]
   have hN_leR:2*(N:O)<=(d:O)*((d:O)+3)+4:=by exact_mod_cast (by omega:2*N<=d*(d+3)+4)
   have h4:(4:O)<=d:=by exact_mod_cast hd
   nlinarith only [hN_leR,h4]
 have hlin : |(N:O)*(3*aReal/((d:O)*((d:O)+2))) -
     (N:O)*(3*aR/((d:O)*((d:O)+2)))| <= 3/(q:O):=by
   have heq:(N:O)*(3*aReal/((d:O)*((d:O)+2))) -
       (N:O)*(3*aR/((d:O)*((d:O)+2))) =
       ((N:O)*3/((d:O)*((d:O)+2)))*(aReal - aR):=by ring
   rw [heq,abs_mul,abs_of_nonneg (by positivity)]
   have hmul:=mul_le_mul hcoef ha1_err (abs_nonneg _) (by norm_num)
   linarith only [hmul,show (3:O)*(1/(q:O))=3/(q:O) by ring]
 have hnum : |(N:O)*(3*aReal/((d:O)*((d:O)+2))) - aReal^3 - aReal -
     ((Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)) - aI*(q:ℤ) - a3I*(q:ℤ):ℤ):O)/(q:O)^2| <=
     10/(q:O):=by
   have heq:(N:O)*(3*aReal/((d:O)*((d:O)+2))) - aReal^3 - aReal -
       ((Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)) - aI*(q:ℤ) - a3I*(q:ℤ):ℤ):O)/(q:O)^2 =
       ((N:O)*(3*aReal/((d:O)*((d:O)+2))) - (N:O)*(3*aR/((d:O)*((d:O)+2)))) +
       ((N:O)*(3*aR/((d:O)*((d:O)+2))) -
         ((Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2) -
       (aReal^3 - (a3I:O)/(q:O)) - (aReal - aR):=by
     dsimp only [aR];push_cast;field_simp;ring
   rw [heq]
   set A1:=(N:O)*(3*aReal/((d:O)*((d:O)+2))) -
     (N:O)*(3*aR/((d:O)*((d:O)+2)))
   set A2:=(N:O)*(3*aR/((d:O)*((d:O)+2))) -
     ((Int.ediv (3*(N:ℤ)*aI*(q:ℤ)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2
   have h1:=abs_sub (A1+A2 - (aReal^3 - (a3I:O)/(q:O))) (aReal - aR)
   have h2:=abs_sub (A1+A2) (aReal^3 - (a3I:O)/(q:O))
   have h3:=abs_add_le A1 A2
   linarith only [h1,h2,h3,hlin,hdiv_d,hQ2_le,ha3_err,ha1_err,
     show (3:O)/(q:O)+1/(q:O)+5/(q:O)+1/(q:O)=10/(q:O) by ring]
 exact hfinish (by ring) hnum (by norm_num)
lemma mR41 {q d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2)
   (hQ:(0:O) < q) (hQ2_le:1/(q:O)^2<=1/(q:O))
   (hdd2_pos:(0:O) < (d:O)*((d:O)+2)) (hdd2Z:(0:ℤ) < (d:ℤ)*((d:ℤ)+2))
   {aReal:O} {aI:ℤ}
   (ha2_sq_err : |aReal^2 - ((aI:O)/(q:O))^2| <= 2/(q:O))
   (hedQ2:∀ (numZ denZ:ℤ),0 < denZ ->
     |(numZ:O)/(denZ:O)/(q:O)^2 - ((Int.ediv numZ denZ:ℤ):O)/(q:O)^2| <= 1/(q:O)^2)
   (hdivK:∀ (numR:O) (numZ:ℤ),
     |numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       |numR - (numZ:O)/(q:O)^2| / (K:O)+1/(q:O)^2)
   (hfinish:∀ {x y b:O},x=y -> |y| <= b/(q:O)->b+1<=13 ->
     |x| / (K:O)+1/(q:O)^2<=13/(q:O)) :
   |((N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) - aReal^2 - aReal^2)/(K:O) -
     ((Int.ediv (Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)) - 2*aI*aI) (K:ℤ):ℤ):O)/(q:O)^2| <=
     13/(q:O):=by
 set aR:O:=(aI:O)/(q:O)
 refine le_trans (hdivK _ _) ?_
 have hdiv_d : |(N:O)*((1+2*aR^2)/((d:O)*((d:O)+2))) -
     ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2| <=
     1/(q:O)^2:=by
   have h:=hedQ2 ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)) hdd2Z
   have heq:(((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI):ℤ):O)/(((d:ℤ)*((d:ℤ)+2):ℤ):O)/(q:O)^2 =
       (N:O)*((1+2*aR^2)/((d:O)*((d:O)+2))):=by
     dsimp only [aR];push_cast;field_simp
   rwa [heq] at h
 have hcoef:(N:O)*2/((d:O)*((d:O)+2))<=2:=by
   rw [div_le_iff₀ hdd2_pos]
   have hN_leR:2*(N:O)<=(d:O)*((d:O)+3)+4:=by exact_mod_cast (by omega:2*N<=d*(d+3)+4)
   have h4:(4:O)<=d:=by exact_mod_cast hd
   nlinarith only [hN_leR,h4]
 have hsqd : |(N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) -
     (N:O)*((1+2*aR^2)/((d:O)*((d:O)+2)))| <= 4/(q:O):=by
   have heq:(N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) -
       (N:O)*((1+2*aR^2)/((d:O)*((d:O)+2))) =
       ((N:O)*2/((d:O)*((d:O)+2)))*(aReal^2 - aR^2):=by ring
   rw [heq,abs_mul,abs_of_nonneg (by positivity)]
   have hmul:=mul_le_mul hcoef ha2_sq_err (abs_nonneg _) (by norm_num)
   linarith only [hmul,show (2:O)*(2/(q:O))=4/(q:O) by ring]
 have hnum : |(N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) - aReal^2 - aReal^2 -
     ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)) - 2*aI*aI:ℤ):O)/(q:O)^2| <=
     9/(q:O):=by
   have heq:(N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) - aReal^2 - aReal^2 -
       ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)) - 2*aI*aI:ℤ):O)/(q:O)^2 =
       ((N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) - (N:O)*((1+2*aR^2)/((d:O)*((d:O)+2)))) +
       ((N:O)*((1+2*aR^2)/((d:O)*((d:O)+2))) -
         ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2) -
       2*(aReal^2 - aR^2):=by
     dsimp only [aR];push_cast;field_simp;ring
   rw [heq]
   set B1:=(N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) -
     (N:O)*((1+2*aR^2)/((d:O)*((d:O)+2)))
   set B2:=(N:O)*((1+2*aR^2)/((d:O)*((d:O)+2))) -
     ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ)+2*aI*aI)) ((d:ℤ)*((d:ℤ)+2)):ℤ):O)/(q:O)^2
   have h1:=abs_sub (B1+B2) (2*(aReal^2 - aR^2))
   have h2:=abs_add_le B1 B2
   have h3 : |2*(aReal^2 - aR^2)| <= 4/(q:O):=by
     rw [abs_mul,abs_of_pos (by norm_num:(0:O) < 2)]
     linarith only [ha2_sq_err,show (2:O)*(2/(q:O))=4/(q:O) by ring]
   linarith only [h1,h2,h3,hsqd,hdiv_d,hQ2_le,
     show (4:O)/(q:O)+1/(q:O)+4/(q:O)=9/(q:O) by ring]
 exact hfinish (by ring) hnum (by norm_num)
lemma mRp {q:ℕ} (hq:1<=q) {e:ℤ} (he:e = -1\/e=1) {aReal:O} {aAbs:ℕ}
   (ha_le : |aReal| <= 1)
   (ha_err : |aReal - (e:O)*(aAbs:O)/(q:O)| <= 1/(q:O))
   (ha_q:(aAbs:O)<=(q:O)) :
   let aI:ℤ:=e*(aAbs:ℤ)
   let aR:O:=(aI:O)/(q:O)
   let a2I:ℤ:=Int.ediv (aI*aI) (q:ℤ)
   let a3I:ℤ:=Int.ediv (a2I*aI) (q:ℤ)
   let a4I:ℤ:=Int.ediv (a2I*a2I) (q:ℤ)
   |aReal - aR| <= 1/(q:O) /\
   |aReal^2 - aR^2| <= 2/(q:O) /\
   |aReal^3 - (a3I:O)/(q:O)| <= 5/(q:O) /\
   |aReal^4 - (a4I:O)/(q:O)| <= 7/(q:O):=by
 have hQ:(0:O) < q:=by exact_mod_cast (by omega:0 < q)
 have hQZ:(0:ℤ) < (q:ℤ):=by exact_mod_cast (by omega:0 < q)
 have he_abs : |(e:O)| = 1:=by rcases he with rfl | rfl <;> norm_num
 set aI:ℤ:=e*(aAbs:ℤ)
 set aR:O:=(aI:O)/(q:O)
 have haR_eq:aR=(e:O)*(aAbs:O)/(q:O):=by dsimp only [aR,aI];push_cast;ring
 have haR_abs : |aR| <= 1:=by
   rw [haR_eq,abs_div,abs_mul,he_abs,one_mul,abs_of_nonneg (Nat.cast_nonneg aAbs),abs_of_pos hQ]
   exact (div_le_one hQ).mpr ha_q
 have hQinv:0<=1/(q:O):=by positivity
 have ha1_err : |aReal - aR| <= 1/(q:O):=by rwa [haR_eq]
 have ha2_sq_err : |aReal^2 - aR^2| <= 2/(q:O):=by
   rw [show aReal^2 - aR^2=(aReal - aR)*(aReal+aR) by ring,abs_mul]
   have hsum : |aReal+aR| <= 2:=le_trans (abs_add_le _ _) (by linarith only [ha_le,haR_abs])
   have hmul:=mul_le_mul ha1_err hsum (abs_nonneg _) hQinv
   linarith only [hmul,show (1/(q:O))*2=2/(q:O) by ring]
 set a2I:ℤ:=Int.ediv (aI*aI) (q:ℤ)
 set a3I:ℤ:=Int.ediv (a2I*aI) (q:ℤ)
 set a4I:ℤ:=Int.ediv (a2I*a2I) (q:ℤ)
 have ha2d:=int_ediv_err (aI*aI) hQZ
 have ha2_err : |aReal^2 - (a2I:O)/(q:O)| <= 3/(q:O):=by
   have h1 : |(a2I:O)/(q:O) - aR^2| <= 1/(q:O):=by
     have heq:(aI:O)*(aI:O)/(q:O)/(q:O)=aR^2:=by dsimp only [aR];ring
     rw [abs_le];constructor
     . have h:=div_le_div_of_nonneg_right ha2d.1.le hQ.le;push_cast at h;rw [sub_div,heq] at h;linarith only [h]
     . have h:=div_le_div_of_nonneg_right ha2d.2 hQ.le;push_cast at h;rw [heq] at h;linarith only [h,hQinv]
   have htri:=abs_add_le (aReal^2 - aR^2) (aR^2 - (a2I:O)/(q:O))
   rw [show aReal^2 - aR^2+(aR^2 - (a2I:O)/(q:O))=aReal^2 - (a2I:O)/(q:O) by ring] at htri
   rw [abs_sub_comm] at h1
   linarith only [htri,ha2_sq_err,h1,show (2:O)/(q:O)+1/(q:O)=3/(q:O) by ring]
 have ha2R_abs : |(a2I:O)/(q:O)| <= 1:=by
   have hnn:(0:ℤ)<=aI*aI:=mul_self_nonneg aI
   have ha2_nn:(0:O)<=(a2I:O)/(q:O):=by
     have:(0:ℤ)<=a2I:=Int.ediv_nonneg hnn hQZ.le
     exact div_nonneg (by exact_mod_cast this) hQ.le
   rw [abs_of_nonneg ha2_nn]
   have heq:(aI:O)*(aI:O)/(q:O)/(q:O)=aR^2:=by dsimp only [aR];ring
   have h1:(a2I:O)/(q:O)<=aR^2:=by
     have h:=div_le_div_of_nonneg_right ha2d.2 hQ.le;push_cast at h;rwa [heq] at h
   have h2:aR^2<=1:=by
     rw [<- sq_abs,sq];exact le_trans (mul_le_mul haR_abs haR_abs (abs_nonneg _) (by norm_num)) (by norm_num)
   linarith only [h1,h2]
 have ha3d:=int_ediv_err (a2I*aI) hQZ
 have ha3_err : |aReal^3 - (a3I:O)/(q:O)| <= 5/(q:O):=by
   have h1 : |(a3I:O)/(q:O) - ((a2I:O)/(q:O))*aR| <= 1/(q:O):=by
     have heq:(a2I:O)*(aI:O)/(q:O)/(q:O)=((a2I:O)/(q:O))*aR:=by
       dsimp only [aR];ring
     rw [abs_le];constructor
     . have h:=div_le_div_of_nonneg_right ha3d.1.le hQ.le;push_cast at h;rw [sub_div,heq] at h;linarith only [h]
     . have h:=div_le_div_of_nonneg_right ha3d.2 hQ.le;push_cast at h;rw [heq] at h;linarith only [h,hQinv]
   have h2 : |aReal^3 - ((a2I:O)/(q:O))*aR| <= 4/(q:O):=by
     have hsp:aReal^3 - ((a2I:O)/(q:O))*aR =
         (aReal^2 - (a2I:O)/(q:O))*aR+aReal^2*(aReal - aR):=by ring
     rw [hsp]
     have hA : |(aReal^2 - (a2I:O)/(q:O))*aR| <= 3/(q:O):=by
       rw [abs_mul]
       have:=mul_le_mul ha2_err haR_abs (abs_nonneg _) (by positivity)
       linarith only [this]
     have hB : |aReal^2*(aReal - aR)| <= 1/(q:O):=by
       rw [abs_mul,abs_of_nonneg (sq_nonneg aReal)]
       have ha2_le:aReal^2<=1:=by
         rw [<- sq_abs,sq];exact le_trans (mul_le_mul ha_le ha_le (abs_nonneg _) (by norm_num)) (by norm_num)
       have:=mul_le_mul ha2_le ha1_err (abs_nonneg _) (by norm_num)
       linarith only [this]
     exact le_trans (abs_add_le _ _) (by linarith only [hA,hB,show (3:O)/(q:O)+1/(q:O)=4/(q:O) by ring])
   have htri:=abs_add_le (aReal^3 - ((a2I:O)/(q:O))*aR)
     (((a2I:O)/(q:O))*aR - (a3I:O)/(q:O))
   rw [show aReal^3 - ((a2I:O)/(q:O))*aR +
     (((a2I:O)/(q:O))*aR - (a3I:O)/(q:O))=aReal^3 - (a3I:O)/(q:O) by ring] at htri
   rw [abs_sub_comm] at h1
   linarith only [htri,h2,h1,show (4:O)/(q:O)+1/(q:O)=5/(q:O) by ring]
 have ha4d:=int_ediv_err (a2I*a2I) hQZ
 have ha4_err : |aReal^4 - (a4I:O)/(q:O)| <= 7/(q:O):=by
   have h1 : |(a4I:O)/(q:O) - ((a2I:O)/(q:O))^2| <= 1/(q:O):=by
     have heq:(a2I:O)*(a2I:O)/(q:O)/(q:O)=((a2I:O)/(q:O))^2:=by ring
     rw [abs_le];constructor
     . have h:=div_le_div_of_nonneg_right ha4d.1.le hQ.le;push_cast at h;rw [sub_div,heq] at h;linarith only [h]
     . have h:=div_le_div_of_nonneg_right ha4d.2 hQ.le;push_cast at h;rw [heq] at h;linarith only [h,hQinv]
   have h2 : |aReal^4 - ((a2I:O)/(q:O))^2| <= 6/(q:O):=by
     rw [show aReal^4 - ((a2I:O)/(q:O))^2 =
       (aReal^2 - (a2I:O)/(q:O))*(aReal^2+(a2I:O)/(q:O)) by ring,abs_mul]
     have hA : |aReal^2+(a2I:O)/(q:O)| <= 2:=by
       have hsq : |aReal^2| <= 1:=by
         rw [abs_pow,sq];exact le_trans (mul_le_mul ha_le ha_le (abs_nonneg _) (by norm_num)) (by norm_num)
       exact le_trans (abs_add_le _ _) (by linarith only [hsq,ha2R_abs])
     have hmul:=mul_le_mul ha2_err hA (abs_nonneg _) (by positivity)
     linarith only [hmul,show (3/(q:O))*2=6/(q:O) by ring]
   have htri:=abs_add_le (aReal^4 - ((a2I:O)/(q:O))^2)
     (((a2I:O)/(q:O))^2 - (a4I:O)/(q:O))
   rw [show aReal^4 - ((a2I:O)/(q:O))^2 +
     (((a2I:O)/(q:O))^2 - (a4I:O)/(q:O))=aReal^4 - (a4I:O)/(q:O) by ring] at htri
   rw [abs_sub_comm] at h1
   linarith only [htri,h2,h1,show (6:O)/(q:O)+1/(q:O)=7/(q:O) by ring]
 exact ⟨ha1_err,ha2_sq_err,ha3_err,ha4_err⟩
lemma mRl {q d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2) (hK:K=N - 2)
   (hQ:(0:O) < q) (hQ2_le:1/(q:O)^2<=1/(q:O))
   (hd_pos:(0:O) < d) (hdZ:(0:ℤ) < d) (hK_pos:(0:O) < K) (hKZ:(0:ℤ) < K) (h1_le_K:(1:O)<=K)
   {aReal:O} {aI a3I:ℤ}
   (ha1_err : |aReal - (aI:O)/(q:O)| <= 1/(q:O))
   (ha2_sq_err : |aReal^2 - ((aI:O)/(q:O))^2| <= 2/(q:O))
   (ha3_err : |aReal^3 - (a3I:O)/(q:O)| <= 5/(q:O))
   (hedQ2:∀ (numZ denZ:ℤ),0 < denZ ->
     |(numZ:O)/(denZ:O)/(q:O)^2 - ((Int.ediv numZ denZ:ℤ):O)/(q:O)^2| <= 1/(q:O)^2)
   (hdivK:∀ (numR:O) (numZ:ℤ),
     |numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       |numR - (numZ:O)/(q:O)^2| / (K:O)+1/(q:O)^2)
   (hfinish:∀ {x y b:O},x=y -> |y| <= b/(q:O)->b+1<=13 ->
     |x| / (K:O)+1/(q:O)^2<=13/(q:O)) :
   |(-aReal - 1)/(K:O) - ((Int.ediv (-((q:ℤ)*(q:ℤ)) - aI*(q:ℤ)) (K:ℤ):ℤ):O)/(q:O)^2| <= 13/(q:O) /\
   |((N:O)*(1/(d:O)) - aReal^2 - 1)/(K:O) -
     ((Int.ediv (Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ) - (q:ℤ)*(q:ℤ) - aI*aI) (K:ℤ):ℤ):O)/(q:O)^2| <= 13/(q:O) /\
   |((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
     ((Int.ediv (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)):ℤ):O)/(q:O)^2| <= 13/(q:O) /\
   |(-aReal^3 - 1)/(K:O) - ((Int.ediv (-((q:ℤ)*(q:ℤ)) - a3I*(q:ℤ)) (K:ℤ):ℤ):O)/(q:O)^2| <= 13/(q:O) /\
   |(-aReal^2 - aReal)/(K:O) - ((Int.ediv (-aI*aI - aI*(q:ℤ)) (K:ℤ):ℤ):O)/(q:O)^2| <= 13/(q:O):=by
 set aR:O:=(aI:O)/(q:O)
 refine ⟨?_,?_,?_,?_,?_⟩
 . refine le_trans (hdivK _ _) ?_
   have hnum : |-aReal - 1 - ((-((q:ℤ)*(q:ℤ)) - aI*(q:ℤ):ℤ):O)/(q:O)^2| <= 1/(q:O):=by
     have heq : -aReal - 1 - ((-((q:ℤ)*(q:ℤ)) - aI*(q:ℤ):ℤ):O)/(q:O)^2 = -(aReal - aR):=by
       dsimp only [aR];push_cast;field_simp;ring
     rw [heq,abs_neg];exact ha1_err
   exact hfinish (by ring) hnum (by norm_num)
 . refine le_trans (hdivK _ _) ?_
   have hdiv_d : |(N:O)*(1/(d:O)) - ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ):ℤ):O)/(q:O)^2| <=
       1/(q:O)^2:=by
     have h:=hedQ2 ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ) hdZ
     have heq:(((N:ℤ)*((q:ℤ)*(q:ℤ)):ℤ):O)/((d:ℤ):O)/(q:O)^2=(N:O)*(1/(d:O)):=by
       push_cast;field_simp
     rwa [heq] at h
   have hnum : |(N:O)*(1/(d:O)) - aReal^2 - 1 -
       ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ) - (q:ℤ)*(q:ℤ) - aI*aI:ℤ):O)/(q:O)^2| <=
       3/(q:O):=by
     have heq:(N:O)*(1/(d:O)) - aReal^2 - 1 -
         ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ) - (q:ℤ)*(q:ℤ) - aI*aI:ℤ):O)/(q:O)^2 =
         ((N:O)*(1/(d:O)) - ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ):ℤ):O)/(q:O)^2) -
         (aReal^2 - aR^2):=by
       dsimp only [aR];push_cast;field_simp;ring
     rw [heq]
     have htri:=abs_sub ((N:O)*(1/(d:O)) - ((Int.ediv ((N:ℤ)*((q:ℤ)*(q:ℤ))) (d:ℤ):ℤ):O)/(q:O)^2) (aReal^2 - aR^2)
     linarith only [htri,hdiv_d,hQ2_le,ha2_sq_err,show (1:O)/(q:O)+2/(q:O)=3/(q:O) by ring]
   exact hfinish (by ring) hnum (by norm_num)
 . have hdKZ:(0:ℤ) < (d:ℤ)*(K:ℤ):=mul_pos hdZ hKZ
   have h1 : |(((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)) -
       ((Int.ediv (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)):ℤ):O)/(q:O)^2| <=
       1/(q:O)^2:=by
     have h:=hedQ2 (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)) hdKZ
     have heq:((((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ):ℤ):O)/(((d:ℤ)*(K:ℤ):ℤ):O)/(q:O)^2 =
         (((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)):=by
       dsimp only [aR];push_cast;field_simp
     rwa [heq] at h
   have h2 : |((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
       (((N:O) - 2*(d:O))*aR)/((d:O)*(K:O))| <= 2/(q:O):=by
     have heq:((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
         (((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)) =
         (((N:O) - 2*(d:O))/((d:O)*(K:O)))*(aReal - aR):=by field_simp;ring
     rw [heq,abs_mul]
     have hcoef : |((N:O) - 2*(d:O))/((d:O)*(K:O))| <= 2:=by
       rw [abs_div,abs_of_pos (mul_pos hd_pos hK_pos),div_le_iff₀ (mul_pos hd_pos hK_pos)]
       have h28:28<=d*(d+3):=by nlinarith only [hd]
       have hN1:(N:O)<=2*(K:O):=by exact_mod_cast (by omega:N<=2*K)
       have h2K:(2:O)*(K:O)<=2*((d:O)*(K:O)):=by
         have hd1:(1:O)<=(d:O):=by exact_mod_cast (by omega:1<=d)
         nlinarith only [hd1,hK_pos]
       have h2d:(2:O)*(d:O)<=2*((d:O)*(K:O)):=by nlinarith only [h1_le_K,hd_pos]
       rw [abs_le];constructor <;> linarith only [hN1,h2K,h2d,show (0:O)<=(N:O) by positivity,show (0:O)<=(d:O) by positivity]
     have hmul:=mul_le_mul hcoef ha1_err (abs_nonneg _) (by norm_num)
     linarith only [hmul,show (2:O)*(1/(q:O))=2/(q:O) by ring]
   have htri:=abs_add_le (((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
     (((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)))
     ((((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)) -
     ((Int.ediv (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)):ℤ):O)/(q:O)^2)
   rw [show ((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
     (((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)) +
     ((((N:O) - 2*(d:O))*aR)/((d:O)*(K:O)) -
     ((Int.ediv (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)):ℤ):O)/(q:O)^2) =
     ((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) -
     ((Int.ediv (((N:ℤ) - 2*(d:ℤ))*aI*(q:ℤ)) ((d:ℤ)*(K:ℤ)):ℤ):O)/(q:O)^2 by ring] at htri
   have h313:(3:O)/(q:O)<=13/(q:O):=by rw [div_le_div_iff_of_pos_right hQ];norm_num
   linarith only [htri,h1,h2,hQ2_le,h313,show (2:O)/(q:O)+1/(q:O)=3/(q:O) by ring]
 . refine le_trans (hdivK _ _) ?_
   have hnum : |-aReal^3 - 1 - ((-((q:ℤ)*(q:ℤ)) - a3I*(q:ℤ):ℤ):O)/(q:O)^2| <= 5/(q:O):=by
     have heq : -aReal^3 - 1 - ((-((q:ℤ)*(q:ℤ)) - a3I*(q:ℤ):ℤ):O)/(q:O)^2 =
         -(aReal^3 - (a3I:O)/(q:O)):=by push_cast;field_simp;ring
     rw [heq,abs_neg];exact ha3_err
   exact hfinish (by ring) hnum (by norm_num)
 . refine le_trans (hdivK _ _) ?_
   have hnum : |-aReal^2 - aReal - ((-aI*aI - aI*(q:ℤ):ℤ):O)/(q:O)^2| <= 3/(q:O):=by
     have heq : -aReal^2 - aReal - ((-aI*aI - aI*(q:ℤ):ℤ):O)/(q:O)^2 =
         -(aReal^2 - aR^2) - (aReal - aR):=by dsimp only [aR];push_cast;field_simp;ring
     rw [heq]
     have htri:=abs_sub (-(aReal^2 - aR^2)) (aReal - aR)
     rw [abs_neg] at htri
     linarith only [htri,ha2_sq_err,ha1_err,show (2:O)/(q:O)+1/(q:O)=3/(q:O) by ring]
   exact hfinish (by ring) hnum (by norm_num)
lemma mRg (q:ℕ) (hq:1<=q) {d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2) (hK:K=N - 2)
   (r t:ℤ) {e:ℤ} (he:e = -1\/e=1) {aReal:O} {aAbs:ℕ}
   (ha_le : |aReal| <= 1) (_ha_sgn:aReal=(e:O) * |aReal|)
   (ha_err : |aReal - (e:O)*(aAbs:O)/(q:O)| <= 1/(q:O))
   (ha_q:(aAbs:O)<=(q:O)) :
   let m:=mkMQ q d N K r t e aAbs
   (∀ k:Fin 14,|mVal d N K k aReal - (m.get14 k:O)/((q:O)^2)| <= 13/(q:O)) /\
   |((r - e:ℤ):O)/(K:O) - (m.m14:O)/((q:O)^2)| <= 1/((q:O)^2) /\
   |((t - e:ℤ):O)/(K:O) - (m.m15:O)/((q:O)^2)| <= 1/((q:O)^2):=by
 have hQ:(0:O) < q:=by exact_mod_cast (by omega:0 < q)
 have hK_ge:14<=K:=by
   have:28<=d*(d+3):=by nlinarith only [hd]
   omega
 have hK_pos:(0:O) < K:=by positivity
 have hKZ:(0:ℤ) < (K:ℤ):=by positivity
 have hd_pos:(0:O) < d:=by positivity
 have hdZ:(0:ℤ) < (d:ℤ):=by positivity
 have hdd2_pos:(0:O) < (d:O)*((d:O)+2):=by positivity
 have hdd2Z:(0:ℤ) < (d:ℤ)*((d:ℤ)+2):=by positivity
 have hQ2pos:(0:O) < (q:O)^2:=sq_pos_of_pos hQ
 have hQ2inv:0<=1/(q:O)^2:=by positivity
 have hedQ2:∀ (numZ denZ:ℤ),0 < denZ ->
     |(numZ:O)/(denZ:O)/(q:O)^2 - ((Int.ediv numZ denZ:ℤ):O)/(q:O)^2| <=
       1/(q:O)^2:=by
   intro numZ denZ hden
   have hd:=int_ediv_err numZ hden
   rw [abs_le];constructor
   . have:=div_le_div_of_nonneg_right hd.2 hQ2pos.le;linarith only [this,hQ2inv]
   . have:=div_le_div_of_nonneg_right hd.1.le hQ2pos.le;rw [sub_div] at this;linarith only [this]
 have hdivK:∀ (numR:O) (numZ:ℤ),
     |numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       |numR - (numZ:O)/(q:O)^2| / (K:O)+1/(q:O)^2:=by
   intro numR numZ
   have h1 : |(numZ:O)/(K:O)/(q:O)^2 - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2| <=
       1/(q:O)^2:=by simpa using hedQ2 numZ (K:ℤ) hKZ
   have h2 : |numR/(K:O) - (numZ:O)/(K:O)/(q:O)^2| =
       |numR - (numZ:O)/(q:O)^2| / (K:O):=by
     rw [show numR/(K:O) - (numZ:O)/(K:O)/(q:O)^2 =
       (numR - (numZ:O)/(q:O)^2)/(K:O) by ring,abs_div,abs_of_pos hK_pos]
   have htri:=abs_add_le (numR/(K:O) - (numZ:O)/(K:O)/(q:O)^2)
     ((numZ:O)/(K:O)/(q:O)^2 - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2)
   rw [show numR/(K:O) - (numZ:O)/(K:O)/(q:O)^2 +
     ((numZ:O)/(K:O)/(q:O)^2 - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2) =
     numR/(K:O) - ((Int.ediv numZ (K:ℤ):ℤ):O)/(q:O)^2 by ring] at htri
   linarith only [htri,h1,h2]
 have hQ2_le:1/(q:O)^2<=1/(q:O):=by
   rw [div_le_div_iff₀ hQ2pos hQ];nlinarith [show (1:O)<=(q:O) by exact_mod_cast hq]
 have h1_le_K:(1:O)<=(K:O):=by exact_mod_cast (by omega:1<=K)
 have hfinish:∀ {x y b:O},x=y -> |y| <= b/(q:O)->b+1<=13 ->
     |x| / (K:O)+1/(q:O)^2<=13/(q:O):=by
   intro x y b hxy hy hb
   rw [hxy]
   have h1:=le_trans (div_le_self (abs_nonneg _) h1_le_K) hy
   have h2:(b+1)/(q:O)<=13/(q:O):=(div_le_div_iff_of_pos_right hQ).mpr hb
   linarith only [h1,hQ2_le,h2,show b/(q:O)+1/(q:O)=(b+1)/(q:O) by ring]
 obtain ⟨ha1_err,ha2_sq_err,ha3_err,ha4_err⟩:=mRp hq he ha_le ha_err ha_q
 obtain ⟨hm0,hm2,hm3,hm5,hm6⟩ :=
   mRl hd hN hK hQ hQ2_le hd_pos hdZ hK_pos hKZ h1_le_K ha1_err ha2_sq_err ha3_err hedQ2 hdivK hfinish
 have hm9:=mR49 (N:=N) hQ hQ2_le hdd2Z ha4_err hedQ2 hdivK hfinish
 have hm10:=mR40 hd hN hQ hQ2_le hdd2_pos hdd2Z ha1_err ha3_err hedQ2 hdivK hfinish
 have hm11:=mR41 hd hN hQ hQ2_le hdd2_pos hdd2Z ha2_sq_err hedQ2 hdivK hfinish
 refine ⟨?_,?_,?_⟩
 . intro ⟨k,hk⟩
   match k with
   | 0 =>
     rw [show mVal d N K ⟨0,hk⟩ aReal=(-aReal - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero,pow_one,mul_zero,zero_sub]]
     exact hm0
   | 1 =>
     rw [show mVal d N K ⟨1,hk⟩ aReal=(-aReal - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero,pow_one,mul_zero,zero_sub];ring]
     exact hm0
   | 2 =>
     rw [show mVal d N K ⟨2,hk⟩ aReal=((N:O)*(1/(d:O)) - aReal^2 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero]]
     exact hm2
   | 3 =>
     rw [show mVal d N K ⟨3,hk⟩ aReal=((N:O)*(aReal/(d:O)) - aReal - aReal)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_one]]
     exact hm3
   | 4 =>
     rw [show mVal d N K ⟨4,hk⟩ aReal=((N:O)*(1/(d:O)) - aReal^2 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero];ring]
     exact hm2
   | 5 =>
     rw [show mVal d N K ⟨5,hk⟩ aReal=(-aReal^3 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero,mul_zero,zero_sub]]
     exact hm5
   | 6 =>
     rw [show mVal d N K ⟨6,hk⟩ aReal=(-aReal^2 - aReal)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_one,mul_zero,zero_sub]]
     exact hm6
   | 7 =>
     rw [show mVal d N K ⟨7,hk⟩ aReal=(-aReal^2 - aReal)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_one,mul_zero,zero_sub];ring]
     exact hm6
   | 8 =>
     rw [show mVal d N K ⟨8,hk⟩ aReal=(-aReal^3 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero,mul_zero,zero_sub];ring]
     exact hm5
   | 9 =>
     rw [show mVal d N K ⟨9,hk⟩ aReal=((N:O)*(3/((d:O)*((d:O)+2))) - aReal^4 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero]]
     exact hm9
   | 10 =>
     rw [show mVal d N K ⟨10,hk⟩ aReal=((N:O)*(3*aReal/((d:O)*((d:O)+2))) - aReal^3 - aReal)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_one]]
     exact hm10
   | 11 =>
     rw [show mVal d N K ⟨11,hk⟩ aReal=((N:O)*((1+2*aReal^2)/((d:O)*((d:O)+2))) - aReal^2 - aReal^2)/(K:O) by
       simp only [mVal,muVal,mPm,mQm]]
     exact hm11
   | 12 =>
     rw [show mVal d N K ⟨12,hk⟩ aReal=((N:O)*(3*aReal/((d:O)*((d:O)+2))) - aReal^3 - aReal)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_one];ring]
     exact hm10
   | 13 =>
     rw [show mVal d N K ⟨13,hk⟩ aReal=((N:O)*(3/((d:O)*((d:O)+2))) - aReal^4 - 1)/(K:O) by
       simp only [mVal,muVal,mPm,mQm,pow_zero];ring]
     exact hm9
   | n+14=>omega
 . dsimp only [mkMQ]
   have h1:=hdivK ((r - e:ℤ):O) ((r - e)*((q:ℤ)*(q:ℤ)))
   have h0 : |((r - e:ℤ):O) - (((r - e)*((q:ℤ)*(q:ℤ)):ℤ):O)/(q:O)^2| = 0:=by
     have:(((r - e)*((q:ℤ)*(q:ℤ)):ℤ):O)/(q:O)^2=((r - e:ℤ):O):=by
       push_cast;field_simp
     rw [this,sub_self,abs_zero]
   rw [h0,zero_div,zero_add] at h1
   exact h1
 . dsimp only [mkMQ]
   have h1:=hdivK ((t - e:ℤ):O) ((t - e)*((q:ℤ)*(q:ℤ)))
   have h0 : |((t - e:ℤ):O) - (((t - e)*((q:ℤ)*(q:ℤ)):ℤ):O)/(q:O)^2| = 0:=by
     have:(((t - e)*((q:ℤ)*(q:ℤ)):ℤ):O)/(q:O)^2=((t - e:ℤ):O):=by
       push_cast;field_simp
     rw [this,sub_self,abs_zero]
   rw [h0,zero_div,zero_add] at h1
   exact h1
lemma mRow_err {d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2) (hK:K=N - 2)
   (r t:ℤ) {e:ℤ} (he:e = -1\/e=1) {aReal:O} {aAbs:ℕ}
   (ha_le : |aReal| <= 1) (ha_sgn:aReal=(e:O) * |aReal|)
   (ha_err : |aReal - (e:O)*(aAbs:O)/(Q:O)| <= 1/(Q:O))
   (ha_q:(aAbs:O)<=(Q:O)) :
   let m:=mkMRow d N K r t e aAbs
   (∀ k:Fin 14,|mVal d N K k aReal - (m.get14 k:O)/((Q:O)^2)| <= 13/(Q:O)) /\
   |((r - e:ℤ):O)/(K:O) - (m.m14:O)/((Q:O)^2)| <= 1/((Q:O)^2) /\
   |((t - e:ℤ):O)/(K:O) - (m.m15:O)/((Q:O)^2)| <= 1/((Q:O)^2) :=
 mRg Q (by norm_num [Q]) hd hN hK r t he ha_le ha_sgn ha_err ha_q
lemma nat_div_eq (a b:ℕ):Nat.div a b=a/b:=rfl
lemma nat_sub_eq (a b:ℕ):Nat.sub a b=a - b:=rfl
lemma nat_pow_eq (a b:ℕ):Nat.pow a b=a^b:=rfl
def gAN (posProd:Bool) (Q2gt a2 twoA xMid yAbs:ℕ):Bool :=
 let sumSq:=Nat.add (Nat.add a2 (Nat.mul xMid xMid)) (Nat.mul yAbs yAbs)
 let cross:=Nat.div (Nat.mul (Nat.mul twoA xMid) yAbs) Q
 match posProd with
 | true=>Nat.ble sumSq (Nat.add Q2gt cross)
 | false=>Nat.ble (Nat.add sumSq cross) Q2gt
lemma abs_fFun_sub_le {d:ℕ} (hd:4<=d) (B:DBd d) {e:ℤ} (he:e = -1\/e=1)
   (u w:O) : |fFun d (e:O) u - fFun d (e:O) w| <= B.v * |u - w| := by
 have hdiff:∀ x,HasDerivAt (fFun d (e:O)) (fFun' d (e:O) x) x :=
   fun x=>hdFF hd (e:O) x
 have hbd:∀ x,‖fFun' d (e:O) x‖ <= B.v:=fun x=>by
   rw [Real.norm_eq_abs];exact B.hf1 e he x
 have hlip:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun x _=>(hdiff x).hasDerivWithinAt) (fun x _=>hbd x) convex_univ (Set.mem_univ w) (Set.mem_univ u)
 simpa only [Real.norm_eq_abs] using hlip
lemma fFun_avg_mid_err {d M_half:ℕ} (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   {e:ℤ} (he:e = -1\/e=1) {k:ℕ} {t:O}
   (ht0:(k:O)*delta M_half<=t) (ht1:t<=((k+1:ℕ):O)*delta M_half) :
   |fFun d (e:O) t - (fFun d (e:O) ((k:O)*delta M_half) +
     fFun d (e:O) (((k+1:ℕ):O)*delta M_half))/2| <=
     B.v*delta M_half/2+B.v*delta M_half^2/8:=by
 set δ := delta M_half
 have hδ : 0 < δ := delta_pos hM
 let mid:=((k:O)+1/2) * δ
 have hmid0:(k:O) * δ <= mid:=by dsimp only [mid];linarith
 have hmid1:mid<=((k+1:ℕ):O) * δ := by dsimp only [mid];push_cast;linarith
 have h1 : |fFun d (e:O) t - fFun d (e:O) mid| <= B.v * δ / 2:=by
   have hlip:=abs_fFun_sub_le hd B he t mid
   have hdist : |t - mid| <= δ / 2:=by
     rw [abs_le];dsimp only [mid];push_cast at ht1;constructor <;> linarith
   have:=mul_le_mul_of_nonneg_left hdist B.hv_nn
   linarith
 have h2 : |fFun d (e:O) mid - (fFun d (e:O) ((k:O) * δ) +
     fFun d (e:O) (((k+1:ℕ):O) * δ))/2| <= B.v * δ ^ 2/8:=by
   have hint:=interp1D_abs (a:=(k:O) * δ) (b:=((k+1:ℕ):O) * δ)
     (by push_cast;linarith) B.hv_nn
     (fun x _=>hdFF hd (e:O) x)
     (fun x _=>hdFF' hd (e:O) x)
     (fun x _=>B.hf2 e he x) mid ⟨hmid0,hmid1⟩
   have hend:((k+1:ℕ):O) * δ - (k:O) * δ = δ := by push_cast;ring
   have hs:(mid - (k:O) * δ) / δ = 1/2:=by dsimp only [mid];field_simp;ring
   rw [hend,hs] at hint
   have heq:(1 - (1:O)/2)*fFun d (e:O) ((k:O) * δ) +
       (1/2)*fFun d (e:O) (((k+1:ℕ):O) * δ) =
       (fFun d (e:O) ((k:O) * δ)+fFun d (e:O) (((k+1:ℕ):O) * δ))/2:=by ring
   rw [heq] at hint;linarith
 have htri:=abs_add_le (fFun d (e:O) t - fFun d (e:O) mid)
   (fFun d (e:O) mid - (fFun d (e:O) ((k:O) * δ)+fFun d (e:O) (((k+1:ℕ):O) * δ))/2)
 rw [show fFun d (e:O) t - fFun d (e:O) mid +
   (fFun d (e:O) mid - (fFun d (e:O) ((k:O) * δ)+fFun d (e:O) (((k+1:ℕ):O) * δ))/2) =
   fFun d (e:O) t - (fFun d (e:O) ((k:O) * δ)+fFun d (e:O) (((k+1:ℕ):O) * δ))/2 by ring] at htri
 linarith
lemma gANfs {d M_half:ℕ} (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   {e i_s j_s:ℤ} (he:e = -1\/e=1) (hi:i_s = -1\/i_s=1) (hj:j_s = -1\/j_s=1)
   {a0 b:ℕ} {α β : O}
   (hα0:(a0:O)*delta M_half <= α) (hα1 : α <= ((a0+1:ℕ):O)*delta M_half)
   (hβ0:(b:O)*delta M_half <= β) (hβ1 : β <= ((b+1:ℕ):O)*delta M_half)
   {a0Abs a1Abs x0Abs x1Abs yAbs:ℕ}
   (ha0 : |fFun d (e:O) ((a0:O)*delta M_half) - (e:O)*(a0Abs:O)/(Q:O)| <= 1/(Q:O))
   (ha1 : |fFun d (e:O) (((a0+1:ℕ):O)*delta M_half) - (e:O)*(a1Abs:O)/(Q:O)| <= 1/(Q:O))
   (hx0 : |fFun d (i_s:O) ((b:O)*delta M_half) - (i_s:O)*(x0Abs:O)/(Q:O)| <= 1/(Q:O))
   (hx1 : |fFun d (i_s:O) (((b+1:ℕ):O)*delta M_half) - (i_s:O)*(x1Abs:O)/(Q:O)| <= 1/(Q:O))
   (hy0 : |fFun d (j_s:O) ((((b:O) - (a0:O))*delta M_half)) - (j_s:O)*(yAbs:O)/(Q:O)| <= 1/(Q:O))
   {gt:ℕ} (hgt:gTR M_half B.uNeg B.uPos B.v e i_s j_s<=(gt:O)/((Q:O)^2))
   (hact:gAN (decide (0 < e*i_s*j_s)) (Q*Q+gt)
     (((a0Abs+a1Abs)/2)*((a0Abs+a1Abs)/2)) (2*((a0Abs+a1Abs)/2))
     ((x0Abs+x1Abs)/2) yAbs=false) :
   1 - fFun d (e:O) α ^ 2 - fFun d (i_s:O) β ^ 2 - fFun d (j_s:O) (β - α)^2 +
     2*fFun d (e:O) α * fFun d (i_s:O) β * fFun d (j_s:O) (β - α) < 0:=by
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hQ2:(0:O) < (Q:O)^2:=sq_pos_of_pos hQ
 set δ := delta M_half
 have hδ_le : δ <= (31416:O)/(10000*(M_half:O)):=dApp hM
 have hδ_nn:0 <= δ := (delta_pos hM).le
 set aMid:ℕ:=(a0Abs+a1Abs)/2
 set xMid:ℕ:=(x0Abs+x1Abs)/2
 set a:=fFun d (e:O) α
 set x:=fFun d (i_s:O) β
 set y:=fFun d (j_s:O) (β - α)
 set aH:O:=(e:O)*(aMid:O)/(Q:O)
 set xH:O:=(i_s:O)*(xMid:O)/(Q:O)
 set yH:O:=(j_s:O)*(yAbs:O)/(Q:O)
 have he_abs : |(e:O)| = 1:=by rcases he with rfl | rfl <;> norm_num
 have hi_abs : |(i_s:O)| = 1:=by rcases hi with rfl | rfl <;> norm_num
 have hj_abs : |(j_s:O)| = 1:=by rcases hj with rfl | rfl <;> norm_num
 have hhalf_err:∀ n:ℕ,|((n/2:ℕ):O) - (n:O)/2| <= 1/2:=fun n=>by
   have h1:2*(n/2)<=n:=Nat.mul_div_le n 2
   have h2:n<=2*(n/2)+1:=by omega
   have h1R:2*((n/2:ℕ):O)<=(n:O):=by exact_mod_cast h1
   have h2R:(n:O)<=2*((n/2:ℕ):O)+1:=by exact_mod_cast h2
   rw [abs_le];constructor <;> linarith
 have htab_avg:∀ {s:ℤ} {u0 u1:O} {n0 n1:ℕ},|(s:O)| = 1 ->
     |u0 - (s:O)*(n0:O)/(Q:O)| <= 1/(Q:O) ->
     |u1 - (s:O)*(n1:O)/(Q:O)| <= 1/(Q:O) ->
     |(u0+u1)/2 - (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O)| <= 3/(2*(Q:O)):=by
   intro s u0 u1 n0 n1 hs h0 h1
   have hA : |(u0+u1)/2 - (s:O)*(((n0+n1:ℕ):O)/2)/(Q:O)| <= 1/(Q:O):=by
     have heq:(u0+u1)/2 - (s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) =
         ((u0 - (s:O)*(n0:O)/(Q:O))+(u1 - (s:O)*(n1:O)/(Q:O)))/2:=by
       push_cast;ring
     rw [heq,abs_div,abs_of_pos (by norm_num:(0:O) < 2)]
     exact div_le_of_le_mul₀ (by norm_num) (by positivity) (le_trans (abs_add_le _ _) (by linarith only [h0,h1]))
   have hB : |(s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) -
       (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O)| <= 1/(2*(Q:O)):=by
     have heq:(s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) -
         (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O) =
         (s:O)*(((n0+n1:ℕ):O)/2 - (((n0+n1)/2:ℕ):O))/(Q:O):=by ring
     rw [heq,abs_div,abs_mul,hs,one_mul,abs_of_pos hQ,abs_sub_comm]
     have:=hhalf_err (n0+n1)
     rw [div_le_iff₀ hQ];linarith only [this,show 1/(2*(Q:O))*(Q:O)=1/2 by field_simp]
   have htri:=abs_add_le ((u0+u1)/2 - (s:O)*(((n0+n1:ℕ):O)/2)/(Q:O))
     ((s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) - (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O))
   rw [show (u0+u1)/2 - (s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) +
     ((s:O)*(((n0+n1:ℕ):O)/2)/(Q:O) - (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O)) =
     (u0+u1)/2 - (s:O)*(((n0+n1)/2:ℕ):O)/(Q:O) by ring] at htri
   linarith only [htri,hA,hB,show 1/(Q:O)+1/(2*(Q:O))=3/(2*(Q:O)) by ring]
 have htabA : |(fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2 - aH| <=
     3/(2*(Q:O)):=htab_avg he_abs ha0 ha1
 have htabX : |(fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2 - xH| <=
     3/(2*(Q:O)):=htab_avg hi_abs hx0 hx1
 have hda : |a - aH| <= B.v * δ / 2+B.v * δ ^ 2/8+3/(2*(Q:O)):=by
   have hm:=fFun_avg_mid_err hd hM B he hα0 hα1
   have htri:=abs_add_le (a - (fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2)
     ((fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2 - aH)
   rw [sub_add_sub_cancel] at htri;linarith only [htri,hm,htabA]
 have hdx : |x - xH| <= B.v * δ / 2+B.v * δ ^ 2/8+3/(2*(Q:O)):=by
   have hm:=fFun_avg_mid_err hd hM B hi hβ0 hβ1
   have htri:=abs_add_le (x - (fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2)
     ((fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2 - xH)
   rw [sub_add_sub_cancel] at htri;linarith only [htri,hm,htabX]
 have hdy : |y - yH| <= B.v * δ + 1/(Q:O):=by
   have hlip:=abs_fFun_sub_le hd B hj (β - α) (((b:O) - (a0:O)) * δ)
   have hdist : |(β - α) - ((b:O) - (a0:O)) * δ| <= δ := by
     rw [abs_le];push_cast at hα1 hβ1;constructor <;> linarith
   have h1 : |y - fFun d (j_s:O) (((b:O) - (a0:O)) * δ)| <= B.v * δ :=
     le_trans hlip (mul_le_mul_of_nonneg_left hdist B.hv_nn)
   have htri:=abs_add_le (y - fFun d (j_s:O) (((b:O) - (a0:O)) * δ))
     (fFun d (j_s:O) (((b:O) - (a0:O)) * δ) - yH)
   rw [sub_add_sub_cancel] at htri;linarith only [htri,h1,hy0]
 have ha_bd : |a| <= B.uOf e:=B.hf_abs he α
 have hx_bd : |x| <= B.uOf i_s:=B.hf_abs hi β
 have hy_bd : |y| <= B.uOf j_s:=B.hf_abs hj (β - α)
 have haH_bd : |aH| <= B.uOf e+3/(2*(Q:O)):=by
   have h1 : |(fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2| <= B.uOf e:=by
     rw [abs_div,abs_of_pos (by norm_num:(0:O) < 2)]
     linarith [abs_add_le (fFun d (e:O) ((a0:O) * δ)) (fFun d (e:O) (((a0+1:ℕ):O) * δ)),
       B.hf_abs he ((a0:O) * δ),B.hf_abs he (((a0+1:ℕ):O) * δ)]
   have h2 : |aH - (fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2| <=
       3/(2*(Q:O)):=by rwa [abs_sub_comm]
   have:=abs_add_le (aH - (fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2)
     ((fFun d (e:O) ((a0:O) * δ)+fFun d (e:O) (((a0+1:ℕ):O) * δ))/2)
   rw [sub_add_cancel] at this;linarith only [this,h1,h2]
 have hxH_bd : |xH| <= B.uOf i_s+3/(2*(Q:O)):=by
   have h1 : |(fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2| <= B.uOf i_s:=by
     rw [abs_div,abs_of_pos (by norm_num:(0:O) < 2)]
     linarith [abs_add_le (fFun d (i_s:O) ((b:O) * δ)) (fFun d (i_s:O) (((b+1:ℕ):O) * δ)),
       B.hf_abs hi ((b:O) * δ),B.hf_abs hi (((b+1:ℕ):O) * δ)]
   have h2 : |xH - (fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2| <=
       3/(2*(Q:O)):=by rwa [abs_sub_comm]
   have:=abs_add_le (xH - (fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2)
     ((fFun d (i_s:O) ((b:O) * δ)+fFun d (i_s:O) (((b+1:ℕ):O) * δ))/2)
   rw [sub_add_cancel] at this;linarith only [this,h1,h2]
 have hyH_bd : |yH| <= B.uOf j_s+1/(Q:O):=by
   have h1:=B.hf_abs hj (((b:O) - (a0:O)) * δ)
   have h2 : |yH - fFun d (j_s:O) (((b:O) - (a0:O)) * δ)| <= 1/(Q:O):=by
     rwa [abs_sub_comm]
   have:=abs_add_le (yH - fFun d (j_s:O) (((b:O) - (a0:O)) * δ))
     (fFun d (j_s:O) (((b:O) - (a0:O)) * δ))
   rw [sub_add_cancel] at this;linarith
 have hQ_big:(1000:O)<=(Q:O):=by norm_num [Q]
 have hG_diff : |(1 - a^2 - x^2 - y^2+2*a*x*y) -
     (1 - aH^2 - xH^2 - yH^2+2*aH*xH*yH)| + 1/(Q:O)^2 <=
     gTR M_half B.uNeg B.uPos B.v e i_s j_s:=by
   have hsp:(1 - a^2 - x^2 - y^2+2*a*x*y) -
       (1 - aH^2 - xH^2 - yH^2+2*aH*xH*yH) =
       (a - aH)*(-(a+aH)+2*x*y) +
       (x - xH)*(-(x+xH)+2*aH*y) +
       (y - yH)*(-(y+yH)+2*aH*xH):=by ring
   rw [hsp]
   set ue:=B.uOf e;set ui:=B.uOf i_s;set uj:=B.uOf j_s
   have hue0:0<=ue:=B.uOf_nn e;have hue1:ue<=1:=B.uOf_le e
   have hui0:0<=ui:=B.uOf_nn i_s;have hui1:ui<=1:=B.uOf_le i_s
   have huj0:0<=uj:=B.uOf_nn j_s;have huj1:uj<=1:=B.uOf_le j_s
   have hC1 : |-(a+aH)+2*x*y| <= 2*(ue+ui*uj)+3/(2*(Q:O)):=by
     have h1 : |-(a+aH)| <= 2*ue+3/(2*(Q:O)):=by
       rw [abs_neg];exact le_trans (abs_add_le a aH) (by linarith)
     have h2 : |2*x*y| <= 2*(ui*uj):=by
       rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:O) < 2)]
       have : |x| * |y| <= ui*uj:=mul_le_mul hx_bd hy_bd (abs_nonneg y) hui0
       linarith
     exact le_trans (abs_add_le _ _) (by linarith)
   have hC2 : |-(x+xH)+2*aH*y| <= 2*(ui+ue*uj)+5/(Q:O):=by
     have h1 : |-(x+xH)| <= 2*ui+3/(2*(Q:O)):=by
       rw [abs_neg];exact le_trans (abs_add_le x xH) (by linarith only [hx_bd,hxH_bd])
     have h2 : |2*aH*y| <= 2*(ue*uj)+3/(Q:O):=by
       rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:O) < 2)]
       have hm1 : |aH| * |y| <= (ue+3/(2*(Q:O)))*uj :=
         mul_le_mul haH_bd hy_bd (abs_nonneg y) (by positivity)
       have hm2:(3/(2*(Q:O)))*uj<=3/(2*(Q:O)) :=
         mul_le_of_le_one_right (by positivity) huj1
       have hexp:2*((ue+3/(2*(Q:O)))*uj)=2*(ue*uj)+2*((3/(2*(Q:O)))*uj):=by ring
       have hq3:2*(3/(2*(Q:O)))=3/(Q:O):=by ring
       linarith only [hm1,hm2,hexp,hq3]
     have hq5:3/(2*(Q:O))+3/(Q:O)<=5/(Q:O):=by
       rw [show 3/(2*(Q:O))+3/(Q:O)=(9/2)/(Q:O) by ring,
         div_le_div_iff_of_pos_right hQ];norm_num
     exact le_trans (abs_add_le _ _) (by linarith only [h1,h2,hq5])
   have hC3 : |-(y+yH)+2*aH*xH| <= 2*(uj+ue*ui)+8/(Q:O):=by
     have h1 : |-(y+yH)| <= 2*uj+1/(Q:O):=by
       rw [abs_neg];exact le_trans (abs_add_le y yH) (by linarith only [hy_bd,hyH_bd])
     have h2 : |2*aH*xH| <= 2*(ue*ui)+7/(Q:O):=by
       rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:O) < 2)]
       have hm1 : |aH| * |xH| <= (ue+3/(2*(Q:O)))*(ui+3/(2*(Q:O))) :=
         mul_le_mul haH_bd hxH_bd (abs_nonneg xH) (by positivity)
       have hqsq:9/(4*(Q:O)^2)<=1/(2*(Q:O)):=by
         rw [div_le_div_iff₀ (by positivity) (by positivity)]
         have:18*(Q:O)<=4*(Q:O)^2:=by nlinarith only [hQ_big,hQ]
         linarith only [this]
       have hu_sum:3*(ue+ui)/(Q:O)<=6/(Q:O):=by
         rw [div_le_div_iff_of_pos_right hQ];linarith only [hue1,hui1]
       have hexp:2*((ue+3/(2*(Q:O)))*(ui+3/(2*(Q:O)))) =
           2*(ue*ui)+3*(ue+ui)/(Q:O)+2*(9/(4*(Q:O)^2)):=by ring
       have hq7:6/(Q:O)+2*(1/(2*(Q:O)))=7/(Q:O):=by ring
       linarith only [hm1,hqsq,hu_sum,hexp,hq7]
     have hq8:1/(Q:O)+7/(Q:O)=8/(Q:O):=by ring
     exact le_trans (abs_add_le _ _) (by linarith only [h1,h2,hq8])
   set da:=B.v * δ / 2+B.v * δ ^ 2/8
   set dy:=B.v * δ
   have hv_nn:0<=B.v:=B.hv_nn
   have hda_nn:0<=da:=by dsimp only [da];positivity
   have hdy_nn:0<=dy:=by dsimp only [dy];positivity
   have hda_le:da<=B.v*((31416:O)/(10000*(M_half:O)))/2 +
       B.v*((31416:O)/(10000*(M_half:O)))^2/8:=by
     dsimp only [da]
     have hsq : δ ^ 2<=((31416:O)/(10000*(M_half:O)))^2 :=
       pow_le_pow_left₀ hδ_nn hδ_le 2
     have h1:=mul_le_mul_of_nonneg_left hδ_le B.hv_nn
     have h2:=mul_le_mul_of_nonneg_left hsq B.hv_nn
     linarith
   have hdy_le:dy<=B.v*((31416:O)/(10000*(M_half:O))) :=
     mul_le_mul_of_nonneg_left hδ_le B.hv_nn
   have hda_small:da<=1/10:=by
     dsimp only [da]
     have hsq:B.v * δ ^ 2<=1/10:=by
       calc B.v * δ ^ 2=(B.v * δ) * δ := by ring
         _<=(1/10)*1:=mul_le_mul hvd hδ1 hδ_nn (by norm_num)
         _=1/10:=by ring
     linarith
   have hdy_small:dy<=1/10:=hvd
   have hq_small:1/(Q:O)^2<=1/(1000*(Q:O)):=by
     rw [div_le_div_iff₀ hQ2 (by positivity)];nlinarith only [hQ_big,hQ]
   have hT1 : |(a - aH)*(-(a+aH)+2*x*y)| <=
       2*(ue+ui*uj)*da+7/(Q:O):=by
     rw [abs_mul]
     have hmul:=mul_le_mul hda hC1 (abs_nonneg _) (by positivity)
     have h1:2*(ue+ui*uj)<=4:=by
       have:=mul_le_one₀ hui1 huj0 huj1;linarith only [hue1,this]
     have h2:(3/2)*(2*(ue+ui*uj))/(Q:O)<=6/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [h1]
     have h3:(3/2)*da/(Q:O)<=(1/2)/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [hda_small]
     have hexp:(da+3/(2*(Q:O)))*(2*(ue+ui*uj)+3/(2*(Q:O))) =
         2*(ue+ui*uj)*da+(3/2)*(2*(ue+ui*uj))/(Q:O) +
         (3/2)*da/(Q:O)+(9/4)*(1/(Q:O)^2):=by ring
     have hq4:(9/4)*(1/(Q:O)^2)<=(1/2)/(Q:O):=by
       have:(9/4)*(1/(1000*(Q:O)))<=(1/2)/(Q:O):=by
         rw [show (9/4)*(1/(1000*(Q:O)))=(9/4000)/(Q:O) by ring,
           div_le_div_iff_of_pos_right hQ];norm_num
       linarith only [hq_small,this]
     have hsum:(6:O)/(Q:O)+(1/2)/(Q:O)+(1/2)/(Q:O)=7/(Q:O):=by ring
     linarith only [hmul,hexp,h2,h3,hq4,hsum]
   have hT2 : |(x - xH)*(-(x+xH)+2*aH*y)| <=
       2*(ui+ue*uj)*da+7/(Q:O):=by
     rw [abs_mul]
     have hmul:=mul_le_mul hdx hC2 (abs_nonneg _) (by positivity)
     have h1:2*(ui+ue*uj)<=4:=by
       have:=mul_le_one₀ hue1 huj0 huj1;linarith only [hui1,this]
     have h2:(3/2)*(2*(ui+ue*uj))/(Q:O)<=6/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [h1]
     have h3:5*da/(Q:O)<=(1/2)/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [hda_small]
     have hexp:(da+3/(2*(Q:O)))*(2*(ui+ue*uj)+5/(Q:O)) =
         2*(ui+ue*uj)*da+(3/2)*(2*(ui+ue*uj))/(Q:O) +
         5*da/(Q:O)+(15/2)*(1/(Q:O)^2):=by ring
     have hq4:(15/2)*(1/(Q:O)^2)<=(1/2)/(Q:O):=by
       have:(15/2)*(1/(1000*(Q:O)))<=(1/2)/(Q:O):=by
         rw [show (15/2)*(1/(1000*(Q:O)))=(15/2000)/(Q:O) by ring,
           div_le_div_iff_of_pos_right hQ];norm_num
       linarith only [hq_small,this]
     have hsum:(6:O)/(Q:O)+(1/2)/(Q:O)+(1/2)/(Q:O)=7/(Q:O):=by ring
     linarith only [hmul,hexp,h2,h3,hq4,hsum]
   have hT3 : |(y - yH)*(-(y+yH)+2*aH*xH)| <=
       2*(uj+ue*ui)*dy+5/(Q:O):=by
     rw [abs_mul]
     have hmul:=mul_le_mul hdy hC3 (abs_nonneg _) (by positivity)
     have h1:2*(uj+ue*ui)<=4:=by
       have:=mul_le_one₀ hue1 hui0 hui1;linarith only [huj1,this]
     have h2:(2*(uj+ue*ui))/(Q:O)<=4/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [h1]
     have h3:8*dy/(Q:O)<=(4/5)/(Q:O):=by
       rw [div_le_div_iff_of_pos_right hQ];linarith only [hdy_small]
     have hexp:(dy+1/(Q:O))*(2*(uj+ue*ui)+8/(Q:O)) =
         2*(uj+ue*ui)*dy+(2*(uj+ue*ui))/(Q:O) +
         8*dy/(Q:O)+8*(1/(Q:O)^2):=by ring
     have hq4:8*(1/(Q:O)^2)<=(1/5)/(Q:O):=by
       have:8*(1/(1000*(Q:O)))<=(1/5)/(Q:O):=by
         rw [show 8*(1/(1000*(Q:O)))=(8/1000)/(Q:O) by ring,
           div_le_div_iff_of_pos_right hQ];norm_num
       linarith only [hq_small,this]
     have hsum:(4:O)/(Q:O)+(4/5)/(Q:O)+(1/5)/(Q:O)=5/(Q:O):=by ring
     linarith only [hmul,hexp,h2,h3,hq4,hsum]
   have htri:=abs_add_le
     ((a - aH)*(-(a+aH)+2*x*y)+(x - xH)*(-(x+xH)+2*aH*y))
     ((y - yH)*(-(y+yH)+2*aH*xH))
   have htri2:=abs_add_le ((a - aH)*(-(a+aH)+2*x*y))
     ((x - xH)*(-(x+xH)+2*aH*y))
   have hq1:1/(Q:O)^2<=1/(Q:O):=by
     rw [div_le_div_iff₀ hQ2 hQ];nlinarith only [hQ_big,hQ]
   unfold gTR
   have hmono1:2*(ue+ui*uj)*da<=2*(ue+ui*uj) *
       (B.v*((31416:O)/(10000*(M_half:O)))/2 +
         B.v*((31416:O)/(10000*(M_half:O)))^2/8) :=
     mul_le_mul_of_nonneg_left hda_le (by positivity)
   have hmono2:2*(ui+ue*uj)*da<=2*(ui+ue*uj) *
       (B.v*((31416:O)/(10000*(M_half:O)))/2 +
         B.v*((31416:O)/(10000*(M_half:O)))^2/8) :=
     mul_le_mul_of_nonneg_left hda_le (by positivity)
   have hmono3:2*(uj+ue*ui)*dy<=2*(uj+ue*ui) *
       (B.v*((31416:O)/(10000*(M_half:O)))) :=
     mul_le_mul_of_nonneg_left hdy_le (by positivity)
   have hsumQ:(7:O)/(Q:O)+7/(Q:O)+5/(Q:O)+1/(Q:O)=20/(Q:O):=by ring
   dsimp only [ue,ui,uj,DBd.uOf] at hmono1 hmono2 hmono3 hT1 hT2 hT3
   linarith only [htri,htri2,hT1,hT2,hT3,hq1,hmono1,hmono2,hmono3,hsumQ]
 unfold gAN at hact;dsimp only at hact
 simp only [Nat.add_eq,Nat.mul_eq,nat_div_eq] at hact
 have hprod_eq:2*aH*xH*yH =
     ((e*i_s*j_s:ℤ):O)*((2*aMid*xMid*yAbs:ℕ):O)/(Q:O)^3:=by
   dsimp only [aH,xH,yH];push_cast;ring
 have hsq_eq:aH^2+xH^2+yH^2 =
     ((aMid*aMid+xMid*xMid+yAbs*yAbs:ℕ):O)/(Q:O)^2:=by
   have he2:(e:O)^2=1:=by rcases he with rfl | rfl <;> norm_num
   have hi2:(i_s:O)^2=1:=by rcases hi with rfl | rfl <;> norm_num
   have hj2:(j_s:O)^2=1:=by rcases hj with rfl | rfl <;> norm_num
   dsimp only [aH,xH,yH];push_cast
   calc ((e:O)*(aMid:O)/(Q:O))^2+((i_s:O)*(xMid:O)/(Q:O))^2 +
         ((j_s:O)*(yAbs:O)/(Q:O))^2
       = ((e:O)^2*((aMid:O)*(aMid:O))+(i_s:O)^2*((xMid:O)*(xMid:O)) +
         (j_s:O)^2*((yAbs:O)*(yAbs:O)))/(Q:O)^2:=by ring
     _=((aMid:O)*(aMid:O)+(xMid:O)*(xMid:O)+(yAbs:O)*(yAbs:O))/(Q:O)^2:=by
         rw [he2,hi2,hj2];ring
 have hGH_lt:1 - aH^2 - xH^2 - yH^2+2*aH*xH*yH <
     -((gt:O)/(Q:O)^2)+1/(Q:O)^2:=by
   have hdiv:=nat_div_err (2*aMid*xMid*yAbs)
   cases hpos:decide (0 < e*i_s*j_s)
   . rw [hpos] at hact;dsimp only at hact
     have hlt:Q*Q+gt <
         aMid*aMid+xMid*xMid+yAbs*yAbs+(2*aMid*xMid*yAbs)/Q :=
       Nat.lt_of_not_le (fun hle=>by rw [Nat.ble_eq.mpr hle] at hact;cases hact)
     have hltR:(Q:O)^2+(gt:O) <
         ((aMid*aMid+xMid*xMid+yAbs*yAbs:ℕ):O) +
         (((2*aMid*xMid*yAbs)/Q:ℕ):O):=by
       have h':((Q*Q+gt:ℕ):O) <
           ((aMid*aMid+xMid*xMid+yAbs*yAbs+(2*aMid*xMid*yAbs)/Q:ℕ):O):=by
         exact_mod_cast hlt
       push_cast at h' ⊢;linarith only [h',show (Q:O)*(Q:O)=(Q:O)^2 by ring]
     have hm1:(e*i_s*j_s:ℤ) = -1:=by
       have hf:¬ (0 < e*i_s*j_s):=decide_eq_false_iff_not.mp hpos
       rcases he with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
     rw [hprod_eq,hm1,Int.cast_neg,Int.cast_one,neg_one_mul]
     have hcross:(((2*aMid*xMid*yAbs)/Q:ℕ):O)/(Q:O)^2 <=
         ((2*aMid*xMid*yAbs:ℕ):O)/(Q:O)^3:=by
       have:=div_le_div_of_nonneg_right hdiv.2 hQ2.le
       rwa [div_div,show (Q:O)*(Q:O)^2=(Q:O)^3 by ring] at this
     have hdiv2:1+(gt:O)/(Q:O)^2 <
         aH^2+xH^2+yH^2+(((2*aMid*xMid*yAbs)/Q:ℕ):O)/(Q:O)^2:=by
       rw [hsq_eq]
       have:=div_lt_div_of_pos_right hltR hQ2
       rw [add_div,add_div,div_self hQ2.ne'] at this;exact this
     rw [neg_div]
     linarith only [hcross,hdiv2,show 0 < 1/(Q:O)^2 by positivity]
   . rw [hpos] at hact;dsimp only at hact
     have hlt:(Q*Q+gt+(2*aMid*xMid*yAbs)/Q:ℕ) <
         aMid*aMid+xMid*xMid+yAbs*yAbs :=
       Nat.lt_of_not_le (fun hle=>by rw [Nat.ble_eq.mpr hle] at hact;cases hact)
     have hltR:(Q:O)^2+(gt:O)+(((2*aMid*xMid*yAbs)/Q:ℕ):O) <
         ((aMid*aMid+xMid*xMid+yAbs*yAbs:ℕ):O):=by
       have h':((Q*Q+gt+(2*aMid*xMid*yAbs)/Q:ℕ):O) <
           ((aMid*aMid+xMid*xMid+yAbs*yAbs:ℕ):O):=by exact_mod_cast hlt
       push_cast at h' ⊢;linarith only [h',show (Q:O)*(Q:O)=(Q:O)^2 by ring]
     have hp1:(e*i_s*j_s:ℤ)=1:=by
       have ht:0 < e*i_s*j_s:=decide_eq_true_eq.mp hpos
       rcases he with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
     rw [hprod_eq,hp1,Int.cast_one,one_mul]
     have hcross:((2*aMid*xMid*yAbs:ℕ):O)/(Q:O)^3 <=
         (((2*aMid*xMid*yAbs)/Q:ℕ):O)/(Q:O)^2+1/(Q:O)^2:=by
       have:=div_le_div_of_nonneg_right hdiv.1 hQ2.le
       rw [sub_div,div_div,show (Q:O)*(Q:O)^2=(Q:O)^3 by ring] at this
       linarith only [this]
     have hdiv2:1+(gt:O)/(Q:O)^2+(((2*aMid*xMid*yAbs)/Q:ℕ):O)/(Q:O)^2 <
         aH^2+xH^2+yH^2:=by
       rw [hsq_eq]
       have:=div_lt_div_of_pos_right hltR hQ2
       rw [add_div,add_div,div_self hQ2.ne'] at this;exact this
     linarith only [hcross,hdiv2]
 have hle_abs:=le_abs_self ((1 - a^2 - x^2 - y^2+2*a*x*y) -
   (1 - aH^2 - xH^2 - yH^2+2*aH*xH*yH))
 linarith only [hle_abs,hG_diff,hgt,hGH_lt]
structure Vec16 where
 v0:ℤ
 v1:ℤ
 v2:ℤ
 v3:ℤ
 v4:ℤ
 v5:ℤ
 v6:ℤ
 v7:ℤ
 v8:ℤ
 v9:ℤ
 v10:ℤ
 v11:ℤ
 v12:ℤ
 v13:ℤ
 v14:ℤ
 v15:ℤ
def Vec16.get14 (v:Vec16):Fin 14->ℤ
 | ⟨0,_⟩=>v.v0 | ⟨1,_⟩=>v.v1 | ⟨2,_⟩=>v.v2 | ⟨3,_⟩=>v.v3
 | ⟨4,_⟩=>v.v4 | ⟨5,_⟩=>v.v5 | ⟨6,_⟩=>v.v6 | ⟨7,_⟩=>v.v7
 | ⟨8,_⟩=>v.v8 | ⟨9,_⟩=>v.v9 | ⟨10,_⟩=>v.v10 | ⟨11,_⟩=>v.v11
 | ⟨12,_⟩=>v.v12 | ⟨13,_⟩=>v.v13
inductive Cert where
 | empty
 | infeas (w:Vec16)
 | int (wp wn:Vec16) (kp kn:ℤ)
structure ETb where
 eNNN:W14
 gNNN:ℕ
 eNNP:W14
 gNNP:ℕ
 eNPN:W14
 gNPN:ℕ
 eNPP:W14
 gNPP:ℕ
 ePNN:W14
 gPNN:ℕ
 ePNP:W14
 gPNP:ℕ
 ePPN:W14
 gPPN:ℕ
 ePPP:W14
 gPPP:ℕ
def ETb.errOf (et:ETb) (e i_s j_s:ℤ):W14 :=
 if e = -1 then
   if i_s = -1 then (if j_s = -1 then et.eNNN else et.eNNP)
   else (if j_s = -1 then et.eNPN else et.eNPP)
 else
   if i_s = -1 then (if j_s = -1 then et.ePNN else et.ePNP)
   else (if j_s = -1 then et.ePPN else et.ePPP)
def ETb.gtolOf (et:ETb) (e i_s j_s:ℤ):ℕ :=
 if e = -1 then
   if i_s = -1 then (if j_s = -1 then et.gNNN else et.gNNP)
   else (if j_s = -1 then et.gNPN else et.gNPP)
 else
   if i_s = -1 then (if j_s = -1 then et.gPNN else et.gPNP)
   else (if j_s = -1 then et.gPPN else et.gPPP)
def TpQ (p:ℕ) (u v:ℚ):ℚ :=
 match p with
 | 0=>0
 | 1=>v
 | p=>(p:ℚ)*v*u^(p - 1)+(p:ℚ)*((p - 1:ℕ):ℚ)*v^2*u^(p - 2)
def D1pQ (p:ℕ) (u v:ℚ):ℚ :=
 match p with
 | 0=>0
 | p=>(p:ℚ)*v*u^(p - 1)
def mD2Q (d:ℕ) (k:Fin 14) (ue v:ℚ):ℚ :=
 match k.val with
 | 3=>v/(d:ℚ)
 | 10=>3*v/((d:ℚ)*((d:ℚ)+2))
 | 11=>2*TpQ 2 ue v/((d:ℚ)*((d:ℚ)+2))
 | 12=>3*v/((d:ℚ)*((d:ℚ)+2))
 | _=>0
def eIQ (d N K M_half uNegN uPosN vN:ℕ) (e i_s j_s:ℤ) (k:Fin 14):ℚ :=
 let δ : ℚ:=31416/(10000*(M_half:ℚ))
 let uNeg:ℚ:=(uNegN:ℚ)/1000
 let uPos:ℚ:=(uPosN:ℚ)/1000
 let v:ℚ:=(vN:ℚ)/1000
 let ue:=if e = -1 then uNeg else uPos
 let ui:=if i_s = -1 then uNeg else uPos
 let uj:=if j_s = -1 then uNeg else uPos
 let d2m:=((N:ℚ)*mD2Q d k ue v+TpQ (mPm k) ue v+TpQ (mQm k) ue v)/(K:ℚ)
 let d2a:=ui^mPm k*TpQ (mQm k) uj v
 let d2b:=TpQ (mPm k) ui v*uj^mQm k +
   2*D1pQ (mPm k) ui v*D1pQ (mQm k) uj v+ui^mPm k*TpQ (mQm k) uj v
 (δ ^ 2/8)*(d2m+d2a+d2b)+20/(Q:ℚ)
def gTQ (M_half uNegN uPosN vN:ℕ) (e i_s j_s:ℤ):ℚ :=
 let δ : ℚ:=31416/(10000*(M_half:ℚ))
 let uNeg:ℚ:=(uNegN:ℚ)/1000
 let uPos:ℚ:=(uPosN:ℚ)/1000
 let v:ℚ:=(vN:ℚ)/1000
 let ue:=if e = -1 then uNeg else uPos
 let ui:=if i_s = -1 then uNeg else uPos
 let uj:=if j_s = -1 then uNeg else uPos
 let da:=v * δ / 2+v * δ ^ 2/8
 let dy:=v * δ
 (2*(ue+ui*uj)*da+2*(ui+ue*uj)*da+2*(uj+ue*ui)*dy)+20/(Q:ℚ)
def cEOQ (d N K M_half uNegN uPosN vN:ℕ) (et:ETb) (e i_s j_s:ℤ):Bool :=
 let ev:=et.errOf e i_s j_s
 let gt:=et.gtolOf e i_s j_s
 let Q2:ℚ:=((Q:ℚ)^2)
 decide (gTQ M_half uNegN uPosN vN e i_s j_s<=(gt:ℚ)/Q2 /\
   ∀ k:Fin 14,eIQ d N K M_half uNegN uPosN vN e i_s j_s k<=(ev.get k:ℚ)/Q2)
def cETQ (d N K M_half uNegN uPosN vN:ℕ) (et:ETb):Bool :=
 cEOQ d N K M_half uNegN uPosN vN et (-1) (-1) (-1) &&
 cEOQ d N K M_half uNegN uPosN vN et (-1) (-1) 1 &&
 cEOQ d N K M_half uNegN uPosN vN et (-1) 1 (-1) &&
 cEOQ d N K M_half uNegN uPosN vN et (-1) 1 1 &&
 cEOQ d N K M_half uNegN uPosN vN et 1 (-1) (-1) &&
 cEOQ d N K M_half uNegN uPosN vN et 1 (-1) 1 &&
 cEOQ d N K M_half uNegN uPosN vN et 1 1 (-1) &&
 cEOQ d N K M_half uNegN uPosN vN et 1 1 1
lemma TpQ_cast (p:ℕ) (u v:ℚ):((TpQ p u v:ℚ):O)=Tp p (u:O) (v:O):=by
 cases p with
 | zero=>simp [TpQ,Tp]
 | succ p =>
   cases p with
   | zero=>simp [TpQ,Tp]
   | succ p=>simp [TpQ,Tp]
lemma D1pQ_cast (p:ℕ) (u v:ℚ):((D1pQ p u v:ℚ):O)=D1p p (u:O) (v:O):=by
 cases p with
 | zero=>simp [D1pQ,D1p]
 | succ p=>simp [D1pQ,D1p]
lemma muD2BoundQ_cast (d:ℕ) (k:Fin 14) (ue v:ℚ) :
   ((mD2Q d k ue v:ℚ):O)=muD2Bound d k (ue:O) (v:O):=by
 fin_cases k <;> simp [mD2Q,muD2Bound,TpQ_cast]
lemma errInterpQ_cast (d N K M_half uNegN uPosN vN:ℕ) (e i_s j_s:ℤ) (k:Fin 14) :
   ((eIQ d N K M_half uNegN uPosN vN e i_s j_s k:ℚ):O) =
     eIR d N K M_half ((uNegN:O)/1000) ((uPosN:O)/1000) ((vN:O)/1000) e i_s j_s k:=by
 unfold eIQ eIR d2mB d2aB d2bB
 split_ifs <;> simp [muD2BoundQ_cast,TpQ_cast,D1pQ_cast]
lemma gramTolQ_cast (M_half uNegN uPosN vN:ℕ) (e i_s j_s:ℤ) :
   ((gTQ M_half uNegN uPosN vN e i_s j_s:ℚ):O) =
     gTR M_half ((uNegN:O)/1000) ((uPosN:O)/1000) ((vN:O)/1000) e i_s j_s:=by
 unfold gTQ gTR
 split_ifs <;> simp
def VET (d N K M_half:ℕ) (B:DBd d) (et:ETb):Prop :=
 ∀ e i_s j_s:ℤ,(e = -1\/e=1)->(i_s = -1\/i_s=1)->(j_s = -1\/j_s=1) ->
   gTR M_half B.uNeg B.uPos B.v e i_s j_s<=(et.gtolOf e i_s j_s:O)/((Q:O)^2) /\
   ∀ k:Fin 14,eIR d N K M_half B.uNeg B.uPos B.v e i_s j_s k <=
     ((et.errOf e i_s j_s).get k:O)/((Q:O)^2)
lemma cETQs {d N K M_half uNegN uPosN vN:ℕ} {B:DBd d} {et:ETb}
   (huN:B.uNeg=(uNegN:O)/1000) (huP:B.uPos=(uPosN:O)/1000) (hv:B.v=(vN:O)/1000)
   (hok:cETQ d N K M_half uNegN uPosN vN et=true) :
   VET d N K M_half B et:=by
 have h1:∀ e i_s j_s:ℤ,cEOQ d N K M_half uNegN uPosN vN et e i_s j_s=true ->
     gTR M_half B.uNeg B.uPos B.v e i_s j_s<=(et.gtolOf e i_s j_s:O)/((Q:O)^2) /\
     ∀ k:Fin 14,eIR d N K M_half B.uNeg B.uPos B.v e i_s j_s k <=
       ((et.errOf e i_s j_s).get k:O)/((Q:O)^2):=by
   intro e i_s j_s hc
   unfold cEOQ at hc
   simp only [decide_eq_true_eq] at hc
   rw [huN,huP,hv]
   constructor
   . rw [<- gramTolQ_cast]
     have hcast:((gTQ M_half uNegN uPosN vN e i_s j_s:ℚ):O) <=
         (((et.gtolOf e i_s j_s:ℚ)/((Q:ℚ)^2):ℚ):O):=Rat.cast_le.mpr hc.1
     simpa using hcast
   . intro k
     rw [<- errInterpQ_cast]
     have hcast:((eIQ d N K M_half uNegN uPosN vN e i_s j_s k:ℚ):O) <=
         ((((et.errOf e i_s j_s).get k:ℚ)/((Q:ℚ)^2):ℚ):O):=Rat.cast_le.mpr (hc.2 k)
     simpa using hcast
 unfold cETQ at hok
 simp only [Bool.and_eq_true] at hok
 intro e i_s j_s he hi hj
 rcases he with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
 . exact h1 _ _ _ hok.1.1.1.1.1.1.1
 . exact h1 _ _ _ hok.1.1.1.1.1.1.2
 . exact h1 _ _ _ hok.1.1.1.1.1.2
 . exact h1 _ _ _ hok.1.1.1.1.2
 . exact h1 _ _ _ hok.1.1.1.2
 . exact h1 _ _ _ hok.1.1.2
 . exact h1 _ _ _ hok.1.2
 . exact h1 _ _ _ hok.2
lemma le1g {α : Type} (L:List α) (hL:0 < L.length)
   (i:ℕ) (hi:i<=L.length) :
   (L ++ L.take 1)[i]'(by simp;omega)=L[i % L.length]'(Nat.mod_lt _ hL):=by
 by_cases h:i < L.length
 . rw [List.getElem_append_left h];congr 1;exact (Nat.mod_eq_of_lt h).symm
 . have heq:i=L.length:=by omega
   subst heq
   rw [List.getElem_append_right (le_refl _),List.getElem_take]
   simp [Nat.mod_self]
lemma ld1g {α : Type} (L:List α) (hL:0 < L.length)
   (sh i:ℕ) (hsh:sh < L.length) (hi:i<=L.length) :
   ((L ++ L).drop sh)[i]'(by simp;omega)=L[(i+sh) % L.length]'(Nat.mod_lt _ hL):=by
 rw [List.getElem_drop]
 by_cases h:sh+i < L.length
 . rw [List.getElem_append_left h];congr 1
   rw [show i+sh=sh+i by omega,Nat.mod_eq_of_lt h]
 . rw [List.getElem_append_right (Nat.le_of_not_lt h)];congr 1
   conv_rhs=>rw [show i+sh=(sh+i - L.length)+L.length by omega]
   rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma ld2g {α : Type} (L:List α) (hL:2<=L.length)
   (sh i:ℕ) (hsh:sh < L.length) (hi:i<=L.length+1) :
   ((L ++ L ++ L.take 2).drop sh)[i]'(by simp;omega) =
     L[(i+sh) % L.length]'(Nat.mod_lt _ (by omega)):=by
 rw [List.getElem_drop]
 by_cases h1:sh+i < L.length
 . rw [List.getElem_append_left (by simp;omega),List.getElem_append_left h1];congr 1
   rw [show i+sh=sh+i by omega,Nat.mod_eq_of_lt h1]
 . by_cases h2:sh+i < 2*L.length
   . rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (Nat.le_of_not_lt h1)];congr 1
     conv_rhs=>rw [show i+sh=(sh+i - L.length)+L.length by omega]
     rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   . have heq:sh+i=2*L.length:=by omega
     rw [List.getElem_append_right (by simp;omega),List.getElem_take]
     congr 1
     simp only [List.length_append]
     rw [show sh+i - (L.length+L.length)=0 by omega,
       show i+sh=2*L.length by omega,Nat.mul_mod_left]
inductive MT where
 | leaf (b:Bool)
 | node (l r:MT)
def MT.full:ℕ->MT
 | 0 => .leaf true
 | d+1=>let sub:=MT.full d;.node sub sub
def MT.Balanced:ℕ->MT->Prop
 | 0,.leaf _=>True
 | d+1,.node l r=>l.Balanced d/\r.Balanced d
 | _,_=>False
def MT.get:ℕ->ℕ->MT->Bool
 | 0,_,.leaf b=>b
 | d+1,idx,.node l r =>
   let half:=Nat.pow 2 d
   match Nat.blt idx half with
   | true=>l.get d idx
   | false=>r.get d (Nat.sub idx half)
 | _,_,_=>false
def MT.kill:ℕ->ℕ->MT->MT
 | 0,_,_ => .leaf false
 | d+1,idx,.node l r =>
   let half:=Nat.pow 2 d
   match Nat.blt idx half with
   | true => .node (l.kill d idx) r
   | false => .node l (r.kill d (Nat.sub idx half))
 | _,_,t=>t
def MT.toListAux:MT->List Bool->List Bool
 | .leaf b,acc=>b :: acc
 | .node l r,acc=>l.toListAux (r.toListAux acc)
def MT.toFullSymm (M_half:ℕ) (t:MT):List Bool :=
 let half:=(t.toListAux []).take M_half
 half ++ half.reverse
def akT:List (Bool × ℕ × ℕ)->MT->MT->MT × MT
 | [],tN,tP=>(tN,tP)
 | (isNeg,a0,_) :: rest,tN,tP =>
   match isNeg with
   | true=>akT rest (tN.kill 8 a0) tP
   | false=>akT rest tN (tP.kill 8 a0)
lemma MT.full_balanced:∀ d,(MT.full d).Balanced d
 | 0=>trivial
 | d+1=>⟨full_balanced d,full_balanced d⟩
lemma MT.kill_balanced:∀ d a0 (t:MT),t.Balanced d->(t.kill d a0).Balanced d
 | 0,_,.leaf _,_=>trivial
 | 0,_,.node _ _,h=>by cases h
 | d+1,a0,.node l r,⟨hl,hr⟩=>by
   unfold MT.kill;dsimp only
   cases Nat.blt a0 (Nat.pow 2 d)
   . exact ⟨hl,kill_balanced d _ r hr⟩
   . exact ⟨kill_balanced d _ l hl,hr⟩
 | _+1,_,.leaf _,h=>h
lemma MT.toListAux_eq (t:MT) (acc:List Bool) :
   t.toListAux acc=t.toListAux [] ++ acc:=by
 induction t generalizing acc with
 | leaf b=>simp [MT.toListAux]
 | node l r ihl ihr =>
   simp only [MT.toListAux]
   rw [ihl (r.toListAux acc),ihr acc,ihl (r.toListAux []),List.append_assoc]
lemma MT.toList_length:∀ {d:ℕ} {t:MT},t.Balanced d->(t.toListAux []).length=2^d
 | 0,.leaf _,_=>rfl
 | d+1,.node l r,⟨hl,hr⟩=>by
   simp only [MT.toListAux]
   rw [MT.toListAux_eq,List.length_append,toList_length hl,toList_length hr]
   ring
lemma MT.toList_getElem:∀ {d:ℕ} {t:MT} (hb:t.Balanced d) (i:ℕ) (hi:i < 2^d),
   (t.toListAux [])[i]'(by rw [toList_length hb];exact hi)=t.get d i
 | 0,.leaf b,_,i,hi=>by
   have hi0:i=0:=by omega
   subst hi0;rfl
 | d+1,.node l r,hb,i,hi=>by
   have ⟨hl,hr⟩:=hb
   have hpow:2^(d+1)=2^d+2^d:=by ring
   have hlist:(MT.node l r).toListAux []=l.toListAux [] ++ r.toListAux []:=by
     simp only [MT.toListAux];exact MT.toListAux_eq l (r.toListAux [])
   have hget:((MT.node l r).toListAux [])[i]'(by rw [toList_length hb];exact hi) =
       (l.toListAux [] ++ r.toListAux [])[i]'(by rw [List.length_append,toList_length hl,toList_length hr];omega):=by
     simp only [hlist]
   rw [hget];unfold MT.get;dsimp only
   by_cases hlt:i < 2^d
   . have hblt:Nat.blt i (Nat.pow 2 d)=true:=Nat.blt_eq.mpr hlt
     rw [hblt,List.getElem_append_left (by rw [toList_length hl];exact hlt)]
     exact toList_getElem hl i hlt
   . have hblt:Nat.blt i (Nat.pow 2 d)=false:=Bool.eq_false_iff.mpr (fun ht=>hlt (Nat.blt_eq.mp ht))
     rw [hblt,List.getElem_append_right (by rw [toList_length hl];omega)]
     simp only [toList_length hl]
     exact toList_getElem hr (i - 2^d) (by omega)
lemma MT.get_full:∀ d i,i < 2^d->(MT.full d).get d i=true
 | 0,_,_=>rfl
 | d+1,i,hi=>by
   have hpow:2^(d+1)=2^d+2^d:=by ring
   unfold MT.full MT.get;dsimp only
   cases h:Nat.blt i (Nat.pow 2 d)
   . have hge:¬ i < 2^d:=fun ht=>by
       have ht':Nat.blt i (Nat.pow 2 d)=true:=Nat.blt_eq.mpr ht
       rw [ht'] at h;cases h
     exact get_full d (i - 2^d) (by omega)
   . exact get_full d i (Nat.blt_eq.mp h)
lemma MT.get_node (d:ℕ) (l r:MT) (i:ℕ) :
   (MT.node l r).get (d+1) i =
     match Nat.blt i (Nat.pow 2 d) with
     | true=>l.get d i
     | false=>r.get d (Nat.sub i (Nat.pow 2 d)):=rfl
lemma MT.kill_node (d a0:ℕ) (l r:MT) :
   (MT.node l r).kill (d+1) a0 =
     match Nat.blt a0 (Nat.pow 2 d) with
     | true=>MT.node (l.kill d a0) r
     | false=>MT.node l (r.kill d (Nat.sub a0 (Nat.pow 2 d))):=rfl
lemma MT.get_kill_ne:∀ {d:ℕ} {t:MT} (_hb:t.Balanced d) {a0 i:ℕ}
   (_ha0:a0 < 2^d) (_hi:i < 2^d) (_hne:i≠a0),(t.kill d a0).get d i=t.get d i
 | 0,.leaf _,_,a0,i,ha0,hi,hne=>by omega
 | d+1,.node l r,⟨hl,hr⟩,a0,i,ha0,hi,hne=>by
   have hpow:2^(d+1)=2^d+2^d:=by ring
   rw [MT.kill_node]
   cases ha:Nat.blt a0 (Nat.pow 2 d) with
   | false =>
     dsimp only;rw [MT.get_node,MT.get_node]
     cases hi':Nat.blt i (Nat.pow 2 d) with
     | false =>
       dsimp only
       have h1:¬ a0 < 2^d:=fun ht=>by have ht':Nat.blt a0 (Nat.pow 2 d)=true:=Nat.blt_eq.mpr ht;rw [ht'] at ha;cases ha
       have h2:¬ i < 2^d:=fun ht=>by have ht':Nat.blt i (Nat.pow 2 d)=true:=Nat.blt_eq.mpr ht;rw [ht'] at hi';cases hi'
       simp only [nat_sub_eq,nat_pow_eq]
       exact get_kill_ne hr (by omega) (by omega) (by omega)
     | true=>rfl
   | true =>
     dsimp only;rw [MT.get_node,MT.get_node]
     cases hi':Nat.blt i (Nat.pow 2 d) with
     | false=>rfl
     | true =>
       dsimp only
       exact get_kill_ne hl (Nat.blt_eq.mp ha) (Nat.blt_eq.mp hi') hne
lemma MT.toFullSymm_length {M_half:ℕ} (hM:M_half<=256) {t:MT} (hb:t.Balanced 8) :
   (t.toFullSymm M_half).length=2*M_half:=by
 unfold MT.toFullSymm
 have hl:=MT.toList_length hb
 simp only [List.length_append,List.length_reverse,List.length_take,hl]
 omega
lemma MT.toFullSymm_getElem {M_half:ℕ} (hM:M_half<=256) {t:MT} (hb:t.Balanced 8)
   {k:ℕ} (hk:k < 2*M_half) :
   (t.toFullSymm M_half)[k]'(by rw [toFullSymm_length hM hb];exact hk) =
     t.get 8 (if k < M_half then k else 2*M_half - 1 - k):=by
 unfold MT.toFullSymm
 have hl:=MT.toList_length hb
 have htl:((t.toListAux []).take M_half).length=M_half:=by simp [hl];omega
 by_cases h1:k < M_half
 . simp only [h1,↓reduceIte]
   rw [List.getElem_append_left (by omega),List.getElem_take]
   exact MT.toList_getElem hb k (by omega)
 . simp only [h1,↓reduceIte]
   rw [List.getElem_append_right (by omega),List.getElem_reverse,List.getElem_take]
   have hidx:((t.toListAux []).take M_half).length - 1 - (k - ((t.toListAux []).take M_half).length) =
       2*M_half - 1 - k:=by omega
   simp only [hidx]
   exact MT.toList_getElem hb (2*M_half - 1 - k) (by omega)
lemma akTB:∀ (steps:List (Bool × ℕ × ℕ)) (tN tP:MT),
   tN.Balanced 8->tP.Balanced 8 ->
   (akT steps tN tP).1.Balanced 8/\(akT steps tN tP).2.Balanced 8
 | [],_,_,hN,hP=>⟨hN,hP⟩
 | (isNeg,a0,_) :: rest,tN,tP,hN,hP=>by
   cases isNeg
   . exact akTB rest tN (tP.kill 8 a0) hN (MT.kill_balanced 8 a0 tP hP)
   . exact akTB rest (tN.kill 8 a0) tP (MT.kill_balanced 8 a0 tN hN) hP
lemma applyKillsTree_append:∀ (s1 s2:List (Bool × ℕ × ℕ)) (tN tP:MT),
   akT (s1 ++ s2) tN tP =
     akT s2 (akT s1 tN tP).1 (akT s1 tN tP).2
 | [],_,_,_=>rfl
 | (isNeg,a0,_) :: rest,s2,tN,tP=>by
   cases isNeg <;> exact applyKillsTree_append rest s2 _ _
def cEF (posP:Bool) (Q2gt a2 twoA:ℕ)
   (aIs aJs:List Bool) (pIs pJs:List Pow4):Bool :=
 match aIs with
 | []=>true
 | aI :: aIs =>
   match aJs with
   | aJ2 :: aJs1 =>
     match aJs1 with
     | aJ1 :: _ =>
       match pIs with
       | pI0 :: pIs1 =>
         match pIs1 with
         | pI1 :: _ =>
           match pJs with
           | _ :: pJs1 =>
             match pJs1 with
             | pJ0 :: _ =>
               match aI with
               | false=>cEF posP Q2gt a2 twoA aIs aJs1 pIs1 pJs1
               | true =>
                 match Bool.or aJ1 aJ2 with
                 | false=>cEF posP Q2gt a2 twoA aIs aJs1 pIs1 pJs1
                 | true =>
                   match gAN posP Q2gt a2 twoA (Nat.div (Nat.add pI0.x1 pI1.x1) 2) pJ0.x1 with
                   | true=>false
                   | false=>cEF posP Q2gt a2 twoA aIs aJs1 pIs1 pJs1
             | _=>false
           | _=>false
         | _=>false
       | _=>false
     | _=>false
   | _=>false
lemma cEFs (posP:Bool) (Q2gt a2 twoA:ℕ) :
   ∀ (aIs aJs:List Bool) (pIs pJs:List Pow4)
     (hJ:aIs.length+1<=aJs.length) (hPI:aIs.length+1<=pIs.length) (hPJ:aIs.length+2<=pJs.length),
     cEF posP Q2gt a2 twoA aIs aJs pIs pJs=true ->
     ∀ b (hb:b < aIs.length),
       (aIs[b]&&(aJs[b+1]'(by omega)||aJs[b]'(by omega)) &&
         gAN posP Q2gt a2 twoA
           (((pIs[b]'(by omega)).x1+(pIs[b+1]'(by omega)).x1)/2)
           (pJs[b+1]'(by omega)).x1)=false:=by
 intro aIs
 induction aIs with
 | nil=>intro _ _ _ _ _ _ _ b hb;simp at hb
 | cons aI aIs ih =>
   intro aJs pIs pJs hJ hPI hPJ hok b hb
   cases aJs with | nil=>simp at hJ | cons aJ2 aJs1 =>
   cases aJs1 with | nil=>simp at hJ | cons aJ1 aJs2 =>
   cases pIs with | nil=>simp at hPI | cons pI0 pIs1 =>
   cases pIs1 with | nil=>simp at hPI | cons pI1 pIs2 =>
   cases pJs with | nil=>simp at hPJ | cons pJm1 pJs1 =>
   cases pJs1 with | nil=>simp at hPJ | cons pJ0 pJs2 =>
   unfold cEF at hok;dsimp only at hok
   have hJ':aIs.length+1<=(aJ1 :: aJs2).length:=by simp at hJ ⊢;omega
   have hPI':aIs.length+1<=(pI1 :: pIs2).length:=by simp at hPI ⊢;omega
   have hPJ':aIs.length+2<=(pJ0 :: pJs2).length:=by simp at hPJ ⊢;omega
   cases haI:aI
   . rw [haI] at hok;dsimp only at hok
     cases b with
     | zero=>simp
     | succ b=>exact ih _ _ _ hJ' hPI' hPJ' hok b (Nat.lt_of_succ_lt_succ hb)
   . rw [haI] at hok;dsimp only at hok
     cases hor:Bool.or aJ1 aJ2
     . rw [hor] at hok;dsimp only at hok
       cases b with
       | zero=>simp [show (aJ1||aJ2)=false from hor]
       | succ b=>exact ih _ _ _ hJ' hPI' hPJ' hok b (Nat.lt_of_succ_lt_succ hb)
     . rw [hor] at hok;dsimp only at hok
       cases hgr:gAN posP Q2gt a2 twoA (Nat.div (Nat.add pI0.x1 pI1.x1) 2) pJ0.x1
       . rw [hgr] at hok;dsimp only at hok
         cases b with
         | zero=>rw [Nat.add_eq,nat_div_eq] at hgr;simp [hgr]
         | succ b=>exact ih _ _ _ hJ' hPI' hPJ' hok b (Nat.lt_of_succ_lt_succ hb)
       . rw [hgr] at hok;cases hok
structure LoopCtx where
 posP:Bool
 Q2gt:ℕ
 a2:ℕ
 twoA:ℕ
 cL0:ℕ
 cR0:ℕ
 cL1:ℕ
 cR1:ℕ
 kwPos:W14
 kwNeg:W14
def cLC (ctx:LoopCtx) (prev aJ2:Bool) (pI0 pJm1 pJ0:Pow4)
   (aIs aJs:List Bool) (pIs pJs:List Pow4):Bool :=
 match aIs,aJs,pIs,pJs with
 | [],_,_,_=>true
 | aI :: aIs,aJ1 :: aJs,pI1 :: pIs,pJp1 :: pJs =>
   match aI with
   | false=>cLC ctx false aJ1 pI1 pJ0 pJp1 aIs aJs pIs pJs
   | true =>
     match Bool.or aJ1 aJ2 with
     | false=>cLC ctx false aJ1 pI1 pJ0 pJp1 aIs aJs pIs pJs
     | true =>
       match gAN ctx.posP ctx.Q2gt ctx.a2 ctx.twoA (Nat.div (Nat.add pI0.x1 pI1.x1) 2) pJ0.x1 with
       | false=>cLC ctx false aJ1 pI1 pJ0 pJp1 aIs aJs pIs pJs
       | true =>
         Bool.and
           (Bool.or prev (cCP ctx.cL0 ctx.cR0 ctx.cL1 ctx.cR1 ctx.kwPos ctx.kwNeg pI0 pJ0 pJm1))
           (Bool.and (cCP ctx.cL0 ctx.cR0 ctx.cL1 ctx.cR1 ctx.kwPos ctx.kwNeg pI1 pJp1 pJ0)
             (cLC ctx true aJ1 pI1 pJ0 pJp1 aIs aJs pIs pJs))
 | _,_,_,_=>false
def cLF (ctx:LoopCtx) (prev:Bool)
   (aIs aJs:List Bool) (pIs pJs:List Pow4):Bool :=
 match aJs,pIs,pJs with
 | aJ2 :: aJs,pI0 :: pIs,pJm1 :: pJ0 :: pJs=>cLC ctx prev aJ2 pI0 pJm1 pJ0 aIs aJs pIs pJs
 | _,_,_=>match aIs with | []=>true | _=>false
set_option maxRecDepth 2000 in
lemma cLCs (ctx:LoopCtx) :
   ∀ (aIs aJs:List Bool) (pIs pJs:List Pow4) (prev aJ2:Bool) (pI0 pJm1 pJ0:Pow4)
     (hJ:aIs.length<=aJs.length) (hPI:aIs.length<=pIs.length) (hPJ:aIs.length<=pJs.length),
     (prev=true->∀ _h0:0 < aIs.length,
       ctx.cL0+dot14 ctx.kwNeg pI0 pJ0<=ctx.cR0+dot14 ctx.kwPos pI0 pJ0 /\
       ctx.cL1+dot14 ctx.kwNeg pI0 pJm1<=ctx.cR1+dot14 ctx.kwPos pI0 pJm1) ->
     cLC ctx prev aJ2 pI0 pJm1 pJ0 aIs aJs pIs pJs=true ->
     ∀ b (hb:b < aIs.length),
       (aIs[b]&&((aJ2 :: aJs)[b+1]'(by simp;omega)||(aJ2 :: aJs)[b]'(by simp;omega)) &&
         gAN ctx.posP ctx.Q2gt ctx.a2 ctx.twoA
           ((((pI0 :: pIs)[b]'(by simp;omega)).x1+((pI0 :: pIs)[b+1]'(by simp;omega)).x1)/2)
           ((pJm1 :: pJ0 :: pJs)[b+1]'(by simp;omega)).x1)=true ->
       ctx.cL0+dot14 ctx.kwNeg ((pI0 :: pIs)[b]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+1]'(by simp;omega)) <=
         ctx.cR0+dot14 ctx.kwPos ((pI0 :: pIs)[b]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+1]'(by simp;omega)) /\
       ctx.cL1+dot14 ctx.kwNeg ((pI0 :: pIs)[b]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b]'(by simp;omega)) <=
         ctx.cR1+dot14 ctx.kwPos ((pI0 :: pIs)[b]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b]'(by simp;omega)) /\
       ctx.cL0+dot14 ctx.kwNeg ((pI0 :: pIs)[b+1]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+2]'(by simp;omega)) <=
         ctx.cR0+dot14 ctx.kwPos ((pI0 :: pIs)[b+1]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+2]'(by simp;omega)) /\
       ctx.cL1+dot14 ctx.kwNeg ((pI0 :: pIs)[b+1]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+1]'(by simp;omega)) <=
         ctx.cR1+dot14 ctx.kwPos ((pI0 :: pIs)[b+1]'(by simp;omega)) ((pJm1 :: pJ0 :: pJs)[b+1]'(by simp;omega)):=by
 intro aIs
 induction aIs with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ b hb;simp at hb
 | cons aI aIs ih =>
   intro aJs pIs pJs prev aJ2 pI0 pJm1 pJ0 hJ hPI hPJ hprev hok b hb hact
   cases aJs with | nil=>simp at hJ | cons aJ1 aJs =>
   cases pIs with | nil=>simp at hPI | cons pI1 pIs =>
   cases pJs with | nil=>simp at hPJ | cons pJp1 pJs =>
   unfold cLC at hok
   have hJ':aIs.length<=aJs.length:=by simp at hJ;omega
   have hPI':aIs.length<=pIs.length:=by simp at hPI;omega
   have hPJ':aIs.length<=pJs.length:=by simp at hPJ;omega
   cases haI:aI
   . rw [haI] at hok;dsimp only at hok
     cases b with
     | zero=>simp [haI] at hact
     | succ b =>
       simp only [List.getElem_cons_succ] at hact ⊢
       exact ih aJs pIs pJs false aJ1 pI1 pJ0 pJp1 hJ' hPI' hPJ' (fun hf=>by cases hf) hok b (Nat.lt_of_succ_lt_succ hb) hact
   . rw [haI] at hok;dsimp only at hok
     cases hor:Bool.or aJ1 aJ2
     . rw [hor] at hok;dsimp only at hok
       cases b with
       | zero=>simp [show (aJ1||aJ2)=false from hor] at hact
       | succ b =>
         simp only [List.getElem_cons_succ] at hact ⊢
         exact ih aJs pIs pJs false aJ1 pI1 pJ0 pJp1 hJ' hPI' hPJ' (fun hf=>by cases hf) hok b (Nat.lt_of_succ_lt_succ hb) hact
     . rw [hor] at hok;dsimp only at hok
       cases hgr:gAN ctx.posP ctx.Q2gt ctx.a2 ctx.twoA (Nat.div (Nat.add pI0.x1 pI1.x1) 2) pJ0.x1
       . rw [hgr] at hok;dsimp only at hok
         cases b with
         | zero=>rw [Nat.add_eq,nat_div_eq] at hgr;simp [hgr] at hact
         | succ b =>
           simp only [List.getElem_cons_succ] at hact ⊢
           exact ih aJs pIs pJs false aJ1 pI1 pJ0 pJp1 hJ' hPI' hPJ' (fun hf=>by cases hf) hok b (Nat.lt_of_succ_lt_succ hb) hact
       . rw [hgr] at hok;dsimp only at hok
         simp only [Bool.and_eq_true] at hok
         have ⟨hok0,hok1,hrest⟩:=hok
         have hp1:=cCPs hok1
         cases b with
         | zero =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ]
           have hp0:ctx.cL0+dot14 ctx.kwNeg pI0 pJ0<=ctx.cR0+dot14 ctx.kwPos pI0 pJ0 /\
               ctx.cL1+dot14 ctx.kwNeg pI0 pJm1<=ctx.cR1+dot14 ctx.kwPos pI0 pJm1:=by
             cases prev with
             | true=>exact hprev rfl (by simp)
             | false=>exact cCPs (by simpa using hok0)
           exact ⟨hp0.1,hp0.2,hp1.1,hp1.2⟩
         | succ b =>
           simp only [List.getElem_cons_succ] at hact ⊢
           exact ih aJs pIs pJs true aJ1 pI1 pJ0 pJp1 hJ' hPI' hPJ' (fun _ _=>hp1) hrest b (Nat.lt_of_succ_lt_succ hb) hact
lemma cLFs (ctx:LoopCtx) :
   ∀ (aIs aJs:List Bool) (pIs pJs:List Pow4) (prev:Bool)
     (hJ:aIs.length+1<=aJs.length) (hPI:aIs.length+1<=pIs.length) (hPJ:aIs.length+2<=pJs.length),
     (prev=true->∀ _h0:0 < aIs.length,
       ctx.cL0+dot14 ctx.kwNeg (pIs[0]'(by omega)) (pJs[1]'(by omega)) <=
         ctx.cR0+dot14 ctx.kwPos (pIs[0]'(by omega)) (pJs[1]'(by omega)) /\
       ctx.cL1+dot14 ctx.kwNeg (pIs[0]'(by omega)) (pJs[0]'(by omega)) <=
         ctx.cR1+dot14 ctx.kwPos (pIs[0]'(by omega)) (pJs[0]'(by omega))) ->
     cLF ctx prev aIs aJs pIs pJs=true ->
     ∀ b (hb:b < aIs.length),
       (aIs[b]&&(aJs[b+1]'(by omega)||aJs[b]'(by omega)) &&
         gAN ctx.posP ctx.Q2gt ctx.a2 ctx.twoA
           (((pIs[b]'(by omega)).x1+(pIs[b+1]'(by omega)).x1)/2)
           (pJs[b+1]'(by omega)).x1)=true ->
       ctx.cL0+dot14 ctx.kwNeg (pIs[b]'(by omega)) (pJs[b+1]'(by omega)) <=
         ctx.cR0+dot14 ctx.kwPos (pIs[b]'(by omega)) (pJs[b+1]'(by omega)) /\
       ctx.cL1+dot14 ctx.kwNeg (pIs[b]'(by omega)) (pJs[b]'(by omega)) <=
         ctx.cR1+dot14 ctx.kwPos (pIs[b]'(by omega)) (pJs[b]'(by omega)) /\
       ctx.cL0+dot14 ctx.kwNeg (pIs[b+1]'(by omega)) (pJs[b+2]'(by omega)) <=
         ctx.cR0+dot14 ctx.kwPos (pIs[b+1]'(by omega)) (pJs[b+2]'(by omega)) /\
       ctx.cL1+dot14 ctx.kwNeg (pIs[b+1]'(by omega)) (pJs[b+1]'(by omega)) <=
         ctx.cR1+dot14 ctx.kwPos (pIs[b+1]'(by omega)) (pJs[b+1]'(by omega)):=by
 intro aIs aJs pIs pJs prev hJ hPI hPJ hprev hok b hb hact
 cases aJs with | nil=>simp at hJ | cons aJ2 aJs =>
 cases pIs with | nil=>simp at hPI | cons pI0 pIs =>
 cases pJs with | nil=>simp at hPJ | cons pJm1 pJs1 =>
 cases pJs1 with | nil=>simp at hPJ | cons pJ0 pJs =>
 unfold cLF at hok;dsimp only at hok
 exact cLCs ctx aIs aJs pIs pJs prev aJ2 pI0 pJm1 pJ0
   (by simp at hJ;omega) (by simp at hPI;omega) (by simp at hPJ;omega)
   (fun hp h0=>by simpa only [List.getElem_cons_zero,List.getElem_cons_succ] using hprev hp h0)
   hok b hb hact
def dotMRow (w:Vec16) (m:MRow):ℤ :=
 w.v0*m.m0+w.v1*m.m1+w.v2*m.m2+w.v3*m.m3 +
 w.v4*m.m4+w.v5*m.m5+w.v6*m.m6+w.v7*m.m7 +
 w.v8*m.m8+w.v9*m.m9+w.v10*m.m10+w.v11*m.m11 +
 w.v12*m.m12+w.v13*m.m13+w.v14*m.m14+w.v15*m.m15
def eSW (w:Vec16) (ev:W14):ℤ :=
 |w.v0| * (ev.w0:ℤ) + |w.v1| * (ev.w1:ℤ) + |w.v2| * (ev.w2:ℤ) + |w.v3| * (ev.w3:ℤ) +
 |w.v4| * (ev.w4:ℤ) + |w.v5| * (ev.w5:ℤ) + |w.v6| * (ev.w6:ℤ) + |w.v7| * (ev.w7:ℤ) +
 |w.v8| * (ev.w8:ℤ) + |w.v9| * (ev.w9:ℤ) + |w.v10| * (ev.w10:ℤ) + |w.v11| * (ev.w11:ℤ) +
 |w.v12| * (ev.w12:ℤ) + |w.v13| * (ev.w13:ℤ) + |w.v14| + |w.v15|
def spP (K:ℕ) (z:ℤ):ℕ:=if 0<=z then K*z.toNat else 0
def spN (K:ℕ) (z:ℤ):ℕ:=if z < 0 then K*(-z).toNat else 0
lemma splitPos_sub_splitNeg (K:ℕ) (z:ℤ) :
   ((spP K z:ℕ):O) - ((spN K z:ℕ):O)=(K:O)*(z:O):=by
 unfold spP spN
 by_cases hz:0<=z
 . have hnot:¬ z < 0:=not_lt.mpr hz
   simp only [hz,hnot,↓reduceIte,Nat.cast_zero,sub_zero,Nat.cast_mul]
   have:((z.toNat:ℕ):ℤ)=z:=Int.toNat_of_nonneg hz
   have hR:((z.toNat:ℕ):O)=(z:O):=by exact_mod_cast this
   rw [hR]
 . have hlt:z < 0:=not_le.mp hz
   simp only [hz,hlt,↓reduceIte,Nat.cast_zero,zero_sub,Nat.cast_mul]
   have:(((-z).toNat:ℕ):ℤ) = -z:=Int.toNat_of_nonneg (by omega)
   have hR:(((-z).toNat:ℕ):O) = -(z:O):=by exact_mod_cast this
   rw [hR];ring
def sW14P (K:ℕ) (w:Vec16) (i_s j_s:ℤ):W14 :=
 let ij:=i_s*j_s
 ⟨spP K (w.v0*i_s),spP K (w.v1*j_s),
  spP K w.v2,spP K (w.v3*ij),spP K w.v4,
  spP K (w.v5*i_s),spP K (w.v6*j_s),spP K (w.v7*i_s),spP K (w.v8*j_s),
  spP K w.v9,spP K (w.v10*ij),spP K w.v11,spP K (w.v12*ij),spP K w.v13⟩
def sW14N (K:ℕ) (w:Vec16) (i_s j_s:ℤ):W14 :=
 let ij:=i_s*j_s
 ⟨spN K (w.v0*i_s),spN K (w.v1*j_s),
  spN K w.v2,spN K (w.v3*ij),spN K w.v4,
  spN K (w.v5*i_s),spN K (w.v6*j_s),spN K (w.v7*i_s),spN K (w.v8*j_s),
  spN K w.v9,spN K (w.v10*ij),spN K w.v11,spN K (w.v12*ij),spN K w.v13⟩
lemma splitW14_sub {K:ℕ} (w:Vec16) {i_s j_s:ℤ}
   (hi:i_s = -1\/i_s=1) (hj:j_s = -1\/j_s=1) (k:Fin 14) :
   (((sW14P K w i_s j_s).get k:ℕ):O) - (((sW14N K w i_s j_s).get k:ℕ):O) =
     (K:O)*(w.get14 k:O)*(i_s:O)^mPm k*(j_s:O)^mQm k:=by
 have hi2:(i_s:O)^2=1:=by rcases hi with rfl | rfl <;> norm_num
 have hj2:(j_s:O)^2=1:=by rcases hj with rfl | rfl <;> norm_num
 have hi3:(i_s:O)^3=(i_s:O):=by rcases hi with rfl | rfl <;> norm_num
 have hj3:(j_s:O)^3=(j_s:O):=by rcases hj with rfl | rfl <;> norm_num
 have hi4:(i_s:O)^4=1:=by rcases hi with rfl | rfl <;> norm_num
 have hj4:(j_s:O)^4=1:=by rcases hj with rfl | rfl <;> norm_num
 fin_cases k <;>
   simp only [sW14P,sW14N,W14.get,Vec16.get14,mPm,mQm,splitPos_sub_splitNeg,
     Int.cast_mul,pow_zero,pow_one,hi2,hj2,hi3,hj3,hi4,hj4] <;> ring
def intLt0 (z:ℤ):Bool:=match z with | .negSucc _=>true | .ofNat _=>false
lemma intLt0_eq_true (z:ℤ):intLt0 z=true ↔ z < 0:=by
 cases z <;> simp [intLt0]
def mkMR (d N K:ℕ) (r t e:ℤ) (aAbs:ℕ):MRow :=
 let QZ:ℤ := .ofNat Q
 let Q2:ℤ := .ofNat (Nat.mul Q Q)
 let dZ:ℤ := .ofNat d
 let NZ:ℤ := .ofNat N
 let KZ:ℤ := .ofNat K
 let a:ℤ:=Int.mul e (.ofNat aAbs)
 let aSq:ℤ := .ofNat (Nat.mul aAbs aAbs)
 let a2:ℤ:=Int.ediv aSq QZ
 let a3:ℤ:=Int.ediv (Int.mul a2 a) QZ
 let a4:ℤ:=Int.ediv (Int.mul a2 a2) QZ
 let m10:=Int.ediv (Int.sub (Int.neg Q2) (Int.mul a QZ)) KZ
 let m20:=Int.ediv (Int.sub (Int.sub (Int.ediv (Int.mul NZ Q2) dZ) Q2) aSq) KZ
 let m11:=Int.ediv (Int.mul (Int.mul (Int.sub NZ (Int.mul 2 dZ)) a) QZ) (Int.mul dZ KZ)
 let m30:=Int.ediv (Int.sub (Int.neg Q2) (Int.mul a3 QZ)) KZ
 let m21:=Int.ediv (Int.sub (Int.neg aSq) (Int.mul a QZ)) KZ
 let dd2:=Int.mul dZ (Int.add dZ 2)
 let m40:=Int.ediv (Int.sub (Int.sub (Int.ediv (Int.mul (Int.mul 3 NZ) Q2) dd2) Q2) (Int.mul a4 QZ)) KZ
 let m31:=Int.ediv (Int.sub (Int.sub (Int.ediv (Int.mul (Int.mul (Int.mul 3 NZ) a) QZ) dd2) (Int.mul a QZ)) (Int.mul a3 QZ)) KZ
 let m22:=Int.ediv (Int.sub (Int.ediv (Int.mul NZ (Int.add Q2 (Int.mul 2 aSq))) dd2) (Int.mul 2 aSq)) KZ
 ⟨m10,m10,m20,m11,m20,m30,m21,m21,m30,m40,m31,m22,m31,m40,
  Int.ediv (Int.mul (Int.sub r e) Q2) KZ,Int.ediv (Int.mul (Int.sub t e) Q2) KZ⟩
lemma int_add_eq (a b:ℤ):Int.add a b=a+b:=rfl
lemma int_sub_eq (a b:ℤ):Int.sub a b=a - b:=rfl
lemma int_mul_eq (a b:ℤ):Int.mul a b=a*b:=rfl
lemma int_neg_eq (a:ℤ):Int.neg a = -a:=rfl
lemma mkMRe (d N K:ℕ) (r t:ℤ) {e:ℤ} (he:e = -1\/e=1) (aAbs:ℕ) :
   mkMR d N K r t e aAbs=mkMRow d N K r t e aAbs:=by
 have hsq:e*(aAbs:ℤ)*(e*(aAbs:ℤ))=((aAbs*aAbs:ℕ):ℤ):=by
   rcases he with rfl | rfl <;> push_cast <;> ring
 have hsq2 : -(e*(aAbs:ℤ))*(e*(aAbs:ℤ)) = -((aAbs*aAbs:ℕ):ℤ):=by
   rcases he with rfl | rfl <;> push_cast <;> ring
 have hsq3:2*(e*(aAbs:ℤ))*(e*(aAbs:ℤ))=2*((aAbs*aAbs:ℕ):ℤ):=by
   rcases he with rfl | rfl <;> push_cast <;> ring
 have hq2:((Q*Q:ℕ):ℤ)=(Q:ℤ)*(Q:ℤ):=by push_cast;ring
 unfold mkMR mkMRow mkMQ
 simp only [int_add_eq,int_sub_eq,int_mul_eq,int_neg_eq,Nat.mul_eq,Int.ofNat_eq_natCast,hsq,hsq2,hsq3,hq2]
def dMR (w:Vec16) (m:MRow):ℤ :=
 let s1:=Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul w.v0 m.m0)
   (Int.mul w.v1 m.m1)) (Int.mul w.v2 m.m2)) (Int.mul w.v3 m.m3)) (Int.mul w.v4 m.m4))
   (Int.mul w.v5 m.m5)) (Int.mul w.v6 m.m6)) (Int.mul w.v7 m.m7)
 Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add s1
   (Int.mul w.v8 m.m8)) (Int.mul w.v9 m.m9)) (Int.mul w.v10 m.m10)) (Int.mul w.v11 m.m11))
   (Int.mul w.v12 m.m12)) (Int.mul w.v13 m.m13)) (Int.mul w.v14 m.m14)) (Int.mul w.v15 m.m15)
lemma dMRe (w:Vec16) (m:MRow):dMR w m=dotMRow w m:=rfl
def eSWR (w:Vec16) (ev:W14):ℕ :=
 let s1:=Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w.v0.natAbs ev.w0)
   (Nat.mul w.v1.natAbs ev.w1)) (Nat.mul w.v2.natAbs ev.w2)) (Nat.mul w.v3.natAbs ev.w3))
   (Nat.mul w.v4.natAbs ev.w4)) (Nat.mul w.v5.natAbs ev.w5)) (Nat.mul w.v6.natAbs ev.w6))
   (Nat.mul w.v7.natAbs ev.w7)
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add s1
   (Nat.mul w.v8.natAbs ev.w8)) (Nat.mul w.v9.natAbs ev.w9)) (Nat.mul w.v10.natAbs ev.w10))
   (Nat.mul w.v11.natAbs ev.w11)) (Nat.mul w.v12.natAbs ev.w12)) (Nat.mul w.v13.natAbs ev.w13))
   w.v14.natAbs) w.v15.natAbs
lemma eSWRe (w:Vec16) (ev:W14):((eSWR w ev:ℕ):ℤ)=eSW w ev:=by
 unfold eSWR eSW
 simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Int.natCast_natAbs]
def spPosR (K:ℕ) (z:ℤ):ℕ:=match z with | .ofNat n=>Nat.mul K n | .negSucc _=>0
def spNegR (K:ℕ) (z:ℤ):ℕ:=match z with | .ofNat _=>0 | .negSucc n=>Nat.mul K (Nat.add n 1)
lemma spPosR_eq (K:ℕ) (z:ℤ):spPosR K z=spP K z:=by
 cases z with
 | ofNat n=>simp [spPosR,spP]
 | negSucc n =>
   have h:¬ (0:ℤ)<=Int.negSucc n:=by omega
   simp [spPosR,spP,h]
lemma spNegR_eq (K:ℕ) (z:ℤ):spNegR K z=spN K z:=by
 cases z with
 | ofNat n =>
   simp [spNegR,spN]
 | negSucc n =>
   have h:(Int.negSucc n:ℤ) < 0:=by omega
   simp [spNegR,spN,h]
def spWP (K:ℕ) (w:Vec16) (iNeg jNeg:Bool):W14 :=
 let flipI (z:ℤ):=match iNeg with | true=>Int.neg z | false=>z
 let flipJ (z:ℤ):=match jNeg with | true=>Int.neg z | false=>z
 let flipIJ (z:ℤ):=match Bool.xor iNeg jNeg with | true=>Int.neg z | false=>z
 ⟨spPosR K (flipI w.v0),spPosR K (flipJ w.v1),
  spPosR K w.v2,spPosR K (flipIJ w.v3),spPosR K w.v4,
  spPosR K (flipI w.v5),spPosR K (flipJ w.v6),spPosR K (flipI w.v7),spPosR K (flipJ w.v8),
  spPosR K w.v9,spPosR K (flipIJ w.v10),spPosR K w.v11,spPosR K (flipIJ w.v12),spPosR K w.v13⟩
def spWN (K:ℕ) (w:Vec16) (iNeg jNeg:Bool):W14 :=
 let flipI (z:ℤ):=match iNeg with | true=>Int.neg z | false=>z
 let flipJ (z:ℤ):=match jNeg with | true=>Int.neg z | false=>z
 let flipIJ (z:ℤ):=match Bool.xor iNeg jNeg with | true=>Int.neg z | false=>z
 ⟨spNegR K (flipI w.v0),spNegR K (flipJ w.v1),
  spNegR K w.v2,spNegR K (flipIJ w.v3),spNegR K w.v4,
  spNegR K (flipI w.v5),spNegR K (flipJ w.v6),spNegR K (flipI w.v7),spNegR K (flipJ w.v8),
  spNegR K w.v9,spNegR K (flipIJ w.v10),spNegR K w.v11,spNegR K (flipIJ w.v12),spNegR K w.v13⟩
lemma spWPe (K:ℕ) (w:Vec16) (iNeg jNeg:Bool) :
   spWP K w iNeg jNeg=sW14P K w (if iNeg then -1 else 1) (if jNeg then -1 else 1):=by
 cases iNeg <;> cases jNeg <;> unfold spWP sW14P <;> simp [spPosR_eq,int_neg_eq]
lemma spWNe (K:ℕ) (w:Vec16) (iNeg jNeg:Bool) :
   spWN K w iNeg jNeg=sW14N K w (if iNeg then -1 else 1) (if jNeg then -1 else 1):=by
 cases iNeg <;> cases jNeg <;> unfold spWN sW14N <;> simp [spNegR_eq,int_neg_eq]
def cBU (K M_half a0:ℕ) (eNeg iNeg jNeg:Bool) (h rhsBound:ℤ) (w:Vec16)
   (m0 m1:MRow) (a2 twoA:ℕ) (ev:W14) (gt:ℕ)
   (allI allJ2:List Bool) (powIExt powJ2:List Pow4):Bool :=
 let M:=Nat.mul 2 M_half
 let Q2:ℤ := .ofNat (Nat.mul Q Q)
 let errS:ℤ := .ofNat (eSWR w ev)
 let cTerm:ℤ:=match Bool.and iNeg jNeg with
   | true=>Int.mul (Int.mul (.ofNat WSc) h) Q2
   | false=>0
 let v14s:=match iNeg with | true=>Int.neg w.v14 | false=>w.v14
 let v15s:=match jNeg with | true=>Int.neg w.v15 | false=>w.v15
 let sgnTerm:ℤ:=Int.mul (Int.add v14s v15s) Q2
 let common:=Int.add (Int.sub cTerm sgnTerm) errS
 let base0:=Int.add common (dMR w m0)
 let base1:=Int.add common (dMR w m1)
 let KZ:ℤ := .ofNat K
 let l0:=Int.add (Int.sub (Int.mul KZ base0) rhsBound) 1
 let l1:=Int.add (Int.sub (Int.mul KZ base1) rhsBound) 1
 let cL0:=match l0 with | .ofNat n=>n | .negSucc _=>0
 let cR0:=match l0 with | .ofNat _=>0 | .negSucc n=>Nat.add n 1
 let cL1:=match l1 with | .ofNat n=>n | .negSucc _=>0
 let cR1:=match l1 with | .ofNat _=>0 | .negSucc n=>Nat.add n 1
 let kwPos:=spWP K w iNeg jNeg
 let kwNeg:=spWN K w iNeg jNeg
 let posP:=Bool.not (Bool.xor (Bool.xor eNeg iNeg) jNeg)
 let ctx:LoopCtx:=⟨posP,Nat.add (Nat.mul Q Q) gt,a2,twoA,cL0,cR0,cL1,cR1,kwPos,kwNeg⟩
 let sh:=Nat.sub (Nat.sub M a0) 1
 cLF ctx false allI (allJ2.drop sh) powIExt (powJ2.drop sh)
def cVU (K M_half a0:ℕ) (eNeg:Bool) (h rhsBound:ℤ) (w:Vec16)
   (m0 m1:MRow) (a2 twoA:ℕ) (et:ETb)
   (allNeg allPos allNeg2 allPos2:List Bool) (powNegExt powPosExt powNeg2 powPos2:List Pow4):Bool :=
 let e:ℤ:=match eNeg with | true => -1 | false=>1
 Bool.and (cBU K M_half a0 eNeg true true h rhsBound w m0 m1 a2 twoA (et.errOf e (-1) (-1)) (et.gtolOf e (-1) (-1)) allNeg allNeg2 powNegExt powNeg2)
 (Bool.and (cBU K M_half a0 eNeg true false h rhsBound w m0 m1 a2 twoA (et.errOf e (-1) 1) (et.gtolOf e (-1) 1) allNeg allPos2 powNegExt powPos2)
 (Bool.and (cBU K M_half a0 eNeg false true h rhsBound w m0 m1 a2 twoA (et.errOf e 1 (-1)) (et.gtolOf e 1 (-1)) allPos allNeg2 powPosExt powNeg2)
           (cBU K M_half a0 eNeg false false h rhsBound w m0 m1 a2 twoA (et.errOf e 1 1) (et.gtolOf e 1 1) allPos allPos2 powPosExt powPos2)))
def cECU (M_half a0:ℕ) (eNeg:Bool) (a2 twoA:ℕ) (et:ETb)
   (allNeg allPos allNeg2 allPos2:List Bool) (powNegExt powPosExt powNeg2 powPos2:List Pow4):Bool :=
 let M:=Nat.mul 2 M_half
 let e:ℤ:=match eNeg with | true => -1 | false=>1
 let sh:=Nat.sub (Nat.sub M a0) 1
 let chk:=fun (iNeg jNeg:Bool) (aI aJ2:List Bool) (pIExt pJ2:List Pow4) =>
   let i_s:ℤ:=match iNeg with | true => -1 | false=>1
   let j_s:ℤ:=match jNeg with | true => -1 | false=>1
   let posP:=Bool.not (Bool.xor (Bool.xor eNeg iNeg) jNeg)
   cEF posP (Nat.add (Nat.mul Q Q) (et.gtolOf e i_s j_s)) a2 twoA
     aI (aJ2.drop sh) pIExt (pJ2.drop sh)
 Bool.and (chk true true allNeg allNeg2 powNegExt powNeg2)
 (Bool.and (chk true false allNeg allPos2 powNegExt powPos2)
 (Bool.and (chk false true allPos allNeg2 powPosExt powNeg2)
           (chk false false allPos allPos2 powPosExt powPos2)))
def cOSU (d N K M_half:ℕ) (r t:ℤ) (et:ETb)
   (fNeg fPos:List ℕ) (powNegExt powPosExt powNeg2 powPos2:List Pow4)
   (allNeg allPos allNeg2 allPos2:List Bool) (certs:List Cert) (isNeg:Bool) (a0 ci:ℕ):Bool :=
 match Nat.ble (Nat.add a0 1) M_half with
 | false=>false
 | true =>
   let e:ℤ:=match isNeg with | true => -1 | false=>1
   let fE:=match isNeg with | true=>fNeg | false=>fPos
   let a0Abs:=fE.getD a0 0
   let a1Abs:=fE.getD (Nat.add a0 1) 0
   let aMid:=Nat.div (Nat.add a0Abs a1Abs) 2
   let a2:=Nat.mul aMid aMid
   let twoA:=Nat.mul 2 aMid
   match certs.getD ci Cert.empty with
   | Cert.empty=>cECU M_half a0 isNeg a2 twoA et allNeg allPos allNeg2 allPos2 powNegExt powPosExt powNeg2 powPos2
   | Cert.infeas w =>
     let m0:=mkMR d N K r t e a0Abs
     let m1:=mkMR d N K r t e a1Abs
     cVU K M_half a0 isNeg 0 0 w m0 m1 a2 twoA et allNeg allPos allNeg2 allPos2 powNegExt powPosExt powNeg2 powPos2
   | Cert.int wp wn kp kn =>
     let m0:=mkMR d N K r t e a0Abs
     let m1:=mkMR d N K r t e a1Abs
     let Q2:ℤ := .ofNat (Nat.mul Q Q)
     let WS:ℤ := .ofNat WSc
     Bool.and (intLt0 (Int.add kp kn))
     (Bool.and (cVU K M_half a0 isNeg 1 (Int.mul (Int.mul (Int.add kp 1) WS) Q2) wp m0 m1 a2 twoA et allNeg allPos allNeg2 allPos2 powNegExt powPosExt powNeg2 powPos2)
               (cVU K M_half a0 isNeg (-1) (Int.mul (Int.mul (Int.add kn 1) WS) Q2) wn m0 m1 a2 twoA et allNeg allPos allNeg2 allPos2 powNegExt powPosExt powNeg2 powPos2))
def csf (d N K M_half:ℕ) (r t:ℤ) (et:ETb)
   (fNeg fPos:List ℕ) (certs:List Cert) (allSteps:List (Bool × ℕ × ℕ)) (lo hi:ℕ):Bool :=
 let powNeg:=mkFP4 M_half fNeg
 let powPos:=mkFP4 M_half fPos
 let powNegExt:=powNeg ++ powNeg.take 1
 let powPosExt:=powPos ++ powPos.take 1
 let powNeg2:=powNeg ++ powNeg ++ powNeg.take 2
 let powPos2:=powPos ++ powPos ++ powPos.take 2
 let allTrue:=List.replicate (Nat.mul 2 M_half) true
 let allTrue2:=allTrue ++ allTrue
 ((allSteps.drop lo).take (Nat.sub hi lo)).all fun s =>
   cOSU d N K M_half r t et fNeg fPos powNegExt powPosExt powNeg2 powPos2 allTrue allTrue allTrue2 allTrue2 certs s.1 s.2.1 s.2.2
def rST (d N K M_half:ℕ) (r:ℤ) (et:ETb)
   (fNeg fPos:List ℕ) (powNegExt powPosExt powNeg2 powPos2:List Pow4) (certs:List Cert) :
   MT->MT->List (Bool × ℕ × ℕ)->Bool
 | _,_,[]=>true
 | tN,tP,(isNeg,a0,ci) :: rest =>
   let aN:=tN.toFullSymm M_half
   let aP:=tP.toFullSymm M_half
   let aN2:=aN ++ aN
   let aP2:=aP ++ aP
   match cOSU d N K M_half r r et fNeg fPos powNegExt powPosExt powNeg2 powPos2 aN aP aN2 aP2 certs isNeg a0 ci with
   | false=>false
   | true =>
     match isNeg with
     | true=>rST d N K M_half r et fNeg fPos powNegExt powPosExt powNeg2 powPos2 certs (tN.kill 8 a0) tP rest
     | false=>rST d N K M_half r et fNeg fPos powNegExt powPosExt powNeg2 powPos2 certs tN (tP.kill 8 a0) rest
def rCU (d N K M_half:ℕ) (r:ℤ) (et:ETb)
   (fNeg fPos:List ℕ) (certs:List Cert) (allSteps:List (Bool × ℕ × ℕ)) (lo hi:ℕ):Bool :=
 let powNeg:=mkFP4 M_half fNeg
 let powPos:=mkFP4 M_half fPos
 let powNegExt:=powNeg ++ powNeg.take 1
 let powPosExt:=powPos ++ powPos.take 1
 let powNeg2:=powNeg ++ powNeg ++ powNeg.take 2
 let powPos2:=powPos ++ powPos ++ powPos.take 2
 let fullT:=MT.full 8
 let (tN0,tP0):=akT (allSteps.take lo) fullT fullT
 rST d N K M_half r et fNeg fPos powNegExt powPosExt powNeg2 powPos2 certs tN0 tP0
   ((allSteps.drop lo).take (Nat.sub hi lo))
def cFET (M_half:ℕ) (allSteps:List (Bool × ℕ × ℕ)):Bool :=
 let fullT:=MT.full 8
 let (tN,tP):=akT allSteps fullT fullT
 (tN.toFullSymm M_half).all (fun b => !b)&&(tP.toFullSymm M_half).all (fun b => !b)
def c1EQ (M_half uNegN uPosN vN:ℕ) (eN eP:List ℕ):Bool :=
 let δ : ℚ:=31416/(10000*(M_half:ℚ))
 let uNeg:ℚ:=(uNegN:ℚ)/1000
 let uPos:ℚ:=(uPosN:ℚ)/1000
 let v:ℚ:=(vN:ℚ)/1000
 decide (eN.length=4/\eP.length=4 /\
   (∀ i:Fin 4,((δ ^ 2/8)*TpQ (i.val+1) uNeg v+10/(Q:ℚ))*(Q:ℚ)<=(eN.getD i.val 0:ℚ)) /\
   (∀ i:Fin 4,((δ ^ 2/8)*TpQ (i.val+1) uPos v+10/(Q:ℚ))*(Q:ℚ)<=(eP.getD i.val 0:ℚ)))
def c1BA (c0 c1 c2 c3 c4 cs e errTot:ℤ) :
   List Bool->List ℕ->Bool
 | [],_=>true
 | act :: acts,f0 :: f1 :: fs =>
   let ok:=if !act then true else
     let chk:=fun x1 =>
       let p:=mkP4 x1
       let val:ℤ:=c0*(Q:ℤ)+c1*(e*(p.x1:ℤ))+c2*(p.x2:ℤ) +
         c3*(e*(p.x3:ℤ))+c4*(p.x4:ℤ)+cs*(e*(Q:ℤ))
       decide (errTot<=val)
     chk f0&&chk f1
   if ok then c1BA c0 c1 c2 c3 c4 cs e errTot acts (f1 :: fs)
   else false
 | _,_=>false
def c1K (d N M_half:ℕ) (r:ℤ) (fNeg fPos:List ℕ)
   (allNegHalf allPosHalf:List Bool) (c:List ℤ) (eN eP:List ℕ):Bool :=
 let c0:=c.getD 0 0;let c1:=c.getD 1 0;let c2:=c.getD 2 0
 let c3:=c.getD 3 0;let c4:=c.getD 4 0;let cs:=c.getD 5 0
 let dZ:ℤ:=d;let NZ:ℤ:=N
 let rhsNum:ℤ:=(c0*(NZ - 1) - c1 - c3+cs*r)*dZ*(dZ+2) +
   c2*(NZ - dZ)*(dZ+2)+c4*(3*NZ - dZ*(dZ+2))
 let errN:ℤ := |c1| * (eN.getD 0 0:ℤ) + |c2| * (eN.getD 1 0:ℤ) +
   |c3| * (eN.getD 2 0:ℤ) + |c4| * (eN.getD 3 0:ℤ)
 let errP:ℤ := |c1| * (eP.getD 0 0:ℤ) + |c2| * (eP.getD 1 0:ℤ) +
   |c3| * (eP.getD 2 0:ℤ) + |c4| * (eP.getD 3 0:ℤ)
 decide (rhsNum < 0/\allNegHalf.length=M_half/\allPosHalf.length=M_half) &&
 c1BA c0 c1 c2 c3 c4 cs (-1) errN allNegHalf fNeg &&
 c1BA c0 c1 c2 c3 c4 cs 1 errP allPosHalf fPos
def cF1T (d N M_half:ℕ) (r:ℤ) (fNeg fPos:List ℕ)
   (allSteps:List (Bool × ℕ × ℕ)) (c:List ℤ) (eN eP:List ℕ):Bool :=
 let fullT:=MT.full 8
 let (tN,tP):=akT allSteps fullT fullT
 c1K d N M_half r fNeg fPos ((tN.toListAux []).take M_half) ((tP.toListAux []).take M_half) c eN eP
structure DDt (α : Type) [DecidableEq α] (d N K:ℕ) where
 X:Finset α
 hN:N=d*(d+3)/2+2
 hK:K=N - 2
 hcard:X.card=N
 aFun : α -> α -> O
 sgn : α -> α -> ℤ
 θ : α -> O
 ha_symm:∀ x y,aFun x y=aFun y x
 hsgn_symm:∀ x y,sgn x y=sgn y x
 hsgn_pm:∀ x ∈ X,∀ y ∈ X,sgn x y = -1\/sgn x y=1
 ha_eq:∀ x ∈ X,∀ y ∈ X,y≠x->aFun x y=fFun d (sgn x y:O) (θ y - θ x)
 hgram:∀ x ∈ X,∀ y ∈ X,∀ z ∈ X,
   0<=1 - aFun x y^2 - aFun x z^2 - aFun y z^2+2*aFun x y*aFun x z*aFun y z
 hmom2:∀ x ∈ X,∀ y ∈ X,y≠x->∀ k:Fin 14,
   ∑ z ∈ (X.erase x).erase y,mVl k (aFun x z) (aFun y z)=(K:O)*mVal d N K k (aFun x y)
 hmom1:∀ x ∈ X,
   (∑ z ∈ X.erase x,aFun x z = -1) /\
   (∑ z ∈ X.erase x,aFun x z^2=(N:O)/(d:O) - 1) /\
   (∑ z ∈ X.erase x,aFun x z^3 = -1) /\
   (∑ z ∈ X.erase x,aFun x z^4=3*((N:O)/((d:O)*((d:O)+2))) - 1)
def rSm {α : Type} [DecidableEq α] {d N K:ℕ} (D:DDt α d N K) (x : α):ℤ :=
 ∑ z ∈ D.X.erase x,D.sgn x z
def DDt.negAngles {α : Type} [DecidableEq α] {d N K:ℕ} (D:DDt α d N K) :
   DDt α d N K where
 X:=D.X
 hN:=D.hN
 hK:=D.hK
 hcard:=D.hcard
 aFun:=D.aFun
 sgn:=D.sgn
 θ := fun x => -D.θ x
 ha_symm:=D.ha_symm
 hsgn_symm:=D.hsgn_symm
 hsgn_pm:=D.hsgn_pm
 ha_eq:=fun x hx y hy hne=>by
   rw [D.ha_eq x hx y hy hne]
   unfold fFun
   rw [show -D.θ y - -D.θ x = -(D.θ y - D.θ x) by ring,Real.cos_neg]
 hgram:=D.hgram
 hmom2:=D.hmom2
 hmom1:=D.hmom1
def VFT (d M_half:ℕ) (fNeg fPos:List ℕ):Prop :=
 fNeg.length=M_half+1/\fPos.length=M_half+1 /\
 (∀ k,k<=M_half->∀ (hn:k < fNeg.length) (hp:k < fPos.length),
   |fFun d (-1) ((k:O)*delta M_half) - (-(fNeg[k]'hn:O)/(Q:O))| <= 1/(Q:O) /\
   |fFun d 1 ((k:O)*delta M_half) - ((fPos[k]'hp:O)/(Q:O))| <= 1/(Q:O) /\
   (fNeg[k]'hn:O)<=(Q:O)/\(fPos[k]'hp:O)<=(Q:O))
lemma vFTc {d M_half:ℕ} (hd:4<=d) (_B:DBd d)
   {c1Lo c1Hi s1Lo s1Hi:ℤ}
   (hc1:(c1Lo:O)/(Qc:O)<=Real.cos (delta M_half) /\
          Real.cos (delta M_half)<=(c1Hi:O)/(Qc:O))
   (hs1:(s1Lo:O)/(Qc:O)<=Real.sin (delta M_half) /\
          Real.sin (delta M_half)<=(s1Hi:O)/(Qc:O))
   {fNeg fPos:List ℕ} (hln:fNeg.length=M_half+1) (hlp:fPos.length=M_half+1)
   (hmaxN:fNeg.all (fun x=>decide (x<=Q))=true)
   (hmaxP:fPos.all (fun x=>decide (x<=Q))=true)
   (hok:checkFTbl d c1Lo c1Hi s1Lo s1Hi fNeg fPos=true) :
   VFT d M_half fNeg fPos:=by
 refine ⟨hln,hlp,fun k hk hn hp => ?_⟩
 have hg:=checkFTblAux_get hd hc1 hs1 0 fNeg fPos hok k (by omega) (by omega)
 simp only [Nat.zero_add] at hg
 have hn_le:fNeg[k]'hn<=Q:=by
   have hmem:fNeg[k]'hn ∈ fNeg:=List.getElem_mem _
   exact decide_eq_true_eq.mp (List.all_eq_true.mp hmaxN _ hmem)
 have hp_le:fPos[k]'hp<=Q:=by
   have hmem:fPos[k]'hp ∈ fPos:=List.getElem_mem _
   exact decide_eq_true_eq.mp (List.all_eq_true.mp hmaxP _ hmem)
 exact ⟨hg.1,hg.2,by exact_mod_cast hn_le,by exact_mod_cast hp_le⟩
lemma vFTf {d M_half:ℕ} (_hd:4<=d) (hM:0 < M_half)
   {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {e:ℤ} (he:e = -1\/e=1) (k:ℕ) :
   let pows:=if e = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
   let p:=pows[k % (2*M_half)]'(by
     have hm:k % (2*M_half) < 2*M_half:=Nat.mod_lt _ (by omega)
     dsimp only [pows]
     split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> exact hm)
   |fFun d (e:O) ((k:O)*delta M_half) - (e:O)*(p.x1:O)/(Q:O)| <= 1/(Q:O) /\
   (p.x1:O)<=(Q:O)/\p=mkP4 p.x1:=by
 set M:=2*M_half
 have hM2:0 < M:=by omega
 set r:=k % M
 have hr:r < M:=Nat.mod_lt k hM2
 have hper:fFun d (e:O) ((k:O)*delta M_half)=fFun d (e:O) ((r:O)*delta M_half):=by
   have hdiv:k=r+M*(k/M):=(Nat.mod_add_div k M).symm
   have heq:(k:O)*delta M_half - 2*Real.pi*((k/M:ℕ):O)=(r:O)*delta M_half:=by
     have h2:=tpMd hM
     have hdivR:(k:O)=(r:O)+(M:O)*((k/M:ℕ):O):=by exact_mod_cast hdiv
     rw [hdivR,h2];dsimp only [M];push_cast;ring
   rw [<- fFper (e:O) ((k:O)*delta M_half) ((k/M:ℕ):ℤ),Int.cast_natCast,heq]
 set s:=if r<=M_half then r else M - r
 have hs:s<=M_half:=by dsimp only [s];split_ifs <;> omega
 have hsym:fFun d (e:O) ((r:O)*delta M_half)=fFun d (e:O) ((s:O)*delta M_half):=by
   dsimp only [s];split_ifs with h1
   . rfl
   . exact (fFun_symm hM (le_of_lt hr) (e:O)).symm
 rw [hper,hsym]
 rcases he with rfl | rfl
 . simp only [↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul]
   rw [mkFullPow4_getElem hft.1 hr]
   have hg:=hft.2.2 s hs (by rw [hft.1];omega) (by rw [hft.2.1];omega)
   refine ⟨?_,hg.2.2.1,rfl⟩
   simpa [mkP4,neg_div] using hg.1
 . have hne:¬ (1:ℤ) = -1:=by decide
   simp only [hne,↓reduceIte,Int.cast_one,one_mul]
   rw [mkFullPow4_getElem hft.2.1 hr]
   have hg:=hft.2.2 s hs (by rw [hft.1];omega) (by rw [hft.2.1];omega)
   exact ⟨by simpa [mkP4] using hg.2.1,hg.2.2.2,rfl⟩
def VAll {α : Type} [DecidableEq α] {d N K:ℕ} (D:DDt α d N K)
   (M_half:ℕ) (allNeg allPos:List Bool):Prop :=
 allNeg.length=2*M_half/\allPos.length=2*M_half /\
 ∀ x ∈ D.X,∀ y ∈ D.X,y≠x->∀ k,k < 2*M_half ->
   ∀ (hn:k < allNeg.length) (hp:k < allPos.length),
   iCl M_half k (D.θ y - D.θ x) ->
   (if D.sgn x y = -1 then allNeg[k]'hn else allPos[k]'hp)=true
lemma validAllowed_allTrue {α : Type} [DecidableEq α] {d N K:ℕ} (D:DDt α d N K)
   (M_half:ℕ) :
   VAll D M_half (List.replicate (2*M_half) true) (List.replicate (2*M_half) true):=by
 refine ⟨List.length_replicate,List.length_replicate,fun _ _ _ _ _ k hk hn hp _ => ?_⟩
 split_ifs <;> simp
lemma cI2R {d N K:ℕ} (hd:4<=d) (hN:N=d*(d+3)/2+2) (hK:K=N - 2)
   (_B:DBd d) {e i_s j_s h:ℤ} (he:e = -1\/e=1) (hi:i_s = -1\/i_s=1) (hj:j_s = -1\/j_s=1)
   (r t rhsBound:ℤ) (w:Vec16) (ev:W14)
   {aReal xReal yReal:O} {aAbs x1 y1:ℕ}
   (ha_le : |aReal| <= 1) (ha_sgn:aReal=(e:O) * |aReal|)
   (ha_err : |aReal - (e:O)*(aAbs:O)/(Q:O)| <= 1/(Q:O)) (ha_q:(aAbs:O)<=(Q:O))
   (hx_le : |xReal| <= 1) (hx_sgn:xReal=(i_s:O) * |xReal|)
   (hx_err : |xReal - (i_s:O)*(x1:O)/(Q:O)| <= 1/(Q:O)) (hx_q:(x1:O)<=(Q:O))
   (hy_le : |yReal| <= 1) (hy_sgn:yReal=(j_s:O) * |yReal|)
   (hy_err : |yReal - (j_s:O)*(y1:O)/(Q:O)| <= 1/(Q:O)) (hy_q:(y1:O)<=(Q:O))
   (_herr_le:∀ k:Fin 14,20/(Q:O)<=(ev.get k:O)/((Q:O)^2))
   (hcheck :
     let Q2:ℤ:=(Q:ℤ)*(Q:ℤ)
     let cTerm:ℤ:=if i_s = -1/\j_s = -1 then (WSc:ℤ)*h*Q2 else 0
     let sgnTerm:ℤ:=(w.v14*i_s+w.v15*j_s)*Q2
     let base:=cTerm - sgnTerm+dotMRow w (mkMRow d N K r t e aAbs)+eSW w ev
     let l:=(K:ℤ)*base - rhsBound+1
     let cL:=if 0<=l then l.toNat else 0
     let cR:=if l < 0 then (-l).toNat else 0
     cL+dot14 (sW14N K w i_s j_s) (mkP4 x1) (mkP4 y1) <=
       cR+dot14 (sW14P K w i_s j_s) (mkP4 x1) (mkP4 y1)) :
   (if i_s = -1/\j_s = -1 then (WSc:O)*(h:O) else 0) +
     (∑ k:Fin 14,(w.get14 k:O)*(mVal d N K k aReal - mVl k xReal yReal)) +
     (w.v14:O)*(((r - e:ℤ):O)/(K:O) - (i_s:O)) +
     (w.v15:O)*(((t - e:ℤ):O)/(K:O) - (j_s:O)) +
     (∑ k:Fin 14,|(w.get14 k:O)| * ((ev.get k:O)/((Q:O)^2) - 20/(Q:O))) <
     (rhsBound:O)/((K:O)*(Q:O)^2):=by
 dsimp only at hcheck
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hQ2:(0:O) < (Q:O)^2:=sq_pos_of_pos hQ
 have h28:28<=d*(d+3):=by nlinarith
 have hK_ge:14<=K:=by omega
 have hK_pos:(0:O) < K:=by positivity
 set Q2Z:ℤ:=(Q:ℤ)*(Q:ℤ)
 set cTerm:ℤ:=if i_s = -1/\j_s = -1 then (WSc:ℤ)*h*Q2Z else 0
 set sgnTerm:ℤ:=(w.v14*i_s+w.v15*j_s)*Q2Z
 set m:=mkMRow d N K r t e aAbs
 set base:ℤ:=cTerm - sgnTerm+dotMRow w m+eSW w ev
 set l:ℤ:=(K:ℤ)*base - rhsBound+1
 have hcheckR:(l:O)<=(dot14 (sW14P K w i_s j_s) (mkP4 x1) (mkP4 y1):O) -
     (dot14 (sW14N K w i_s j_s) (mkP4 x1) (mkP4 y1):O):=by
   have hcR:((if 0<=l then l.toNat else 0:ℕ):O) +
       (dot14 (sW14N K w i_s j_s) (mkP4 x1) (mkP4 y1):O) <=
       ((if l < 0 then (-l).toNat else 0:ℕ):O) +
       (dot14 (sW14P K w i_s j_s) (mkP4 x1) (mkP4 y1):O):=by exact_mod_cast hcheck
   have hl_eq:((if 0<=l then l.toNat else 0:ℕ):O) - ((if l < 0 then (-l).toNat else 0:ℕ):O)=(l:O):=by
     have:=splitPos_sub_splitNeg 1 l
     unfold spP spN at this
     simpa only [one_mul,Nat.cast_one] using this
   linarith only [hcR,hl_eq]
 have hdot_eq:(dot14 (sW14P K w i_s j_s) (mkP4 x1) (mkP4 y1):O) -
     (dot14 (sW14N K w i_s j_s) (mkP4 x1) (mkP4 y1):O) =
     (K:O)*∑ k:Fin 14,(w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
       (mQ2 k (mkP4 x1) (mkP4 y1):O)):=by
   rw [dot14_eq_sum,dot14_eq_sum,<- Finset.sum_sub_distrib,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _ => ?_
   have hsp:=splitW14_sub (K:=K) w hi hj k
   calc (((sW14P K w i_s j_s).get k:ℕ):O)*(mQ2 k (mkP4 x1) (mkP4 y1):O) -
         (((sW14N K w i_s j_s).get k:ℕ):O)*(mQ2 k (mkP4 x1) (mkP4 y1):O)
       = ((((sW14P K w i_s j_s).get k:ℕ):O) - (((sW14N K w i_s j_s).get k:ℕ):O)) *
         (mQ2 k (mkP4 x1) (mkP4 y1):O):=by ring
     _=(K:O)*((w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
         (mQ2 k (mkP4 x1) (mkP4 y1):O))):=by rw [hsp];ring
 have hbase_lt:(base:O)/(Q:O)^2 -
     ∑ k:Fin 14,(w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
       ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)) <
     (rhsBound:O)/((K:O)*(Q:O)^2):=by
   have h1:(K:O)*(base:O) - (rhsBound:O)+1 <=
       (K:O)*∑ k:Fin 14,(w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
         (mQ2 k (mkP4 x1) (mkP4 y1):O)):=by
     have hlR:(l:O)=(K:O)*(base:O) - (rhsBound:O)+1:=by dsimp only [l];push_cast;ring
     linarith only [hcheckR,hdot_eq,hlR]
   have h2:(K:O)*(base:O) -
       (K:O)*∑ k:Fin 14,(w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
         (mQ2 k (mkP4 x1) (mkP4 y1):O)) < (rhsBound:O):=by linarith only [h1]
   have hKQ2:0 < (K:O)*(Q:O)^2:=mul_pos hK_pos hQ2
   have h3:=div_lt_div_of_pos_right h2 hKQ2
   have hLHS:((K:O)*(base:O) - (K:O)*∑ k:Fin 14,(w.get14 k:O) *
       ((i_s:O)^mPm k*(j_s:O)^mQm k*(mQ2 k (mkP4 x1) (mkP4 y1):O))) /
       ((K:O)*(Q:O)^2) =
       (base:O)/(Q:O)^2 - ∑ k:Fin 14,(w.get14 k:O) *
         ((i_s:O)^mPm k*(j_s:O)^mQm k*((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)):=by
     rw [sub_div,mul_div_mul_left _ _ hK_pos.ne',mul_div_mul_left _ _ hK_pos.ne',Finset.sum_div]
     congr 1;refine Finset.sum_congr rfl fun k _=>by ring
   rwa [hLHS] at h3
 have hdotM:(dotMRow w m:O)/(Q:O)^2 =
     (∑ k:Fin 14,(w.get14 k:O)*((m.get14 k:O)/(Q:O)^2)) +
     (w.v14:O)*((m.m14:O)/(Q:O)^2)+(w.v15:O)*((m.m15:O)/(Q:O)^2):=by
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,dotMRow,Vec16.get14,MRow.get14]
   push_cast;ring
 have herrS:(eSW w ev:O)/(Q:O)^2 =
     (∑ k:Fin 14,|(w.get14 k:O)| * ((ev.get k:O)/(Q:O)^2)) +
     |(w.v14:O)| / (Q:O)^2 + |(w.v15:O)| / (Q:O)^2:=by
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,eSW,Vec16.get14,W14.get]
   push_cast;ring
 have hcT:(cTerm:O)/(Q:O)^2=if i_s = -1/\j_s = -1 then (WSc:O)*(h:O) else 0:=by
   dsimp only [cTerm,Q2Z];split_ifs <;> [ (push_cast;field_simp);simp ]
 have hsT:(sgnTerm:O)/(Q:O)^2=(w.v14:O)*(i_s:O)+(w.v15:O)*(j_s:O):=by
   dsimp only [sgnTerm,Q2Z];push_cast;field_simp
 obtain ⟨hm14,hm_r,hm_t⟩:=mRow_err hd hN hK r t he ha_le ha_sgn ha_err ha_q
 have hx_abs_err : |(|xReal| - (x1:O)/(Q:O))| <= 1/(Q:O):=by
   have hi_abs : |(i_s:O)| = 1:=by rcases hi with rfl | rfl <;> norm_num
   have heq:xReal - (i_s:O)*(x1:O)/(Q:O)=(i_s:O)*(|xReal| - (x1:O)/(Q:O)):=by
     conv_lhs=>rw [hx_sgn]
     ring
   rw [heq,abs_mul,hi_abs,one_mul] at hx_err;exact hx_err
 have hy_abs_err : |(|yReal| - (y1:O)/(Q:O))| <= 1/(Q:O):=by
   have hj_abs : |(j_s:O)| = 1:=by rcases hj with rfl | rfl <;> norm_num
   have heq:yReal - (j_s:O)*(y1:O)/(Q:O)=(j_s:O)*(|yReal| - (y1:O)/(Q:O)):=by
     conv_lhs=>rw [hy_sgn]
     ring
   rw [heq,abs_mul,hj_abs,one_mul] at hy_err;exact hy_err
 have hterm_le:∀ k:Fin 14,
     (w.get14 k:O)*(mVal d N K k aReal - mVl k xReal yReal) <=
     (w.get14 k:O)*((m.get14 k:O)/(Q:O)^2 -
       (i_s:O)^mPm k*(j_s:O)^mQm k*((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)) +
     |(w.get14 k:O)| * (20/(Q:O)):=by
   intro k
   have hmq:=monomQ2_err (abs_nonneg xReal) hx_le (abs_nonneg yReal) hy_le hx_abs_err hx_q hy_abs_err hy_q k
   have hmsgn:mVl k xReal yReal=(i_s:O)^mPm k*(j_s:O)^mQm k*mVl k |xReal| |yReal| := by
     unfold mVl;conv_lhs=>rw [hx_sgn,hy_sgn]
     rw [mul_pow,mul_pow];ring
   have hsgn_abs : |(i_s:O)^mPm k*(j_s:O)^mQm k| = 1:=by
     rw [abs_mul,abs_pow,abs_pow]
     rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
   have hmon_diff : |mVl k xReal yReal - (i_s:O)^mPm k*(j_s:O)^mQm k *
       ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)| <= 7/(Q:O):=by
     rw [hmsgn,<- mul_sub,abs_mul,hsgn_abs,one_mul];exact hmq
   have hdiff : |(mVal d N K k aReal - mVl k xReal yReal) -
       ((m.get14 k:O)/(Q:O)^2 - (i_s:O)^mPm k*(j_s:O)^mQm k *
         ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2))| <= 20/(Q:O):=by
     have hsp:(mVal d N K k aReal - mVl k xReal yReal) -
         ((m.get14 k:O)/(Q:O)^2 - (i_s:O)^mPm k*(j_s:O)^mQm k *
           ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)) =
         (mVal d N K k aReal - (m.get14 k:O)/(Q:O)^2) -
         (mVl k xReal yReal - (i_s:O)^mPm k*(j_s:O)^mQm k *
           ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)):=by ring
     rw [hsp]
     exact le_trans (abs_sub _ _) (by linarith only [hm14 k,hmon_diff,show (13:O)/(Q:O)+7/(Q:O)=20/(Q:O) by ring])
   have hprod:(w.get14 k:O)*((mVal d N K k aReal - mVl k xReal yReal) -
       ((m.get14 k:O)/(Q:O)^2 - (i_s:O)^mPm k*(j_s:O)^mQm k *
         ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2))) <= |(w.get14 k:O)| * (20/(Q:O)) :=
     le_trans (le_abs_self _) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
   linarith only [hprod]
 have hsum14:=Finset.sum_le_sum fun k (_:k ∈ Finset.univ)=>hterm_le k
 have h14_err:(w.v14:O)*(((r - e:ℤ):O)/(K:O) - (m.m14:O)/(Q:O)^2) <=
     |(w.v14:O)| / (Q:O)^2:=by
   have h1:(w.v14:O)*(((r - e:ℤ):O)/(K:O) - (m.m14:O)/(Q:O)^2) <=
       |(w.v14:O)| * |(((r - e:ℤ):O)/(K:O) - (m.m14:O)/(Q:O)^2)| := by
     rw [<- abs_mul];exact le_abs_self _
   have h2:=mul_le_mul_of_nonneg_left hm_r (abs_nonneg (w.v14:O))
   rw [mul_one_div] at h2;exact le_trans h1 h2
 have h15_err:(w.v15:O)*(((t - e:ℤ):O)/(K:O) - (m.m15:O)/(Q:O)^2) <=
     |(w.v15:O)| / (Q:O)^2:=by
   have h1:(w.v15:O)*(((t - e:ℤ):O)/(K:O) - (m.m15:O)/(Q:O)^2) <=
       |(w.v15:O)| * |(((t - e:ℤ):O)/(K:O) - (m.m15:O)/(Q:O)^2)| := by
     rw [<- abs_mul];exact le_abs_self _
   have h2:=mul_le_mul_of_nonneg_left hm_t (abs_nonneg (w.v15:O))
   rw [mul_one_div] at h2;exact le_trans h1 h2
 have hbase_exp:(base:O)/(Q:O)^2 =
     (cTerm:O)/(Q:O)^2 - (sgnTerm:O)/(Q:O)^2 +
     (dotMRow w m:O)/(Q:O)^2+(eSW w ev:O)/(Q:O)^2:=by
   dsimp only [base];push_cast;ring
 have hsum_split :
     (∑ k:Fin 14,((w.get14 k:O)*((m.get14 k:O)/(Q:O)^2 -
       (i_s:O)^mPm k*(j_s:O)^mQm k*((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2)) +
       |(w.get14 k:O)| * (20/(Q:O)))) +
     (∑ k:Fin 14,|(w.get14 k:O)| * ((ev.get k:O)/(Q:O)^2 - 20/(Q:O))) =
     (∑ k:Fin 14,(w.get14 k:O)*((m.get14 k:O)/(Q:O)^2)) -
     (∑ k:Fin 14,(w.get14 k:O)*((i_s:O)^mPm k*(j_s:O)^mQm k *
       ((mQ2 k (mkP4 x1) (mkP4 y1):O)/(Q:O)^2))) +
     (∑ k:Fin 14,|(w.get14 k:O)| * ((ev.get k:O)/(Q:O)^2)):=by
   rw [<- Finset.sum_add_distrib,<- Finset.sum_sub_distrib,<- Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun k _=>by ring
 linarith only [hbase_lt,hbase_exp,hdotM,herrS,hcT,hsT,hsum14,h14_err,h15_err,hsum_split]
lemma d2Sum_nonneg {d N K:ℕ} (B:DBd d) (e i_s j_s:ℤ) (k:Fin 14) :
   0<=d2mB d N K k (B.uOf e) B.v +
     d2aB k (B.uOf i_s) (B.uOf j_s) B.v+d2bB k (B.uOf i_s) (B.uOf j_s) B.v:=by
 have huE:=B.uOf_nn e;have huI:=B.uOf_nn i_s;have huJ:=B.uOf_nn j_s;have hv:=B.hv_nn
 have:=Tp_nonneg (mPm k) huE hv;have:=Tp_nonneg (mQm k) huE hv
 have:=Tp_nonneg (mPm k) huI hv;have:=Tp_nonneg (mQm k) huJ hv
 have:=D1p_nonneg (mPm k) huI hv;have:=D1p_nonneg (mQm k) huJ hv
 have hmu:0<=muD2Bound d k (B.uOf e) B.v:=by
   fin_cases k <;> simp [muD2Bound] <;> positivity
 unfold d2mB d2aB d2bB;positivity
lemma bool_posP_eq (eNeg iNeg jNeg:Bool) :
   Bool.not (Bool.xor (Bool.xor eNeg iNeg) jNeg) =
     decide ((0:ℤ) < (if eNeg then -1 else 1)*(if iNeg then -1 else 1)*(if jNeg then -1 else 1)):=by
 cases eNeg <;> cases iNeg <;> cases jNeg <;> decide
lemma cell_active_of_design {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {allNeg allPos:List Bool} (hall:VAll D M_half allNeg allPos)
   {x y z : α} (hx:x ∈ D.X) (hy:y ∈ D.X) (hz:z ∈ (D.X.erase x).erase y) (hne:y≠x)
   {a0:ℕ} (ha0:a0 < M_half) {e:ℤ} (hse:D.sgn x y=e)
   (hcellA:iCl M_half a0 (D.θ y - D.θ x)) {b:ℕ} (hb:b < 2*M_half)
   (hcellB:iCl M_half b (D.θ z - D.θ x)) :
   let M:=2*M_half
   let sh:=M - a0 - 1
   let i_s:=D.sgn x z
   let j_s:=D.sgn y z
   let fE:=if e = -1 then fNeg else fPos
   let aMid:=(fE.getD a0 0+fE.getD (a0+1) 0)/2
   let allI:=if i_s = -1 then allNeg else allPos
   let allJ:=if j_s = -1 then allNeg else allPos
   let powI:=if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
   let powJ:=if j_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
   (allI[b]'(by dsimp only [allI];split_ifs <;> [rw [hall.1];rw [hall.2.1]] <;> exact hb) &&
     (((allJ ++ allJ).drop sh)[b+1]'(by simp;dsimp only [allJ,sh,M];split_ifs <;> [rw [hall.1];rw [hall.2.1]] <;> omega) ||
      ((allJ ++ allJ).drop sh)[b]'(by simp;dsimp only [allJ,sh,M];split_ifs <;> [rw [hall.1];rw [hall.2.1]] <;> omega)) &&
     gAN (decide (0 < e*i_s*j_s)) (Q*Q+et.gtolOf e i_s j_s)
       (aMid*aMid) (2*aMid)
       ((((powI ++ powI.take 1)[b]'(by simp;dsimp only [powI];split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> omega)).x1 +
         ((powI ++ powI.take 1)[b+1]'(by simp;dsimp only [powI];split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> omega)).x1)/2)
       (((powJ ++ powJ ++ powJ.take 2).drop sh)[b+1]'(by simp;dsimp only [powJ,sh,M];split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> omega)).x1)=true:=by
 dsimp only
 have hzX:z ∈ D.X:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
 have hzx:z≠x:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
 have hzy:z≠y:=Finset.ne_of_mem_erase hz
 set i_s:=D.sgn x z;set j_s:=D.sgn y z
 have he:e = -1\/e=1:=hse ▸ D.hsgn_pm x hx y hy
 have hi:i_s = -1\/i_s=1:=D.hsgn_pm x hx z hzX
 have hj:j_s = -1\/j_s=1:=D.hsgn_pm y hy z hzX
 set M:=2*M_half;have hM2:0 < M:=by omega
 set sh:=M - a0 - 1;have hsh:sh < M:=by omega
 set fE:=if e = -1 then fNeg else fPos
 set aMid:=(fE.getD a0 0+fE.getD (a0+1) 0)/2
 set allI:=if i_s = -1 then allNeg else allPos
 set allJ:=if j_s = -1 then allNeg else allPos
 set powI:=if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
 set powJ:=if j_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
 have hallI_len:allI.length=M:=by dsimp only [allI];split_ifs <;> [exact hall.1;exact hall.2.1]
 have hallJ_len:allJ.length=M:=by dsimp only [allJ];split_ifs <;> [exact hall.1;exact hall.2.1]
 have hpowI_len:powI.length=M:=by dsimp only [powI];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
 have hpowJ_len:powJ.length=M:=by dsimp only [powJ];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
 have hall_b:allI[b]'(by omega)=true:=by
   have h1:=hall.2.2 x hx z hzX hzx b hb (by rw [hall.1];exact hb) (by rw [hall.2.1];exact hb) hcellB
   by_cases hs:i_s = -1 <;> simp only [allI,i_s,hs,↓reduceIte] at h1 ⊢ <;> exact h1
 have hsub_cell:=inCell_sub hM (by omega:a0 < 2*M_half) hb hcellA hcellB
 have hget_J:∀ {u v:ℕ} (hu:u < allJ.length) (hv:v < allJ.length),u=v->allJ[u]'hu=allJ[v]'hv :=
   fun _ _ h=>by subst h;rfl
 have hall_d:allJ[(b+(M - a0)) % M]'(by rw [hallJ_len];exact Nat.mod_lt _ hM2)=true \/
     allJ[(b+(M - a0 - 1)) % M]'(by rw [hallJ_len];exact Nat.mod_lt _ hM2)=true:=by
   have hmod1:(b+(M - a0)) % M=(b+2*M_half - a0) % (2*M_half):=by congr 1;omega
   have hmod2:(b+(M - a0 - 1)) % M=(b+2*M_half - a0 - 1) % (2*M_half):=by congr 1;omega
   have hdiff_eq:(D.θ z - D.θ x) - (D.θ y - D.θ x)=D.θ z - D.θ y:=by ring
   rw [hdiff_eq] at hsub_cell
   rcases hsub_cell with hc1 | hc2
   . left
     rw [hget_J _ (by rw [hallJ_len];exact Nat.mod_lt _ hM2) hmod1]
     have h1:=hall.2.2 y hy z hzX hzy _ (Nat.mod_lt _ hM2)
       (by rw [hall.1];exact Nat.mod_lt _ hM2) (by rw [hall.2.1];exact Nat.mod_lt _ hM2) hc1
     by_cases hs:j_s = -1 <;> simp only [allJ,j_s,hs,↓reduceIte] at h1 ⊢ <;> exact h1
   . right
     rw [hget_J _ (by rw [hallJ_len];exact Nat.mod_lt _ hM2) hmod2]
     have h1:=hall.2.2 y hy z hzX hzy _ (Nat.mod_lt _ hM2)
       (by rw [hall.1];exact Nat.mod_lt _ hM2) (by rw [hall.2.1];exact Nat.mod_lt _ hM2) hc2
     by_cases hs:j_s = -1 <;> simp only [allJ,j_s,hs,↓reduceIte] at h1 ⊢ <;> exact h1
 have hget_fE:∀ k,k<=M_half ->
     |fFun d (e:O) ((k:O)*delta M_half) - (e:O)*(fE.getD k 0:O)/(Q:O)| <= 1/(Q:O):=by
   intro k hk
   have hlen_fE:fE.length=M_half+1:=by dsimp only [fE];split_ifs <;> [exact hft.1;exact hft.2.1]
   rw [List.getD_eq_getElem fE 0 (by omega)]
   rcases he with rfl | rfl
   . simp only [fE,↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul]
     simpa [neg_div] using (hft.2.2 k hk (by rw [hft.1];omega) (by rw [hft.2.1];omega)).1
   . simp only [fE,show ¬ ((1:ℤ) = -1) by decide,↓reduceIte,Int.cast_one,one_mul]
     exact (hft.2.2 k hk (by rw [hft.1];omega) (by rw [hft.2.1];omega)).2.1
 have hI0:=vFTf hd hM hft hi b
 have hI1:=vFTf hd hM hft hi (b+1)
 have hJ0:=vFTf hd hM hft hj (b+(M - a0))
 have hb_mod:b % (2*M_half)=b:=Nat.mod_eq_of_lt hb
 have hx0_ok : |fFun d (i_s:O) ((b:O)*delta M_half) -
     (i_s:O)*((powI[b]'(by omega)).x1:O)/(Q:O)| <= 1/(Q:O):=by
   have h1:=hI0.1
   have hget:(if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos)[b % (2*M_half)]'(by
       have:=Nat.mod_lt b hM2;split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> exact this) =
       powI[b]'(by omega):=by
     dsimp only [powI];congr 1
   rwa [hget] at h1
 have hx1_ok : |fFun d (i_s:O) (((b+1:ℕ):O)*delta M_half) -
     (i_s:O)*((powI[(b+1) % M]'(by rw [hpowI_len];exact Nat.mod_lt _ hM2)).x1:O)/(Q:O)| <= 1/(Q:O):=hI1.1
 have hy0_ok : |fFun d (j_s:O) (((b:O) - (a0:O))*delta M_half) -
     (j_s:O)*((powJ[(b+(M - a0)) % M]'(by rw [hpowJ_len];exact Nat.mod_lt _ hM2)).x1:O)/(Q:O)| <= 1/(Q:O):=by
   have h2:=tpMd hM
   have heq:((b:O) - (a0:O))*delta M_half =
       ((b+(M - a0):ℕ):O)*delta M_half - 2*Real.pi*((1:ℤ):O):=by
     dsimp only [M];rw [h2];push_cast [Nat.cast_sub (by omega:a0<=2*M_half)];ring
   rw [heq,fFper];exact hJ0.1
 have hgram_act:gAN (decide (0 < e*i_s*j_s)) (Q*Q+et.gtolOf e i_s j_s)
     (aMid*aMid) (2*aMid)
     (((powI[b]'(by omega)).x1+(powI[(b+1) % M]'(by rw [hpowI_len];exact Nat.mod_lt _ hM2)).x1)/2)
     (powJ[(b+(M - a0)) % M]'(by rw [hpowJ_len];exact Nat.mod_lt _ hM2)).x1=true:=by
   by_contra hfalse
   have hf:=Bool.eq_false_iff.mpr hfalse
   obtain ⟨ma,hα0,hα1⟩:=hcellA
   obtain ⟨mb,hβ0,hβ1⟩:=hcellB
   have hneg:=gANfs hd hM B hvd hδ1 he hi hj hα0 hα1 hβ0 hβ1
     (hget_fE a0 (by omega)) (hget_fE (a0+1) (by omega)) hx0_ok hx1_ok hy0_ok
     (het e i_s j_s he hi hj).1 hf
   have hge:=D.hgram x hx y hy z hzX
   have ha_f:D.aFun x y=fFun d (e:O) ((D.θ y - D.θ x) - 2*Real.pi*(ma:O)):=by
     rw [D.ha_eq x hx y hy hne,hse];exact (fFper (e:O) _ ma).symm
   have hx_f:D.aFun x z=fFun d (i_s:O) ((D.θ z - D.θ x) - 2*Real.pi*(mb:O)):=by
     rw [D.ha_eq x hx z hzX hzx];exact (fFper (i_s:O) _ mb).symm
   have hy_f:D.aFun y z=fFun d (j_s:O) (((D.θ z - D.θ x) - 2*Real.pi*(mb:O)) -
       ((D.θ y - D.θ x) - 2*Real.pi*(ma:O))):=by
     rw [D.ha_eq y hy z hzX hzy,
       show ((D.θ z - D.θ x) - 2*Real.pi*(mb:O)) - ((D.θ y - D.θ x) - 2*Real.pi*(ma:O)) =
         (D.θ z - D.θ y) - 2*Real.pi*((mb - ma:ℤ):O) by push_cast;ring]
     exact (fFper (j_s:O) _ (mb - ma)).symm
   rw [ha_f,hx_f,hy_f] at hge;linarith only [hge,hneg]
 change (allI[b]'(by omega) &&
     (((allJ ++ allJ).drop sh)[b+1]'(by simp;omega) ||
      ((allJ ++ allJ).drop sh)[b]'(by simp;omega)) &&
     gAN (decide (0 < e*i_s*j_s)) (Q*Q+et.gtolOf e i_s j_s) (aMid*aMid) (2*aMid)
       ((((powI ++ powI.take 1)[b]'(by simp;omega)).x1 +
         ((powI ++ powI.take 1)[b+1]'(by simp;omega)).x1)/2)
       (((powJ ++ powJ ++ powJ.take 2).drop sh)[b+1]'(by simp;omega)).x1)=true
 rw [ld1g allJ (by omega) sh (b+1) (by omega) (by omega),
   ld1g allJ (by omega) sh b (by omega) (by omega),
   le1g powI (by omega) b (by omega),
   le1g powI (by omega) (b+1) (by omega),
   ld2g powJ (by omega) sh (b+1) (by omega) (by omega)]
 have hb1sh:b+1+sh=b+(M - a0):=by omega
 have hbsh:b+sh=b+(M - a0 - 1):=by omega
 have hb_modM:b % M=b:=Nat.mod_eq_of_lt hb
 simp only [hallJ_len,hpowI_len,hpowJ_len,hb_modM,hb1sh,hbsh,hall_b,Bool.true_and,hgram_act,Bool.and_true]
 rcases hall_d with hd1 | hd2
 . simp [hd1]
 . simp [hd2]
set_option maxHeartbeats 800000 in
lemma cBVs {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {allNeg allPos:List Bool} (hall:VAll D M_half allNeg allPos)
   {x y z : α} (hx:x ∈ D.X) (hy:y ∈ D.X) (hz:z ∈ (D.X.erase x).erase y) (hne:y≠x)
   {r t:ℤ} (_hr:rSm D x=r) (_ht:rSm D y=t)
   {a0:ℕ} (ha0:a0 < M_half)
   {eNeg:Bool} (hse:D.sgn x y=if eNeg then -1 else 1) (hcellA:iCl M_half a0 (D.θ y - D.θ x))
   (h rhsBound:ℤ) (w:Vec16)
   (hok :
     let e:ℤ:=if eNeg then -1 else 1
     let fE:=if eNeg then fNeg else fPos
     let pN:=mkFP4 M_half fNeg
     let pP:=mkFP4 M_half fPos
     cVU K M_half a0 eNeg h rhsBound w
       (mkMR d N K r t e (fE.getD a0 0))
       (mkMR d N K r t e (fE.getD (a0+1) 0))
       (((fE.getD a0 0+fE.getD (a0+1) 0)/2)*((fE.getD a0 0+fE.getD (a0+1) 0)/2))
       (2*((fE.getD a0 0+fE.getD (a0+1) 0)/2))
       et allNeg allPos (allNeg ++ allNeg) (allPos ++ allPos)
       (pN ++ pN.take 1) (pP ++ pP.take 1) (pN ++ pN ++ pN.take 2) (pP ++ pP ++ pP.take 2)=true) :
   (if D.sgn x z = -1/\D.sgn y z = -1 then (WSc:O)*(h:O) else 0) +
     (∑ k:Fin 14,(w.get14 k:O)*(mVal d N K k (D.aFun x y) - mVl k (D.aFun x z) (D.aFun y z))) +
     (w.v14:O)*(((r - (if eNeg then -1 else 1):ℤ):O)/(K:O) - (D.sgn x z:O)) +
     (w.v15:O)*(((t - (if eNeg then -1 else 1):ℤ):O)/(K:O) - (D.sgn y z:O)) <
     (rhsBound:O)/((K:O)*(Q:O)^2):=by
 dsimp only at hok
 set e:ℤ:=if eNeg then -1 else 1
 have he:e = -1\/e=1:=by cases eNeg <;> simp [e]
 have hzX:z ∈ D.X:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
 have hzx:z≠x:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
 have hzy:z≠y:=Finset.ne_of_mem_erase hz
 set i_s:=D.sgn x z;set j_s:=D.sgn y z
 have hi:i_s = -1\/i_s=1:=D.hsgn_pm x hx z hzX
 have hj:j_s = -1\/j_s=1:=D.hsgn_pm y hy z hzX
 set iNeg:Bool:=decide (i_s = -1)
 set jNeg:Bool:=decide (j_s = -1)
 have hi_eq:(if iNeg then (-1:ℤ) else 1)=i_s:=by rcases hi with h1 | h1 <;> simp [iNeg,h1]
 have hj_eq:(if jNeg then (-1:ℤ) else 1)=j_s:=by rcases hj with h1 | h1 <;> simp [jNeg,h1]
 set M:=2*M_half;have hM2:0 < M:=by omega
 set sh:=M - a0 - 1;have hsh:sh < M:=by omega
 set δ := delta M_half;have hδ : 0 < δ := delta_pos hM
 obtain ⟨b,hb_lt,hcellB⟩:=exists_inCell hM (D.θ z - D.θ x)
 have ⟨ma,hα0,hα1⟩:=hcellA
 have ⟨mb,hβ0,hβ1⟩:=hcellB
 set α := (D.θ y - D.θ x) - 2*Real.pi*(ma:O)
 set β := (D.θ z - D.θ x) - 2*Real.pi*(mb:O)
 have hba_eq : β - α = (D.θ z - D.θ y) - 2*Real.pi*((mb - ma:ℤ):O):=by
   dsimp only [α,β];push_cast;ring
 have ha_f:D.aFun x y=fFun d (e:O) α := by
   rw [D.ha_eq x hx y hy hne,hse];exact (fFper (e:O) (D.θ y - D.θ x) ma).symm
 have hx_f:D.aFun x z=fFun d (i_s:O) β := by
   rw [D.ha_eq x hx z hzX hzx];exact (fFper (i_s:O) (D.θ z - D.θ x) mb).symm
 have hy_f:D.aFun y z=fFun d (j_s:O) (β - α):=by
   rw [D.ha_eq y hy z hzX hzy,hba_eq];exact (fFper (j_s:O) (D.θ z - D.θ y) (mb - ma)).symm
 set fE:=if eNeg then fNeg else fPos
 have hfE_eq:(if e = -1 then fNeg else fPos)=fE:=by cases eNeg <;> simp [e,fE]
 set a0Abs:=fE.getD a0 0;set a1Abs:=fE.getD (a0+1) 0;set aMid:=(a0Abs+a1Abs)/2
 set allI:=if i_s = -1 then allNeg else allPos
 set allJ:=if j_s = -1 then allNeg else allPos
 set powI:=if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
 set powJ:=if j_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
 have hbr:cBU K M_half a0 eNeg iNeg jNeg h rhsBound w
     (mkMRow d N K r t e a0Abs) (mkMRow d N K r t e a1Abs)
     (aMid*aMid) (2*aMid) (et.errOf e i_s j_s) (et.gtolOf e i_s j_s)
     allI (allJ ++ allJ) (powI ++ powI.take 1) (powJ ++ powJ ++ powJ.take 2)=true:=by
   rw [mkMRe d N K r t he a0Abs,mkMRe d N K r t he a1Abs] at hok
   unfold cVU at hok;dsimp only at hok
   have he_m:∀ b:Bool,(match b with | true=>(-1:ℤ) | false=>1)=if b then -1 else 1:=fun b=>by cases b <;> rfl
   rw [he_m] at hok
   change (cBU K M_half a0 eNeg true true h rhsBound w (mkMRow d N K r t e a0Abs) (mkMRow d N K r t e a1Abs)
       (aMid*aMid) (2*aMid) (et.errOf e (-1) (-1)) (et.gtolOf e (-1) (-1))
       allNeg (allNeg ++ allNeg) (mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 1)
       (mkFP4 M_half fNeg ++ mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 2) &&
     (cBU K M_half a0 eNeg true false h rhsBound w (mkMRow d N K r t e a0Abs) (mkMRow d N K r t e a1Abs)
       (aMid*aMid) (2*aMid) (et.errOf e (-1) 1) (et.gtolOf e (-1) 1)
       allNeg (allPos ++ allPos) (mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 1)
       (mkFP4 M_half fPos ++ mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 2) &&
     (cBU K M_half a0 eNeg false true h rhsBound w (mkMRow d N K r t e a0Abs) (mkMRow d N K r t e a1Abs)
       (aMid*aMid) (2*aMid) (et.errOf e 1 (-1)) (et.gtolOf e 1 (-1))
       allPos (allNeg ++ allNeg) (mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 1)
       (mkFP4 M_half fNeg ++ mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 2) &&
     cBU K M_half a0 eNeg false false h rhsBound w (mkMRow d N K r t e a0Abs) (mkMRow d N K r t e a1Abs)
       (aMid*aMid) (2*aMid) (et.errOf e 1 1) (et.gtolOf e 1 1)
       allPos (allPos ++ allPos) (mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 1)
       (mkFP4 M_half fPos ++ mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 2))))=true at hok
   simp only [Bool.and_eq_true] at hok
   rcases hi with hi1 | hi1 <;> rcases hj with hj1 | hj1 <;>
     simp only [allI,allJ,powI,powJ,iNeg,jNeg,hi1,hj1,↓reduceIte,
       show ¬ ((1:ℤ) = -1) by decide,decide_true,decide_false]
   . exact hok.1
   . exact hok.2.1
   . exact hok.2.2.1
   . exact hok.2.2.2
 have hallI_len:allI.length=M:=by dsimp only [allI];split_ifs <;> [exact hall.1;exact hall.2.1]
 have hallJ_len:allJ.length=M:=by dsimp only [allJ];split_ifs <;> [exact hall.1;exact hall.2.1]
 have hpowI_len:powI.length=M:=by dsimp only [powI];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
 have hpowJ_len:powJ.length=M:=by dsimp only [powJ];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
 have hget_fE:∀ k,k<=M_half ->
     |fFun d (e:O) ((k:O) * δ) - (e:O)*(fE.getD k 0:O)/(Q:O)| <= 1/(Q:O) /\
     (fE.getD k 0:O)<=(Q:O):=by
   intro k hk
   have hlen_fE:fE.length=M_half+1:=by dsimp only [fE];cases eNeg <;> [exact hft.2.1;exact hft.1]
   rw [List.getD_eq_getElem fE 0 (by omega)]
   cases eNeg
   . simp only [e,fE,Bool.false_eq_true,↓reduceIte,Int.cast_one,one_mul]
     have hg:=hft.2.2 k hk (by rw [hft.1];omega) (by rw [hft.2.1];omega)
     exact ⟨hg.2.1,hg.2.2.2⟩
   . simp only [e,fE,↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul]
     have hg:=hft.2.2 k hk (by rw [hft.1];omega) (by rw [hft.2.1];omega)
     exact ⟨by simpa [neg_div] using hg.1,hg.2.2.1⟩
 have ha0_ok:=hget_fE a0 (by omega)
 have ha1_ok:=hget_fE (a0+1) (by omega)
 have hI0_ok:=vFTf hd hM hft hi b
 have hI1_ok:=vFTf hd hM hft hi (b+1)
 have hJ0_ok:=vFTf hd hM hft hj (b+(M - a0))
 have hJm1_ok:=vFTf hd hM hft hj (b+(M - a0 - 1))
 have hJp1_ok:=vFTf hd hM hft hj (b+(M+1 - a0))
 have hshift_f:∀ k:ℕ,fFun d (j_s:O) (((k:O) - (M:O)) * δ)=fFun d (j_s:O) ((k:O) * δ):=by
   intro k
   have h2:=tpMd hM
   have heq:((k:O) - (M:O)) * δ = (k:O) * δ - 2*Real.pi*((1:ℤ):O):=by
     dsimp only [M,δ];rw [h2];push_cast;ring
   rw [heq,fFper]
 have hact_b:=cell_active_of_design hd hM B hvd hδ1 D hft het hall hx hy hz hne ha0 hse hcellA hb_lt hcellB
 dsimp only at hact_b;rw [hfE_eq] at hact_b
 unfold cBU at hbr;dsimp only at hbr
 have hposP:Bool.not (Bool.xor (Bool.xor eNeg iNeg) jNeg)=decide (0 < e*i_s*j_s):=by
   rw [bool_posP_eq,hi_eq,hj_eq]
 have hact_b':(allI[b]'(by omega) &&
     (((allJ ++ allJ).drop sh)[b+1]'(by simp;omega) ||
      ((allJ ++ allJ).drop sh)[b]'(by simp;omega)) &&
     gAN (Bool.not (Bool.xor (Bool.xor eNeg iNeg) jNeg)) (Nat.add (Nat.mul Q Q) (et.gtolOf e i_s j_s))
       (aMid*aMid) (2*aMid)
       ((((powI ++ powI.take 1)[b]'(by simp;omega)).x1 +
         ((powI ++ powI.take 1)[b+1]'(by simp;omega)).x1)/2)
       (((powJ ++ powJ ++ powJ.take 2).drop sh)[b+1]'(by simp;omega)).x1)=true:=by
   rw [hposP,Nat.add_eq,Nat.mul_eq]
   exact hact_b
 have h4:=cLFs _ allI ((allJ ++ allJ).drop sh) (powI ++ powI.take 1)
   ((powJ ++ powJ ++ powJ.take 2).drop sh) false
   (by simp;omega) (by simp;omega) (by simp;omega)
   (fun hf=>by cases hf) hbr b (by omega) hact_b'
 rw [le1g powI (by omega) b (by omega),
   le1g powI (by omega) (b+1) (by omega),
   ld2g powJ (by omega) sh (b+1) (by omega) (by omega),
   ld2g powJ (by omega) sh b (by omega) (by omega),
   ld2g powJ (by omega) sh (b+2) (by omega) (by omega)] at h4
 have hb_mod:b % M=b:=Nat.mod_eq_of_lt hb_lt
 have hbsh0:b+sh=b+(M - a0 - 1):=by omega
 have hbsh1:b+1+sh=b+(M - a0):=by omega
 have hbsh2:b+2+sh=b+(M+1 - a0):=by omega
 simp only [hpowI_len,hpowJ_len,hb_mod,hbsh0,hbsh1,hbsh2] at h4
 have hkwP:spWP K w iNeg jNeg=sW14P K w i_s j_s:=by rw [spWPe,hi_eq,hj_eq]
 have hkwN:spWN K w iNeg jNeg=sW14N K w i_s j_s:=by rw [spWNe,hi_eq,hj_eq]
 have hQ2_eq:(Int.ofNat (Nat.mul Q Q):ℤ)=(Q:ℤ)*(Q:ℤ):=by
   rw [Nat.mul_eq,Int.ofNat_eq_natCast];push_cast;ring
 have hbase_eq:∀ (b1 b2:Bool) (m:MRow),
     Int.add (Int.add (Int.sub (match Bool.and b1 b2 with
       | true=>Int.mul (Int.mul (.ofNat WSc) h) (.ofNat (Nat.mul Q Q))
       | false=>(0:ℤ))
       (Int.mul (Int.add (match b1 with | true=>Int.neg w.v14 | false=>w.v14)
         (match b2 with | true=>Int.neg w.v15 | false=>w.v15)) (.ofNat (Nat.mul Q Q))))
       (.ofNat (eSWR w (et.errOf e i_s j_s)))) (dMR w m) =
     (if b1=true/\b2=true then (WSc:ℤ)*h*((Q:ℤ)*(Q:ℤ)) else 0) -
       (w.v14*(if b1 then -1 else 1)+w.v15*(if b2 then -1 else 1))*((Q:ℤ)*(Q:ℤ)) +
       dotMRow w m+eSW w (et.errOf e i_s j_s):=fun b1 b2 m=>by
   cases b1 <;> cases b2 <;>
     simp [dMRe,eSWRe,int_sub_eq,int_neg_eq,Int.ofNat_eq_natCast] <;> ring
 have hij_iff:(iNeg=true/\jNeg=true) ↔ (i_s = -1/\j_s = -1):=by simp [iNeg,jNeg]
 have hcL_eq:∀ z:ℤ,(match z with | .ofNat n=>n | .negSucc _=>0)=if 0<=z then z.toNat else 0:=fun z=>by
   have:=spPosR_eq 1 z;unfold spPosR spP at this;simpa using this
 have hcR_eq:∀ z:ℤ,(match z with | .ofNat _=>0 | .negSucc n=>Nat.add n 1)=if z < 0 then (-z).toNat else 0:=fun z=>by
   have:=spNegR_eq 1 z;unfold spNegR spN at this;simpa using this
 simp only [hbase_eq iNeg jNeg] at h4
 simp only [hij_iff,hi_eq,hj_eq,hkwP,hkwN,hcL_eq,hcR_eq,int_add_eq,int_sub_eq,int_mul_eq,Int.ofNat_eq_natCast] at h4
 set pI0:=powI[b]'(by omega)
 set pI1:=powI[(b+1) % M]'(by rw [hpowI_len];exact Nat.mod_lt _ hM2)
 set pJ0:=powJ[(b+(M - a0)) % M]'(by rw [hpowJ_len];exact Nat.mod_lt _ hM2)
 set pJm1:=powJ[(b+(M - a0 - 1)) % M]'(by rw [hpowJ_len];exact Nat.mod_lt _ hM2)
 set pJp1:=powJ[(b+(M+1 - a0)) % M]'(by rw [hpowJ_len];exact Nat.mod_lt _ hM2)
 have hpI0_def:(if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos)[b % (2*M_half)]'(by
     have:=Nat.mod_lt b hM2;split_ifs <;> [rw [mkFP4L hft.1];rw [mkFP4L hft.2.1]] <;> exact this)=pI0:=by
   have hb_mod':b % (2*M_half)=b:=Nat.mod_eq_of_lt hb_lt
   dsimp only [pI0,powI];congr 1
 have hpI0_eq:pI0=mkP4 pI0.x1:=by have h:=hI0_ok.2.2;rwa [hpI0_def] at h
 have hpI1_eq:pI1=mkP4 pI1.x1:=hI1_ok.2.2
 have hpJ0_eq:pJ0=mkP4 pJ0.x1:=hJ0_ok.2.2
 have hpJm1_eq:pJm1=mkP4 pJm1.x1:=hJm1_ok.2.2
 have hpJp1_eq:pJp1=mkP4 pJp1.x1:=hJp1_ok.2.2
 have herr_ge20:∀ k:Fin 14,20/(Q:O)<=((et.errOf e i_s j_s).get k:O)/((Q:O)^2):=by
   intro k
   have h1:=(het e i_s j_s he hi hj).2 k;unfold eIR at h1
   have hnn:=mul_nonneg (by positivity:(0:O)<=((31416:O)/(10000*(M_half:O)))^2/8)
     (d2Sum_nonneg (N:=N) (K:=K) B e i_s j_s k)
   dsimp only [DBd.uOf] at hnn;linarith only [h1,hnn]
 have hf_le1:∀ s:ℤ,(s = -1\/s=1)->∀ u:O,|fFun d (s:O) u| <= 1:=fun s hs u =>
   le_trans (B.hf_abs hs u) (B.uOf_le s)
 have hy_mid_ok : |fFun d (j_s:O) (((b:O) - (a0:O)) * δ) - (j_s:O)*(pJ0.x1:O)/(Q:O)| <= 1/(Q:O):=by
   have heq:((b:O) - (a0:O)) * δ = (((b+(M - a0):ℕ):O) - (M:O)) * δ := by
     push_cast [Nat.cast_sub (by omega:a0<=M)];ring
   rw [heq,hshift_f];exact hJ0_ok.1
 have hJ00 : |fFun d (j_s:O) ((b:O) * δ - (a0:O) * δ) - (j_s:O)*(pJ0.x1:O)/(Q:O)| <= 1/(Q:O):=by
   simpa only [sub_mul] using hy_mid_ok
 have hJ10 : |fFun d (j_s:O) ((b:O) * δ - ((a0+1:ℕ):O) * δ) - (j_s:O)*(pJm1.x1:O)/(Q:O)| <= 1/(Q:O):=by
   have heq:(b:O) * δ - ((a0+1:ℕ):O) * δ = (((b+(M - a0 - 1):ℕ):O) - (M:O)) * δ := by
     push_cast [Nat.cast_sub (by omega:a0<=M),Nat.cast_sub (by omega:1<=M - a0)];ring
   rw [heq,hshift_f];exact hJm1_ok.1
 have hJ01 : |fFun d (j_s:O) (((b+1:ℕ):O) * δ - (a0:O) * δ) - (j_s:O)*(pJp1.x1:O)/(Q:O)| <= 1/(Q:O):=by
   have heq:((b+1:ℕ):O) * δ - (a0:O) * δ = (((b+(M+1 - a0):ℕ):O) - (M:O)) * δ := by
     push_cast [Nat.cast_sub (by omega:a0<=M+1)];ring
   rw [heq,hshift_f];exact hJp1_ok.1
 have hJ11 : |fFun d (j_s:O) (((b+1:ℕ):O) * δ - ((a0+1:ℕ):O) * δ) - (j_s:O)*(pJ0.x1:O)/(Q:O)| <= 1/(Q:O):=by
   have heq:((b+1:ℕ):O) * δ - ((a0+1:ℕ):O) * δ = ((b:O) - (a0:O)) * δ := by push_cast;ring
   rw [heq];exact hy_mid_ok
 have hI0_err : |fFun d (i_s:O) ((b:O) * δ) - (i_s:O)*(pI0.x1:O)/(Q:O)| <= 1/(Q:O):=by
   have h:=hI0_ok.1;rwa [hpI0_def] at h
 have hI0_q:(pI0.x1:O)<=(Q:O):=by have h:=hI0_ok.2.1;rwa [hpI0_def] at h
 have hc00:=cI2R hd D.hN D.hK B he hi hj r t rhsBound w (et.errOf e i_s j_s)
   (hf_le1 e he _) (fFsa hd he _) ha0_ok.1 ha0_ok.2
   (hf_le1 i_s hi _) (fFsa hd hi _) hI0_err hI0_q
   (hf_le1 j_s hj _) (fFsa hd hj _) hJ00 hJ0_ok.2.1 herr_ge20
   (by rw [<- hpI0_eq,<- hpJ0_eq];exact h4.1)
 have hc10:=cI2R hd D.hN D.hK B he hi hj r t rhsBound w (et.errOf e i_s j_s)
   (hf_le1 e he _) (fFsa hd he _) ha1_ok.1 ha1_ok.2
   (hf_le1 i_s hi _) (fFsa hd hi _) hI0_err hI0_q
   (hf_le1 j_s hj _) (fFsa hd hj _) hJ10 hJm1_ok.2.1 herr_ge20
   (by rw [<- hpI0_eq,<- hpJm1_eq];exact h4.2.1)
 have hc01:=cI2R hd D.hN D.hK B he hi hj r t rhsBound w (et.errOf e i_s j_s)
   (hf_le1 e he _) (fFsa hd he _) ha0_ok.1 ha0_ok.2
   (hf_le1 i_s hi _) (fFsa hd hi _) hI1_ok.1 hI1_ok.2.1
   (hf_le1 j_s hj _) (fFsa hd hj _) hJ01 hJp1_ok.2.1 herr_ge20
   (by rw [<- hpI1_eq,<- hpJp1_eq];exact h4.2.2.1)
 have hc11:=cI2R hd D.hN D.hK B he hi hj r t rhsBound w (et.errOf e i_s j_s)
   (hf_le1 e he _) (fFsa hd he _) ha1_ok.1 ha1_ok.2
   (hf_le1 i_s hi _) (fFsa hd hi _) hI1_ok.1 hI1_ok.2.1
   (hf_le1 j_s hj _) (fFsa hd hj _) hJ11 hJ0_ok.2.1 herr_ge20
   (by rw [<- hpI1_eq,<- hpJ0_eq];exact h4.2.2.2)
 set s:=(α - (a0:O) * δ) / δ
 set t':=(β - (b:O) * δ) / δ
 have hs0:0<=s:=div_nonneg (by linarith only [hα0]) hδ.le
 have hs1:s<=1:=by rw [div_le_one hδ];push_cast at hα1;linarith only [hα1]
 have ht0:0<=t':=div_nonneg (by linarith only [hβ0]) hδ.le
 have ht1:t'<=1:=by rw [div_le_one hδ];push_cast at hβ1;linarith only [hβ1]
 set w00:=(1 - s)*(1 - t');set w01:=(1 - s)*t';set w10:=s*(1 - t');set w11:=s*t'
 have hw00:0<=w00:=mul_nonneg (by linarith only [hs1]) (by linarith only [ht1])
 have hw01:0<=w01:=mul_nonneg (by linarith only [hs1]) ht0
 have hw10:0<=w10:=mul_nonneg hs0 (by linarith only [ht1])
 have hw11:0<=w11:=mul_nonneg hs0 ht0
 have hw_sum:w00+w01+w10+w11=1:=by dsimp only [w00,w01,w10,w11];ring
 set F:O->O->O:=fun u v =>
   (if i_s = -1/\j_s = -1 then (WSc:O)*(h:O) else 0) +
   (∑ k:Fin 14,(w.get14 k:O)*(mVal d N K k (fFun d (e:O) u) -
     mVl k (fFun d (i_s:O) v) (fFun d (j_s:O) (v - u)))) +
   (w.v14:O)*(((r - e:ℤ):O)/(K:O) - (i_s:O)) +
   (w.v15:O)*(((t - e:ℤ):O)/(K:O) - (j_s:O))
 set E:=∑ k:Fin 14,|(w.get14 k:O)| * (((et.errOf e i_s j_s).get k:O)/(Q:O)^2 - 20/(Q:O))
 set Bnd:=(rhsBound:O)/((K:O)*(Q:O)^2)
 set F00:=F ((a0:O) * δ) ((b:O) * δ)
 set F01:=F ((a0:O) * δ) (((b+1:ℕ):O) * δ)
 set F10:=F (((a0+1:ℕ):O) * δ) ((b:O) * δ)
 set F11:=F (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ)
 have hlt00:F00+E < Bnd:=hc00
 have hlt10:F10+E < Bnd:=hc10
 have hlt01:F01+E < Bnd:=hc01
 have hlt11:F11+E < Bnd:=hc11
 have hconv:w00*F00+w01*F01+w10*F10+w11*F11+E < Bnd:=by
   have h00':w00*(F00+E - Bnd)<=0:=mul_nonpos_of_nonneg_of_nonpos hw00 (by linarith only [hlt00])
   have h01':w01*(F01+E - Bnd)<=0:=mul_nonpos_of_nonneg_of_nonpos hw01 (by linarith only [hlt01])
   have h10':w10*(F10+E - Bnd)<=0:=mul_nonpos_of_nonneg_of_nonpos hw10 (by linarith only [hlt10])
   have h11':w11*(F11+E - Bnd)<=0:=mul_nonpos_of_nonneg_of_nonpos hw11 (by linarith only [hlt11])
   have hstrict:w00*(F00+E - Bnd)+w01*(F01+E - Bnd) +
       w10*(F10+E - Bnd)+w11*(F11+E - Bnd) < 0:=by
     by_cases h1:0 < w00
     . have:=mul_neg_of_pos_of_neg h1 (sub_neg.mpr hlt00);linarith only [this,h01',h10',h11']
     . by_cases h2:0 < w01
       . have:=mul_neg_of_pos_of_neg h2 (sub_neg.mpr hlt01);linarith only [h00',this,h10',h11']
       . by_cases h3:0 < w10
         . have:=mul_neg_of_pos_of_neg h3 (sub_neg.mpr hlt10);linarith only [h00',h01',this,h11']
         . have h4:0 < w11:=by linarith only [hw00,hw01,hw10,hw_sum,h1,h2,h3]
           have:=mul_neg_of_pos_of_neg h4 (sub_neg.mpr hlt11);linarith only [h00',h01',h10',this]
   have hexp:w00*(F00+E - Bnd)+w01*(F01+E - Bnd) +
       w10*(F10+E - Bnd)+w11*(F11+E - Bnd) =
       (w00*F00+w01*F01+w10*F10+w11*F11+E) - Bnd:=by
     calc _=(w00*F00+w01*F01+w10*F10+w11*F11)+(w00+w01+w10+w11)*(E - Bnd):=by ring
       _=_:=by rw [hw_sum,one_mul];ring
   linarith only [hstrict,hexp]
 have hK_pos:0 < K:=by
   have:28<=d*(d+3):=by nlinarith only [hd]
   have:=D.hN;have:=D.hK;omega
 have hF_diff:F α β - (w00*F00+w01*F01+w10*F10+w11*F11)<=E:=by
   set H:Fin 14->O->O->O:=fun k u v =>
     mVal d N K k (fFun d (e:O) u) - mVl k (fFun d (i_s:O) v) (fFun d (j_s:O) (v - u))
   have hsp:F α β - (w00*F00+w01*F01+w10*F10+w11*F11) =
       ∑ k:Fin 14,(w.get14 k:O)*(H k α β -
         (w00*H k ((a0:O) * δ) ((b:O) * δ) +
          w01*H k ((a0:O) * δ) (((b+1:ℕ):O) * δ) +
          w10*H k (((a0+1:ℕ):O) * δ) ((b:O) * δ) +
          w11*H k (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ))):=by
     dsimp only [F00,F01,F10,F11]
     set C0:=(if i_s = -1/\j_s = -1 then (WSc:O)*(h:O) else 0) +
       (w.v14:O)*(((r - e:ℤ):O)/(K:O) - (i_s:O)) +
       (w.v15:O)*(((t - e:ℤ):O)/(K:O) - (j_s:O))
     have hC:∀ u v,F u v=C0+∑ k:Fin 14,(w.get14 k:O)*H k u v:=fun _ _=>by
       dsimp only [F,C0,H];ring
     simp_rw [hC,mul_add,Finset.mul_sum]
     have hC_cancel:C0 - (w00*C0+w01*C0+w10*C0+w11*C0)=0:=by
       calc C0 - (w00*C0+w01*C0+w10*C0+w11*C0)=(1 - (w00+w01+w10+w11))*C0:=by ring
         _=0:=by rw [hw_sum];ring
     rw [show C0+∑ k:Fin 14,(w.get14 k:O)*H k α β -
       (w00*C0+∑ k:Fin 14,w00*((w.get14 k:O)*H k ((a0:O) * δ) ((b:O) * δ)) +
       (w01*C0+∑ k:Fin 14,w01*((w.get14 k:O)*H k ((a0:O) * δ) (((b+1:ℕ):O) * δ))) +
       (w10*C0+∑ k:Fin 14,w10*((w.get14 k:O)*H k (((a0+1:ℕ):O) * δ) ((b:O) * δ))) +
       (w11*C0+∑ k:Fin 14,w11*((w.get14 k:O)*H k (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ)))) =
       (C0 - (w00*C0+w01*C0+w10*C0+w11*C0)) +
       ((∑ k:Fin 14,(w.get14 k:O)*H k α β) -
        (∑ k:Fin 14,w00*((w.get14 k:O)*H k ((a0:O) * δ) ((b:O) * δ))) -
        (∑ k:Fin 14,w01*((w.get14 k:O)*H k ((a0:O) * δ) (((b+1:ℕ):O) * δ))) -
        (∑ k:Fin 14,w10*((w.get14 k:O)*H k (((a0+1:ℕ):O) * δ) ((b:O) * δ))) -
        (∑ k:Fin 14,w11*((w.get14 k:O)*H k (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ)))) by ring]
     rw [hC_cancel,zero_add,<- Finset.sum_sub_distrib,<- Finset.sum_sub_distrib,
       <- Finset.sum_sub_distrib,<- Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun k _=>by ring
   rw [hsp]
   refine Finset.sum_le_sum fun k _ => ?_
   have hint:=monom_interp_2D (N:=N) hd hK_pos hM B he hi hj k hα0 hα1 hβ0 hβ1
   have hδ_sq : δ ^ 2/8<=((31416:O)/(10000*(M_half:O)))^2/8:=by
     have:=pow_le_pow_left₀ hδ.le (dApp hM) 2;linarith
   have het_k:=(het e i_s j_s he hi hj).2 k;unfold eIR at het_k
   have hd_nn:=d2Sum_nonneg (N:=N) (K:=K) B e i_s j_s k
   have hbound : |H k α β - (w00*H k ((a0:O) * δ) ((b:O) * δ) +
       w01*H k ((a0:O) * δ) (((b+1:ℕ):O) * δ) +
       w10*H k (((a0+1:ℕ):O) * δ) ((b:O) * δ) +
       w11*H k (((a0+1:ℕ):O) * δ) (((b+1:ℕ):O) * δ))| <=
       ((et.errOf e i_s j_s).get k:O)/(Q:O)^2 - 20/(Q:O):=by
     have hm:=mul_le_mul_of_nonneg_right hδ_sq hd_nn
     dsimp only [DBd.uOf] at hint hm
     linarith only [hint,hm,het_k]
   exact le_trans (le_abs_self _) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _))
 rw [ha_f,hx_f,hy_f]
 change F α β < Bnd
 linarith only [hF_diff,hconv]
lemma cOSUs {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {allNeg allPos:List Bool} (hall:VAll D M_half allNeg allPos)
   {r t:ℤ} {certs:List Cert} {isNeg:Bool} {a0 ci:ℕ}
   (hok :
     let pN:=mkFP4 M_half fNeg
     let pP:=mkFP4 M_half fPos
     cOSU d N K M_half r t et fNeg fPos
       (pN ++ pN.take 1) (pP ++ pP.take 1) (pN ++ pN ++ pN.take 2) (pP ++ pP ++ pP.take 2)
       allNeg allPos (allNeg ++ allNeg) (allPos ++ allPos) certs isNeg a0 ci=true)
   {x y : α} (hx:x ∈ D.X) (hy:y ∈ D.X) (hne:y≠x)
   (hr:rSm D x=r) (ht:rSm D y=t)
   (hsgn:D.sgn x y=if isNeg then -1 else 1) :
   ¬ iCl M_half a0 (D.θ y - D.θ x):=by
 intro hcellA
 dsimp only at hok
 unfold cOSU at hok;dsimp only at hok
 have ha0:a0 < M_half:=by
   cases hle:Nat.ble (Nat.add a0 1) M_half
   . rw [hle] at hok;cases hok
   . have h1:=Nat.ble_eq.mp hle;rw [Nat.add_eq] at h1;omega
 have hble:Nat.ble (Nat.add a0 1) M_half=true:=Nat.ble_eq.mpr (by rw [Nat.add_eq];omega)
 rw [hble] at hok;dsimp only at hok
 set e:ℤ:=if isNeg then -1 else 1
 have he_m:∀ b:Bool,(match b with | true=>(-1:ℤ) | false=>1)=if b then -1 else 1:=fun b=>by cases b <;> rfl
 have hf_m:∀ b:Bool,(match b with | true=>fNeg | false=>fPos)=if b then fNeg else fPos:=fun b=>by cases b <;> rfl
 simp only [he_m,hf_m,Nat.add_eq,Nat.mul_eq,nat_div_eq] at hok
 set S:=(D.X.erase x).erase y
 have hScard:S.card=K:=by
   have hy_mem:y ∈ D.X.erase x:=Finset.mem_erase.mpr ⟨hne,hy⟩
   dsimp only [S]
   rw [Finset.card_erase_of_mem hy_mem,Finset.card_erase_of_mem hx,D.hcard,D.hK];omega
 have hK_ge:14<=K:=by
   have h28:28<=d*(d+3):=by nlinarith
   have:=D.hN;have:=D.hK;omega
 have hK_pos:(0:O) < K:=by positivity
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hQ2:(0:O) < (Q:O)^2:=sq_pos_of_pos hQ
 have hWS:(0:O) < WSc:=by norm_num [WSc]
 have hsum_vec:∀ (h rhsBound:ℤ) (w:Vec16),
     (let fE:=if isNeg then fNeg else fPos
      let pN:=mkFP4 M_half fNeg
      let pP:=mkFP4 M_half fPos
      cVU K M_half a0 isNeg h rhsBound w
        (mkMR d N K r t e (fE.getD a0 0))
        (mkMR d N K r t e (fE.getD (a0+1) 0))
        (((fE.getD a0 0+fE.getD (a0+1) 0)/2)*((fE.getD a0 0+fE.getD (a0+1) 0)/2))
        (2*((fE.getD a0 0+fE.getD (a0+1) 0)/2))
        et allNeg allPos (allNeg ++ allNeg) (allPos ++ allPos)
        (pN ++ pN.take 1) (pP ++ pP.take 1) (pN ++ pN ++ pN.take 2) (pP ++ pP ++ pP.take 2)=true) ->
     (WSc:O)*(h:O)*((S.filter fun z=>D.sgn x z = -1/\D.sgn y z = -1).card:O) <
       (rhsBound:O)/(Q:O)^2:=by
   intro h rhsBound w hcv
   have hpt:∀ z ∈ S,
       (if D.sgn x z = -1/\D.sgn y z = -1 then (WSc:O)*(h:O) else 0) +
       (∑ k:Fin 14,(w.get14 k:O)*(mVal d N K k (D.aFun x y) - mVl k (D.aFun x z) (D.aFun y z))) +
       (w.v14:O)*(((r - e:ℤ):O)/(K:O) - (D.sgn x z:O)) +
       (w.v15:O)*(((t - e:ℤ):O)/(K:O) - (D.sgn y z:O)) <
       (rhsBound:O)/((K:O)*(Q:O)^2):=fun z hz =>
     cBVs hd hM B hvd hδ1 D hft het hall hx hy hz hne hr ht ha0 hsgn hcellA h rhsBound w hcv
   have hSne:S.Nonempty:=Finset.card_pos.mp (by omega)
   have hlt:=Finset.sum_lt_sum_of_nonempty hSne hpt
   rw [Finset.sum_const,hScard,nsmul_eq_mul,
     show (K:O)*((rhsBound:O)/((K:O)*(Q:O)^2))=(rhsBound:O)/(Q:O)^2 by field_simp] at hlt
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at hlt
   have hS0:∑ z ∈ S,(if D.sgn x z = -1/\D.sgn y z = -1 then (WSc:O)*(h:O) else 0) =
       (WSc:O)*(h:O)*((S.filter fun z=>D.sgn x z = -1/\D.sgn y z = -1).card:O):=by
     rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_comm]
   have hS1:∑ z ∈ S,∑ k:Fin 14,(w.get14 k:O) *
       (mVal d N K k (D.aFun x y) - mVl k (D.aFun x z) (D.aFun y z))=0:=by
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun k _ => ?_
     rw [<- Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,hScard,nsmul_eq_mul,
       D.hmom2 x hx y hy hne k]
     ring
   have hSx:∑ z ∈ S,(D.sgn x z:O)=((r - e:ℤ):O):=by
     have h1:=Finset.sum_erase_add (D.X.erase x) (fun z=>(D.sgn x z:O)) (Finset.mem_erase.mpr ⟨hne,hy⟩)
     have h2:∑ z ∈ D.X.erase x,(D.sgn x z:O)=(r:O):=by
       rw [<- hr];unfold rSm;push_cast;rfl
     rw [h2,hsgn] at h1;push_cast;linarith only [h1]
   have hSy:∑ z ∈ S,(D.sgn y z:O)=((t - e:ℤ):O):=by
     have hS_eq:S=(D.X.erase y).erase x:=by
       ext z;simp [S,Finset.mem_erase,and_left_comm]
     rw [hS_eq]
     have h1:=Finset.sum_erase_add (D.X.erase y) (fun z=>(D.sgn y z:O)) (Finset.mem_erase.mpr ⟨hne.symm,hx⟩)
     have h2:∑ z ∈ D.X.erase y,(D.sgn y z:O)=(t:O):=by
       rw [<- ht];unfold rSm;push_cast;rfl
     rw [h2,D.hsgn_symm y x,hsgn] at h1;push_cast;linarith only [h1]
   have hS2:∑ z ∈ S,(w.v14:O)*(((r - e:ℤ):O)/(K:O) - (D.sgn x z:O))=0:=by
     rw [<- Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,hScard,nsmul_eq_mul,hSx,
       mul_div_cancel₀ _ hK_pos.ne',sub_self,mul_zero]
   have hS3:∑ z ∈ S,(w.v15:O)*(((t - e:ℤ):O)/(K:O) - (D.sgn y z:O))=0:=by
     rw [<- Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,hScard,nsmul_eq_mul,hSy,
       mul_div_cancel₀ _ hK_pos.ne',sub_self,mul_zero]
   rw [hS0,hS1,hS2,hS3,add_zero,add_zero,add_zero] at hlt
   exact hlt
 cases hcert:certs.getD ci Cert.empty with
 | empty =>
   rw [hcert] at hok;dsimp only at hok
   obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0 < S.card)
   have hzX:z ∈ D.X:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
   set i_s:=D.sgn x z;set j_s:=D.sgn y z
   have hi:i_s = -1\/i_s=1:=D.hsgn_pm x hx z hzX
   have hj:j_s = -1\/j_s=1:=D.hsgn_pm y hy z hzX
   set iNeg:Bool:=decide (i_s = -1);set jNeg:Bool:=decide (j_s = -1)
   have hi_eq:(if iNeg then (-1:ℤ) else 1)=i_s:=by rcases hi with h1 | h1 <;> simp [iNeg,h1]
   have hj_eq:(if jNeg then (-1:ℤ) else 1)=j_s:=by rcases hj with h1 | h1 <;> simp [jNeg,h1]
   set M:=2*M_half;set sh:=M - a0 - 1
   obtain ⟨b,hb_lt,hcellB⟩:=exists_inCell hM (D.θ z - D.θ x)
   set fE:=if isNeg then fNeg else fPos
   set aMid:=(fE.getD a0 0+fE.getD (a0+1) 0)/2
   set allI:=if i_s = -1 then allNeg else allPos
   set allJ:=if j_s = -1 then allNeg else allPos
   set powI:=if i_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
   set powJ:=if j_s = -1 then mkFP4 M_half fNeg else mkFP4 M_half fPos
   have hbr:cEF (decide (0 < e*i_s*j_s)) (Q*Q+et.gtolOf e i_s j_s)
       (aMid*aMid) (2*aMid) allI ((allJ ++ allJ).drop sh)
       (powI ++ powI.take 1) ((powJ ++ powJ ++ powJ.take 2).drop sh)=true:=by
     unfold cECU at hok;dsimp only at hok
     simp only [he_m,Bool.and_eq_true,Nat.add_eq,Nat.mul_eq,nat_sub_eq] at hok
     have hposP:Bool.not (Bool.xor (Bool.xor isNeg iNeg) jNeg)=decide (0 < e*i_s*j_s):=by
       rw [bool_posP_eq,hi_eq,hj_eq]
     rw [<- hposP]
     rcases hi with hi1 | hi1 <;> rcases hj with hj1 | hj1 <;>
       simp only [allI,allJ,powI,powJ,iNeg,jNeg,hi1,hj1,↓reduceIte,
         show ¬ ((1:ℤ) = -1) by decide,decide_true,decide_false]
     . exact hok.1
     . exact hok.2.1
     . exact hok.2.2.1
     . exact hok.2.2.2
   have hallI_len:allI.length=M:=by dsimp only [allI];split_ifs <;> [exact hall.1;exact hall.2.1]
   have hallJ_len:allJ.length=M:=by dsimp only [allJ];split_ifs <;> [exact hall.1;exact hall.2.1]
   have hpowI_len:powI.length=M:=by dsimp only [powI];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
   have hpowJ_len:powJ.length=M:=by dsimp only [powJ];split_ifs <;> [exact mkFP4L hft.1;exact mkFP4L hft.2.1]
   have hne_act:=cEFs _ _ _ _ allI ((allJ ++ allJ).drop sh)
     (powI ++ powI.take 1) ((powJ ++ powJ ++ powJ.take 2).drop sh)
     (by simp;omega) (by simp;omega) (by simp;omega) hbr b (by omega)
   have hact:=cell_active_of_design hd hM B hvd hδ1 D hft het hall hx hy hz hne ha0 hsgn hcellA hb_lt hcellB
   have hif_eq:(if e = -1 then fNeg else fPos)=fE:=by cases isNeg <;> simp [e,fE]
   dsimp only at hact;rw [hif_eq] at hact
   rw [hact] at hne_act;cases hne_act
 | infeas w =>
   rw [hcert] at hok;dsimp only at hok
   have hlt:=hsum_vec 0 0 w hok
   simp at hlt
 | int wp wn kp kn =>
   rw [hcert] at hok;dsimp only at hok
   have hQ2_eq:((Q*Q:ℕ):ℤ)=(Q:ℤ)*(Q:ℤ):=by push_cast;ring
   simp only [Bool.and_eq_true,intLt0_eq_true,int_add_eq,int_mul_eq,Int.ofNat_eq_natCast,hQ2_eq] at hok
   have hp:=hsum_vec 1 ((kp+1)*(WSc:ℤ)*((Q:ℤ)*(Q:ℤ))) wp hok.2.1
   have hn:=hsum_vec (-1) ((kn+1)*(WSc:ℤ)*((Q:ℤ)*(Q:ℤ))) wn hok.2.2
   set Nnn:ℕ:=(S.filter fun z=>D.sgn x z = -1/\D.sgn y z = -1).card
   have hp1:(Nnn:O) < (kp:O)+1:=by
     have hrhs:(((kp+1)*(WSc:ℤ)*((Q:ℤ)*(Q:ℤ)):ℤ):O)/(Q:O)^2 =
         (WSc:O)*((kp:O)+1):=by push_cast;field_simp
     rw [hrhs,Int.cast_one,mul_one] at hp
     exact lt_of_mul_lt_mul_left hp hWS.le
   have hn1 : -(Nnn:O) < (kn:O)+1:=by
     have hrhs:(((kn+1)*(WSc:ℤ)*((Q:ℤ)*(Q:ℤ)):ℤ):O)/(Q:O)^2 =
         (WSc:O)*((kn:O)+1):=by push_cast;field_simp
     rw [hrhs,Int.cast_neg,Int.cast_one] at hn
     have:(WSc:O)*(-(Nnn:O)) < (WSc:O)*((kn:O)+1):=by linarith only [hn]
     exact lt_of_mul_lt_mul_left this hWS.le
   have hpZ:(Nnn:ℤ) < kp+1:=by exact_mod_cast hp1
   have hnZ : -(Nnn:ℤ) < kn+1:=by exact_mod_cast hn1
   have hsum_neg:kp+kn < 0:=hok.1
   omega
lemma csfM {d N K M_half:ℕ} {r t:ℤ} {et:ETb}
   {fNeg fPos:List ℕ} {certs:List Cert} {allSteps:List (Bool × ℕ × ℕ)}
   {lo mid hi:ℕ} (h1:lo<=mid) (h2:mid<=hi)
   (ha:csf d N K M_half r t et fNeg fPos certs allSteps lo mid=true)
   (hb:csf d N K M_half r t et fNeg fPos certs allSteps mid hi=true) :
   csf d N K M_half r t et fNeg fPos certs allSteps lo hi=true:=by
 unfold csf at ha hb ⊢
 have hsplit:(allSteps.drop lo).take (hi - lo) =
     (allSteps.drop lo).take (mid - lo) ++ (allSteps.drop mid).take (hi - mid):=by
   have hadd:hi - lo=(mid - lo)+(hi - mid):=by omega
   rw [hadd,List.take_add,List.drop_drop,show lo+(mid - lo)=mid by omega]
 change ((allSteps.drop lo).take (hi - lo)).all _=true
 rw [hsplit,List.all_append,Bool.and_eq_true]
 exact ⟨ha,hb⟩
lemma csfS {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {r t:ℤ} {certs:List Cert} {steps:List (Bool × ℕ × ℕ)} {hi:ℕ}
   (hhi:steps.length<=hi)
   (hok:csf d N K M_half r t et fNeg fPos certs steps 0 hi=true)
   {isNeg:Bool} {a0 ci:ℕ} (hmem:(isNeg,a0,ci) ∈ steps)
   {x y : α} (hx:x ∈ D.X) (hy:y ∈ D.X) (hne:y≠x)
   (hr:rSm D x=r) (ht:rSm D y=t)
   (hsgn:D.sgn x y=if isNeg then -1 else 1) :
   ¬ iCl M_half a0 (D.θ y - D.θ x)/\¬ iCl M_half (2*M_half - 1 - a0) (D.θ y - D.θ x):=by
 unfold csf at hok
 have hslice:(steps.drop 0).take (Nat.sub hi 0)=steps:=by
   simp [List.take_of_length_le hhi]
 rw [hslice] at hok
 have hstep:=List.all_eq_true.mp hok (isNeg,a0,ci) hmem
 have ha0:a0 < M_half:=by
   unfold cOSU at hstep;dsimp only at hstep
   cases hle:Nat.ble (Nat.add a0 1) M_half
   . rw [hle] at hstep;cases hstep
   . have h1:=Nat.ble_eq.mp hle;rw [Nat.add_eq] at h1;omega
 constructor
 . exact cOSUs hd hM B hvd hδ1 D hft het (validAllowed_allTrue D M_half)
     hstep hx hy hne hr ht hsgn
 . intro hcell
   have hcell':iCl M_half a0 (D.negAngles.θ y - D.negAngles.θ x):=by
     have hneg:=inCell_neg hM (by omega:2*M_half - 1 - a0 < 2*M_half) hcell
     have hidx:2*M_half - 1 - (2*M_half - 1 - a0)=a0:=by omega
     rw [hidx] at hneg
     simpa [DDt.negAngles,sub_eq_add_neg,add_comm] using hneg
   exact cOSUs hd hM B hvd hδ1 D.negAngles hft het (validAllowed_allTrue D.negAngles M_half)
     hstep hx hy hne hr ht hsgn hcell'
lemma vAFt {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hM256:M_half<=256) (D:DDt α d N K) :
   VAll D M_half ((MT.full 8).toFullSymm M_half) ((MT.full 8).toFullSymm M_half):=by
 have hb:=MT.full_balanced 8
 have hl:=MT.toFullSymm_length hM256 hb
 refine ⟨hl,hl,fun _ _ _ _ _ k hk hn hp _ => ?_⟩
 split_ifs <;>
 . rw [MT.toFullSymm_getElem hM256 hb hk]
   exact MT.get_full 8 _ (by split_ifs <;> omega)
lemma vAKt {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hM:0 < M_half) (hM256:M_half<=256) (D:DDt α d N K)
   {tN tP:MT} (hbN:tN.Balanced 8) (hbP:tP.Balanced 8)
   (hall:VAll D M_half (tN.toFullSymm M_half) (tP.toFullSymm M_half))
   {isNeg:Bool} {a0:ℕ} (ha0:a0 < M_half)
   (hkill:∀ x ∈ D.X,∀ y ∈ D.X,y≠x->D.sgn x y=(if isNeg then -1 else 1) ->
     ¬ iCl M_half a0 (D.θ y - D.θ x)) :
   VAll D M_half
     ((if isNeg then tN.kill 8 a0 else tN).toFullSymm M_half)
     ((if isNeg then tP else tP.kill 8 a0).toFullSymm M_half):=by
 have hkill_symm:∀ x ∈ D.X,∀ y ∈ D.X,y≠x->D.sgn x y=(if isNeg then -1 else 1) ->
     ¬ iCl M_half (2*M_half - 1 - a0) (D.θ y - D.θ x):=by
   intro x hx y hy hne hsgn hcell
   have hneg:=inCell_neg hM (by omega:2*M_half - 1 - a0 < 2*M_half) hcell
   have hidx:2*M_half - 1 - (2*M_half - 1 - a0)=a0:=by omega
   rw [hidx,neg_sub] at hneg
   exact hkill y hy x hx hne.symm (by rw [D.hsgn_symm];exact hsgn) hneg
 have hkt_get:∀ (t:MT) (hb:t.Balanced 8) (k:ℕ) (hk:k < 2*M_half),
     k≠a0->k≠2*M_half - 1 - a0 ->
     ((t.kill 8 a0).toFullSymm M_half)[k]'(by rw [MT.toFullSymm_length hM256 (MT.kill_balanced 8 a0 t hb)];exact hk) =
     (t.toFullSymm M_half)[k]'(by rw [MT.toFullSymm_length hM256 hb];exact hk):=by
   intro t hb k hk h1 h2
   rw [MT.toFullSymm_getElem hM256 (MT.kill_balanced 8 a0 t hb) hk,
     MT.toFullSymm_getElem hM256 hb hk]
   exact MT.get_kill_ne hb (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
 have hln:=hall.1;have hlp:=hall.2.1
 cases isNeg
 . simp only [Bool.false_eq_true,↓reduceIte]
   have hbp':=MT.kill_balanced 8 a0 tP hbP
   refine ⟨hln,MT.toFullSymm_length hM256 hbp',fun x hx y hy hne k hk hn hp hcell => ?_⟩
   have hold:=hall.2.2 x hx y hy hne k hk hn (by omega) hcell
   by_cases hs:D.sgn x y = -1
   . simpa [hs] using hold
   . simp only [hs,↓reduceIte] at hold ⊢
     have hs1:D.sgn x y=1:=(D.hsgn_pm x hx y hy).resolve_left hs
     have hne1:k≠a0:=fun heq=>hkill x hx y hy hne (by simpa using hs1) (heq ▸ hcell)
     have hne2:k≠2*M_half - 1 - a0:=fun heq=>hkill_symm x hx y hy hne (by simpa using hs1) (heq ▸ hcell)
     rw [hkt_get tP hbP k hk hne1 hne2];exact hold
 . simp only [↓reduceIte]
   have hbn':=MT.kill_balanced 8 a0 tN hbN
   refine ⟨MT.toFullSymm_length hM256 hbn',hlp,fun x hx y hy hne k hk hn hp hcell => ?_⟩
   have hold:=hall.2.2 x hx y hy hne k hk (by omega) hp hcell
   by_cases hs:D.sgn x y = -1
   . simp only [hs,↓reduceIte] at hold ⊢
     have hne1:k≠a0:=fun heq=>hkill x hx y hy hne (by simpa using hs) (heq ▸ hcell)
     have hne2:k≠2*M_half - 1 - a0:=fun heq=>hkill_symm x hx y hy hne (by simpa using hs) (heq ▸ hcell)
     rw [hkt_get tN hbN k hk hne1 hne2];exact hold
   . simpa [hs] using hold
lemma rSTs {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (hM256:M_half<=256) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {r:ℤ} (hreg:∀ x ∈ D.X,rSm D x=r) (certs:List Cert) :
   ∀ (steps:List (Bool × ℕ × ℕ)) (tN tP:MT),
     tN.Balanced 8->tP.Balanced 8 ->
     VAll D M_half (tN.toFullSymm M_half) (tP.toFullSymm M_half) ->
     (let pN:=mkFP4 M_half fNeg;let pP:=mkFP4 M_half fPos
      rST d N K M_half r et fNeg fPos
        (pN ++ pN.take 1) (pP ++ pP.take 1) (pN ++ pN ++ pN.take 2) (pP ++ pP ++ pP.take 2)
        certs tN tP steps=true) ->
     VAll D M_half
       ((akT steps tN tP).1.toFullSymm M_half)
       ((akT steps tN tP).2.toFullSymm M_half):=by
 intro steps
 induction steps with
 | nil=>intro tN tP _ _ hall _;exact hall
 | cons st rest ih =>
   rcases st with ⟨isNeg,a0,ci⟩
   intro tN tP hbN hbP hall hrun
   dsimp only at hrun
   unfold rST at hrun;dsimp only at hrun
   cases hstep:cOSU d N K M_half r r et fNeg fPos
       (mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 1)
       (mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 1)
       (mkFP4 M_half fNeg ++ mkFP4 M_half fNeg ++ (mkFP4 M_half fNeg).take 2)
       (mkFP4 M_half fPos ++ mkFP4 M_half fPos ++ (mkFP4 M_half fPos).take 2)
       (tN.toFullSymm M_half) (tP.toFullSymm M_half)
       (tN.toFullSymm M_half ++ tN.toFullSymm M_half) (tP.toFullSymm M_half ++ tP.toFullSymm M_half)
       certs isNeg a0 ci
   . rw [hstep] at hrun;cases hrun
   . rw [hstep] at hrun;dsimp only at hrun
     have ha0:a0 < M_half:=by
       unfold cOSU at hstep;dsimp only at hstep
       cases hle:Nat.ble (Nat.add a0 1) M_half
       . rw [hle] at hstep;cases hstep
       . have h1:=Nat.ble_eq.mp hle;rw [Nat.add_eq] at h1;omega
     have hkill:∀ x ∈ D.X,∀ y ∈ D.X,y≠x->D.sgn x y=(if isNeg then -1 else 1) ->
         ¬ iCl M_half a0 (D.θ y - D.θ x):=fun x hx y hy hne hsgn =>
       cOSUs hd hM B hvd hδ1 D hft het hall hstep hx hy hne (hreg x hx) (hreg y hy) hsgn
     have hall':=vAKt hM hM256 D hbN hbP hall ha0 hkill
     cases isNeg
     . simp only [Bool.false_eq_true,↓reduceIte] at hall'
       exact ih tN (tP.kill 8 a0) hbN (MT.kill_balanced 8 a0 tP hbP) hall' hrun
     . simp only [↓reduceIte] at hall'
       exact ih (tN.kill 8 a0) tP (MT.kill_balanced 8 a0 tN hbN) hbP hall' hrun
lemma rCUs {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (hM256:M_half<=256) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {r:ℤ} (hreg:∀ x ∈ D.X,rSm D x=r)
   {certs:List Cert} {allSteps:List (Bool × ℕ × ℕ)} {lo hi:ℕ} (hle:lo<=hi)
   (hpre:VAll D M_half
     ((akT (allSteps.take lo) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
     ((akT (allSteps.take lo) (MT.full 8) (MT.full 8)).2.toFullSymm M_half))
   (hok:rCU d N K M_half r et fNeg fPos certs allSteps lo hi=true) :
   VAll D M_half
     ((akT (allSteps.take hi) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
     ((akT (allSteps.take hi) (MT.full 8) (MT.full 8)).2.toFullSymm M_half):=by
 unfold rCU at hok
 have hbal:=akTB (allSteps.take lo) (MT.full 8) (MT.full 8)
   (MT.full_balanced 8) (MT.full_balanced 8)
 have hres:=rSTs hd hM hM256 B hvd hδ1 D hft het hreg certs
   ((allSteps.drop lo).take (Nat.sub hi lo))
   (akT (allSteps.take lo) (MT.full 8) (MT.full 8)).1
   (akT (allSteps.take lo) (MT.full 8) (MT.full 8)).2
   hbal.1 hbal.2 hpre hok
 have htake:allSteps.take hi=allSteps.take lo ++ (allSteps.drop lo).take (hi - lo):=by
   have hadd:hi=lo+(hi - lo):=by omega
   conv_lhs=>rw [hadd,List.take_add]
 rw [htake,applyKillsTree_append]
 exact hres
lemma fETs {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half)
   (D:DDt α d N K) {steps:List (Bool × ℕ × ℕ)} {hi:ℕ} (hhi:steps.length<=hi)
   (hall:VAll D M_half
     ((akT (steps.take hi) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
     ((akT (steps.take hi) (MT.full 8) (MT.full 8)).2.toFullSymm M_half))
   (hok:cFET M_half steps=true):False:=by
 rw [List.take_of_length_le hhi] at hall
 unfold cFET at hok
 simp only [Bool.and_eq_true] at hok
 have h2:1 < D.X.card:=by
   have h28:28<=d*(d+3):=by nlinarith
   have:=D.hcard;have:=D.hN;omega
 obtain ⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp h2
 obtain ⟨k,hk,hcell⟩:=exists_inCell hM (D.θ y - D.θ x)
 have hfn:=hall.1;have hfp:=hall.2.1
 have htrue:=hall.2.2 x hx y hy hne.symm k hk (by omega) (by omega) hcell
 split_ifs at htrue with hs
 . have hmem:=List.getElem_mem (l:=(akT steps (MT.full 8) (MT.full 8)).1.toFullSymm M_half) (n:=k) (by omega)
   have:=List.all_eq_true.mp hok.1 _ hmem
   simp [htrue] at this
 . have hmem:=List.getElem_mem (l:=(akT steps (MT.full 8) (MT.full 8)).2.toFullSymm M_half) (n:=k) (by omega)
   have:=List.all_eq_true.mp hok.2 _ hmem
   simp [htrue] at this
lemma check1ptBranchAux_get (c0 c1 c2 c3 c4 cs e errTot:ℤ) :
   ∀ (acts:List Bool) (fs:List ℕ) (hlen:fs.length=acts.length+1),
     c1BA c0 c1 c2 c3 c4 cs e errTot acts fs=true ->
     ∀ a0 (ha0:a0 < acts.length),acts[a0]=true ->
       let chk:=fun x1 =>
         let p:=mkP4 x1
         errTot<=c0*(Q:ℤ)+c1*(e*(p.x1:ℤ))+c2*(p.x2:ℤ) +
           c3*(e*(p.x3:ℤ))+c4*(p.x4:ℤ)+cs*(e*(Q:ℤ))
       chk (fs[a0]'(by omega))/\chk (fs[a0+1]'(by omega)):=by
 intro acts
 induction acts with
 | nil=>intro _ _ _ a0 ha0;simp at ha0
 | cons act acts ih =>
   intro fs hlen hok a0 ha0 hact
   cases fs with | nil=>simp at hlen | cons f0 fs' =>
   cases fs' with | nil=>simp at hlen | cons f1 fs'' =>
   unfold c1BA at hok
   have hok_hd:(if !act then true else
       decide (errTot<=c0*(Q:ℤ)+c1*(e*((mkP4 f0).x1:ℤ))+c2*((mkP4 f0).x2:ℤ) +
         c3*(e*((mkP4 f0).x3:ℤ))+c4*((mkP4 f0).x4:ℤ)+cs*(e*(Q:ℤ))) &&
       decide (errTot<=c0*(Q:ℤ)+c1*(e*((mkP4 f1).x1:ℤ))+c2*((mkP4 f1).x2:ℤ) +
         c3*(e*((mkP4 f1).x3:ℤ))+c4*((mkP4 f1).x4:ℤ)+cs*(e*(Q:ℤ))))=true:=by
     cases hv:(if !act then true else
       decide (errTot<=c0*(Q:ℤ)+c1*(e*((mkP4 f0).x1:ℤ))+c2*((mkP4 f0).x2:ℤ) +
         c3*(e*((mkP4 f0).x3:ℤ))+c4*((mkP4 f0).x4:ℤ)+cs*(e*(Q:ℤ))) &&
       decide (errTot<=c0*(Q:ℤ)+c1*(e*((mkP4 f1).x1:ℤ))+c2*((mkP4 f1).x2:ℤ) +
         c3*(e*((mkP4 f1).x3:ℤ))+c4*((mkP4 f1).x4:ℤ)+cs*(e*(Q:ℤ))))
     . rw [hv] at hok;cases hok
     . rfl
   simp only [hok_hd,↓reduceIte] at hok
   cases a0 with
   | zero =>
     simp only [List.getElem_cons_zero] at hact
     simp only [hact,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hok_hd
     exact hok_hd
   | succ a0 =>
     simp only [List.getElem_cons_succ] at hact ⊢
     exact ih (f1 :: fs'') (by simp at hlen ⊢;omega) hok a0 (Nat.lt_of_succ_lt_succ ha0) hact
lemma c1Ks {α : Type} [DecidableEq α] {d N K M_half uNegN uPosN vN:ℕ}
   (hd:4<=d) (hM:0 < M_half) (B:DBd d)
   (huN:B.uNeg=(uNegN:O)/1000) (huP:B.uPos=(uPosN:O)/1000) (hv:B.v=(vN:O)/1000)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {r:ℤ} {x : α} (hx:x ∈ D.X) (hr:rSm D x=r)
   {allNegHalf allPosHalf:List Bool}
   (hallX:allNegHalf.length=M_half/\allPosHalf.length=M_half /\
     ∀ z ∈ D.X.erase x,∀ a0,a0 < M_half ->
       ∀ (hn:a0 < allNegHalf.length) (hp:a0 < allPosHalf.length),
       (iCl M_half a0 (D.θ z - D.θ x)\/iCl M_half a0 (-(D.θ z - D.θ x))) ->
       (if D.sgn x z = -1 then allNegHalf[a0]'hn else allPosHalf[a0]'hp)=true)
   {c:List ℤ} {eN eP:List ℕ}
   (herr:c1EQ M_half uNegN uPosN vN eN eP=true)
   (hok:c1K d N M_half r fNeg fPos allNegHalf allPosHalf c eN eP=true):False:=by
 have hQ:(0:O) < Q:=by norm_num [Q]
 have hd_pos:(0:O) < d:=by positivity
 have hdd2:(0:O) < (d:O)*((d:O)+2):=by positivity
 set c0:=c.getD 0 0;set c1:=c.getD 1 0;set c2:=c.getD 2 0
 set c3:=c.getD 3 0;set c4:=c.getD 4 0;set cs:=c.getD 5 0
 unfold c1K at hok
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨hrhs_lt,_,_⟩,hbrN⟩,hbrP⟩:=hok
 unfold c1EQ at herr
 simp only [decide_eq_true_eq] at herr
 obtain ⟨_,_,herrN,herrP⟩:=herr
 have hpt:∀ z ∈ D.X.erase x,
     0<=(c0:O)+(c1:O)*D.aFun x z+(c2:O)*D.aFun x z^2 +
       (c3:O)*D.aFun x z^3+(c4:O)*D.aFun x z^4+(cs:O)*(D.sgn x z:O):=by
   intro z hz
   have hzX:z ∈ D.X:=Finset.mem_of_mem_erase hz
   have hzx:z≠x:=Finset.ne_of_mem_erase hz
   set e:=D.sgn x z
   have he:e = -1\/e=1:=D.hsgn_pm x hx z hzX
   have hln_a:=hallX.1;have hlp_a:=hallX.2.1
   obtain ⟨k,hk,hcell⟩:=exists_inCell hM (D.θ z - D.θ x)
   have hex_half:∃ a0,∃ (ha0:a0 < M_half),∃ α : O,
       (a0:O)*delta M_half <= α /\ α <= ((a0+1:ℕ):O)*delta M_half /\
       D.aFun x z=fFun d (e:O) α /\
       (if e = -1 then allNegHalf[a0]'(by omega) else allPosHalf[a0]'(by omega))=true:=by
     by_cases h1:k < M_half
     . have ⟨m,hm0,hm1⟩:=hcell
       refine ⟨k,h1,(D.θ z - D.θ x) - 2*Real.pi*(m:O),hm0,hm1,?_,
         hallX.2.2 z hz k h1 (by omega) (by omega) (Or.inl hcell)⟩
       rw [D.ha_eq x hx z hzX hzx];exact (fFper (e:O) _ m).symm
     . have hk':2*M_half - 1 - k < M_half:=by omega
       have hneg:=inCell_neg hM hk hcell
       have ⟨m,hm0,hm1⟩:=hneg
       refine ⟨2*M_half - 1 - k,hk',-(D.θ z - D.θ x) - 2*Real.pi*(m:O),hm0,hm1,?_,
         hallX.2.2 z hz (2*M_half - 1 - k) hk' (by omega) (by omega) (Or.inr hneg)⟩
       rw [D.ha_eq x hx z hzX hzx,fFper]
       unfold fFun;rw [Real.cos_neg]
   obtain ⟨a0,ha0,α,hα0,hα1,ha_eq,hact⟩:=hex_half
   rw [ha_eq]
   set δ := delta M_half
   have hδ : 0 < δ := delta_pos hM
   let P (u:O):O:=(c0:O)+(c1:O)*fFun d (e:O) u+(c2:O)*fFun d (e:O) u^2 +
     (c3:O)*fFun d (e:O) u^3+(c4:O)*fFun d (e:O) u^4+(cs:O)*(e:O)
   let P1 (u:O):O:=(c1:O)*fPow1 d 1 (e:O) u+(c2:O)*fPow1 d 2 (e:O) u +
     (c3:O)*fPow1 d 3 (e:O) u+(c4:O)*fPow1 d 4 (e:O) u
   let P2 (u:O):O:=(c1:O)*fPow2 d 1 (e:O) u+(c2:O)*fPow2 d 2 (e:O) u +
     (c3:O)*fPow2 d 3 (e:O) u+(c4:O)*fPow2 d 4 (e:O) u
   let M2:O := |(c1:O)| * Tp 1 (B.uOf e) B.v + |(c2:O)| * Tp 2 (B.uOf e) B.v +
     |(c3:O)| * Tp 3 (B.uOf e) B.v + |(c4:O)| * Tp 4 (B.uOf e) B.v
   have hP1:∀ u,HasDerivAt P (P1 u) u:=fun u=>by
     have h0:=hasDerivAt_const u (c0:O)
     have h1:HasDerivAt (fun y=>(c1:O)*fFun d (e:O) y) ((c1:O)*fPow1 d 1 (e:O) u) u:=by
       simpa only [pow_one] using (hdFP hd 1 (e:O) u).const_mul (c1:O)
     have h2:=(hdFP hd 2 (e:O) u).const_mul (c2:O)
     have h3:=(hdFP hd 3 (e:O) u).const_mul (c3:O)
     have h4:=(hdFP hd 4 (e:O) u).const_mul (c4:O)
     have h5:=hasDerivAt_const u ((cs:O)*(e:O))
     exact (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv (by dsimp only [P1];ring)
   have hP2:∀ u,HasDerivAt P1 (P2 u) u:=fun u=>by
     have h1:=(hdFP1 hd 1 (e:O) u).const_mul (c1:O)
     have h2:=(hdFP1 hd 2 (e:O) u).const_mul (c2:O)
     have h3:=(hdFP1 hd 3 (e:O) u).const_mul (c3:O)
     have h4:=(hdFP1 hd 4 (e:O) u).const_mul (c4:O)
     exact ((h1.add h2).add h3).add h4
   have hP2_bd:∀ u ∈ Set.Icc ((a0:O) * δ) (((a0+1:ℕ):O) * δ),|P2 u| <= M2:=fun u _=>by
     dsimp only [P2,M2]
     have h1 : |(c1:O)*fPow2 d 1 (e:O) u| <= |(c1:O)| * Tp 1 (B.uOf e) B.v:=by
       rw [abs_mul];exact mul_le_mul_of_nonneg_left (afP2 B he 1 u) (abs_nonneg _)
     have h2 : |(c2:O)*fPow2 d 2 (e:O) u| <= |(c2:O)| * Tp 2 (B.uOf e) B.v:=by
       rw [abs_mul];exact mul_le_mul_of_nonneg_left (afP2 B he 2 u) (abs_nonneg _)
     have h3 : |(c3:O)*fPow2 d 3 (e:O) u| <= |(c3:O)| * Tp 3 (B.uOf e) B.v:=by
       rw [abs_mul];exact mul_le_mul_of_nonneg_left (afP2 B he 3 u) (abs_nonneg _)
     have h4 : |(c4:O)*fPow2 d 4 (e:O) u| <= |(c4:O)| * Tp 4 (B.uOf e) B.v:=by
       rw [abs_mul];exact mul_le_mul_of_nonneg_left (afP2 B he 4 u) (abs_nonneg _)
     have t1:=abs_add_le ((c1:O)*fPow2 d 1 (e:O) u+(c2:O)*fPow2 d 2 (e:O) u +
       (c3:O)*fPow2 d 3 (e:O) u) ((c4:O)*fPow2 d 4 (e:O) u)
     have t2:=abs_add_le ((c1:O)*fPow2 d 1 (e:O) u+(c2:O)*fPow2 d 2 (e:O) u)
       ((c3:O)*fPow2 d 3 (e:O) u)
     have t3:=abs_add_le ((c1:O)*fPow2 d 1 (e:O) u) ((c2:O)*fPow2 d 2 (e:O) u)
     linarith only [h1,h2,h3,h4,t1,t2,t3]
   have hM2_nn:0<=M2:=le_trans (abs_nonneg _) (hP2_bd ((a0:O) * δ) ⟨le_refl _,by push_cast;linarith only [hδ]⟩)
   have hlow:=interp1D (f:=fun u => -P u) (f':=fun u => -P1 u) (f'':=fun u => -P2 u)
     (by push_cast;linarith only [hδ]) hM2_nn
     (fun u _=>(hP1 u).neg) (fun u _=>(hP2 u).neg)
     (fun u hu=>by linarith only [(abs_le.mp (hP2_bd u hu)).2]) α ⟨hα0,hα1⟩
   have hend:((a0+1:ℕ):O) * δ - (a0:O) * δ = δ := by push_cast;ring
   rw [hend] at hlow
   set fE:=if e = -1 then fNeg else fPos
   set eL:=if e = -1 then eN else eP
   have hend_ge:∀ (k:ℕ) (hk:k<=M_half),
       |c1| * (eL.getD 0 0:ℤ) + |c2| * (eL.getD 1 0:ℤ) +
         |c3| * (eL.getD 2 0:ℤ) + |c4| * (eL.getD 3 0:ℤ) <=
       c0*(Q:ℤ) +
         c1*(e*((mkP4 (fE[k]'(by dsimp only [fE];split_ifs <;> [rw [hft.1];rw [hft.2.1]] <;> omega))).x1:ℤ)) +
         c2*((mkP4 (fE[k]'(by dsimp only [fE];split_ifs <;> [rw [hft.1];rw [hft.2.1]] <;> omega))).x2:ℤ) +
         c3*(e*((mkP4 (fE[k]'(by dsimp only [fE];split_ifs <;> [rw [hft.1];rw [hft.2.1]] <;> omega))).x3:ℤ)) +
         c4*((mkP4 (fE[k]'(by dsimp only [fE];split_ifs <;> [rw [hft.1];rw [hft.2.1]] <;> omega))).x4:ℤ) +
         cs*(e*(Q:ℤ)) ->
       M2 * δ ^ 2/8<=P ((k:O) * δ):=by
     intro k hk hchk
     set x1:=fE[k]'(by dsimp only [fE];split_ifs <;> [rw [hft.1];rw [hft.2.1]] <;> omega)
     set p:=mkP4 x1
     have hchkR : |(c1:O)| * ((eL.getD 0 0:ℕ):O)/(Q:O) +
         |(c2:O)| * ((eL.getD 1 0:ℕ):O)/(Q:O) +
         |(c3:O)| * ((eL.getD 2 0:ℕ):O)/(Q:O) +
         |(c4:O)| * ((eL.getD 3 0:ℕ):O)/(Q:O) <=
         (c0:O)+(c1:O)*((e:O)*((p.x1:O)/(Q:O)))+(c2:O)*((p.x2:O)/(Q:O)) +
         (c3:O)*((e:O)*((p.x3:O)/(Q:O)))+(c4:O)*((p.x4:O)/(Q:O)) +
         (cs:O)*(e:O):=by
       have hR:((|c1| * (eL.getD 0 0:ℤ) + |c2| * (eL.getD 1 0:ℤ) +
           |c3| * (eL.getD 2 0:ℤ) + |c4| * (eL.getD 3 0:ℤ):ℤ):O) <=
           ((c0*(Q:ℤ)+c1*(e*(p.x1:ℤ))+c2*(p.x2:ℤ) +
             c3*(e*(p.x3:ℤ))+c4*(p.x4:ℤ)+cs*(e*(Q:ℤ)):ℤ):O):=by exact_mod_cast hchk
       have hdiv:=div_le_div_of_nonneg_right hR hQ.le
       push_cast at hdiv
       have hL:(|(c1:O)| * (eL.getD 0 0:O) + |(c2:O)| * (eL.getD 1 0:O) +
           |(c3:O)| * (eL.getD 2 0:O) + |(c4:O)| * (eL.getD 3 0:O))/(Q:O) =
           |(c1:O)| * (eL.getD 0 0:O)/(Q:O) + |(c2:O)| * (eL.getD 1 0:O)/(Q:O) +
           |(c3:O)| * (eL.getD 2 0:O)/(Q:O) + |(c4:O)| * (eL.getD 3 0:O)/(Q:O):=by ring
       have hRR:((c0:O)*(Q:O)+(c1:O)*((e:O)*(p.x1:O))+(c2:O)*(p.x2:O) +
           (c3:O)*((e:O)*(p.x3:O))+(c4:O)*(p.x4:O)+(cs:O)*((e:O)*(Q:O)))/(Q:O) =
           (c0:O)+(c1:O)*((e:O)*((p.x1:O)/(Q:O)))+(c2:O)*((p.x2:O)/(Q:O)) +
           (c3:O)*((e:O)*((p.x3:O)/(Q:O)))+(c4:O)*((p.x4:O)/(Q:O)) +
           (cs:O)*(e:O):=by field_simp
       linarith only [hdiv,hL,hRR]
     have hx_ok : |(|fFun d (e:O) ((k:O) * δ)|) - (x1:O)/(Q:O)| <= 1/(Q:O)/\(x1:O)<=(Q:O):=by
       have hln_f:=hft.1;have hlp_f:=hft.2.1
       rcases he with he1 | he1
       . simp only [fE,x1,he1,↓reduceIte,Int.cast_neg,Int.cast_one]
         have hg:=hft.2.2 k hk (by omega) (by omega)
         have hfn : |fFun d (-1) ((k:O) * δ)| = -fFun d (-1) ((k:O) * δ):=abs_of_nonpos (fFun_neg_nonpos hd _)
         refine ⟨?_,hg.2.2.1⟩
         rw [hfn,show -fFun d (-1) ((k:O) * δ) - (fNeg[k]'(by omega):O)/(Q:O) =
           -(fFun d (-1) ((k:O) * δ) - (-(fNeg[k]'(by omega):O)/(Q:O))) by ring,abs_neg]
         exact hg.1
       . simp only [fE,x1,he1,show ¬ ((1:ℤ) = -1) by decide,↓reduceIte,Int.cast_one]
         have hg:=hft.2.2 k hk (by omega) (by omega)
         have hfp : |fFun d 1 ((k:O) * δ)| = fFun d 1 ((k:O) * δ):=abs_of_nonneg (fFun_pos_nonneg hd _)
         rw [hfp];exact ⟨hg.2.1,hg.2.2.2⟩
     have hfu_le1 : |fFun d (e:O) ((k:O) * δ)| <= 1:=le_trans (B.hf_abs he _) (B.uOf_le e)
     obtain ⟨hp1,hp2,hp3,hp4⟩:=pow4_err (abs_nonneg _) hfu_le1 hx_ok.1 hx_ok.2
     have hfe_sgn:=fFsa hd he ((k:O) * δ)
     have he2:(e:O)^2=1:=by rcases he with he1 | he1 <;> rw [he1] <;> norm_num
     have he3:(e:O)^3=(e:O):=by rcases he with he1 | he1 <;> rw [he1] <;> norm_num
     have he4:(e:O)^4=1:=by rcases he with he1 | he1 <;> rw [he1] <;> norm_num
     have he_abs : |(e:O)| = 1:=by rcases he with he1 | he1 <;> rw [he1] <;> norm_num
     have hd1 : |(c1:O)*(fFun d (e:O) ((k:O) * δ) - (e:O)*((p.x1:O)/(Q:O)))| <= |(c1:O)| * (10/(Q:O)):=by
       rw [abs_mul,hfe_sgn,<- mul_sub,abs_mul,he_abs,one_mul]
       have:1/(Q:O)<=10/(Q:O):=by rw [div_le_div_iff_of_pos_right hQ];norm_num
       exact mul_le_mul_of_nonneg_left (le_trans hp1 this) (abs_nonneg _)
     have hd2 : |(c2:O)*(fFun d (e:O) ((k:O) * δ)^2 - (p.x2:O)/(Q:O))| <= |(c2:O)| * (10/(Q:O)):=by
       rw [abs_mul,hfe_sgn,mul_pow,he2,one_mul]
       have:3/(Q:O)<=10/(Q:O):=by rw [div_le_div_iff_of_pos_right hQ];norm_num
       exact mul_le_mul_of_nonneg_left (le_trans hp2 this) (abs_nonneg _)
     have hd3 : |(c3:O)*(fFun d (e:O) ((k:O) * δ)^3 - (e:O)*((p.x3:O)/(Q:O)))| <= |(c3:O)| * (10/(Q:O)):=by
       rw [abs_mul,hfe_sgn,mul_pow,he3,<- mul_sub,abs_mul,he_abs,one_mul]
       have:5/(Q:O)<=10/(Q:O):=by rw [div_le_div_iff_of_pos_right hQ];norm_num
       exact mul_le_mul_of_nonneg_left (le_trans hp3 this) (abs_nonneg _)
     have hd4 : |(c4:O)*(fFun d (e:O) ((k:O) * δ)^4 - (p.x4:O)/(Q:O))| <= |(c4:O)| * (10/(Q:O)):=by
       rw [abs_mul,hfe_sgn,mul_pow,he4,one_mul]
       have:7/(Q:O)<=10/(Q:O):=by rw [div_le_div_iff_of_pos_right hQ];norm_num
       exact mul_le_mul_of_nonneg_left (le_trans hp4 this) (abs_nonneg _)
     have heQ:∀ j:Fin 4,Tp (j.val+1) (B.uOf e) B.v * δ ^ 2/8+10/(Q:O) <=
         ((eL.getD j.val 0:ℕ):O)/(Q:O):=by
       intro j
       have hδ_sq : δ ^ 2/8<=((31416:O)/(10000*(M_half:O)))^2/8:=by
         have:=pow_le_pow_left₀ hδ.le (dApp hM) 2;linarith
       have hTp_nn:=Tp_nonneg (j.val+1) (B.uOf_nn e) B.hv_nn
       have h1:Tp (j.val+1) (B.uOf e) B.v * δ ^ 2/8 <=
           (((31416:O)/(10000*(M_half:O)))^2/8)*Tp (j.val+1) (B.uOf e) B.v:=by
         have:=mul_le_mul_of_nonneg_right hδ_sq hTp_nn;linarith
       have hq:(((31416:O)/(10000*(M_half:O)))^2/8)*Tp (j.val+1) (B.uOf e) B.v+10/(Q:O) <=
           ((eL.getD j.val 0:ℕ):O)/(Q:O):=by
         rcases he with he1 | he1
         . have hcast:(((((31416:ℚ)/(10000*(M_half:ℚ)))^2/8 *
               TpQ (j.val+1) ((uNegN:ℚ)/1000) ((vN:ℚ)/1000)+10/(Q:ℚ))*(Q:ℚ):ℚ):O) <=
               ((eN.getD j.val 0:ℚ):O):=Rat.cast_le.mpr (herrN j)
           have hdiv:=div_le_div_of_nonneg_right hcast hQ.le
           simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
             Rat.cast_ofNat,TpQ_cast,mul_div_cancel_right₀ _ hQ.ne'] at hdiv
           simpa only [DBd.uOf,eL,he1,↓reduceIte,huN,hv] using hdiv
         . have hcast:(((((31416:ℚ)/(10000*(M_half:ℚ)))^2/8 *
               TpQ (j.val+1) ((uPosN:ℚ)/1000) ((vN:ℚ)/1000)+10/(Q:ℚ))*(Q:ℚ):ℚ):O) <=
               ((eP.getD j.val 0:ℚ):O):=Rat.cast_le.mpr (herrP j)
           have hdiv:=div_le_div_of_nonneg_right hcast hQ.le
           simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
             Rat.cast_ofNat,TpQ_cast,mul_div_cancel_right₀ _ hQ.ne'] at hdiv
           simpa only [DBd.uOf,eL,he1,show ¬ ((1:ℤ) = -1) by decide,↓reduceIte,huP,hv] using hdiv
       linarith only [h1,hq]
     have hm1 : |(c1:O)| * (Tp 1 (B.uOf e) B.v * δ ^ 2/8+10/(Q:O)) <= |(c1:O)| * ((eL.getD 0 0:ℕ):O)/(Q:O):=by
       simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (heQ ⟨0,by decide⟩) (abs_nonneg (c1:O))
     have hm2 : |(c2:O)| * (Tp 2 (B.uOf e) B.v * δ ^ 2/8+10/(Q:O)) <= |(c2:O)| * ((eL.getD 1 0:ℕ):O)/(Q:O):=by
       simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (heQ ⟨1,by decide⟩) (abs_nonneg (c2:O))
     have hm3 : |(c3:O)| * (Tp 3 (B.uOf e) B.v * δ ^ 2/8+10/(Q:O)) <= |(c3:O)| * ((eL.getD 2 0:ℕ):O)/(Q:O):=by
       simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (heQ ⟨2,by decide⟩) (abs_nonneg (c3:O))
     have hm4 : |(c4:O)| * (Tp 4 (B.uOf e) B.v * δ ^ 2/8+10/(Q:O)) <= |(c4:O)| * ((eL.getD 3 0:ℕ):O)/(Q:O):=by
       simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (heQ ⟨3,by decide⟩) (abs_nonneg (c4:O))
     have ha1:=(abs_le.mp hd1).1;have ha2:=(abs_le.mp hd2).1
     have ha3:=(abs_le.mp hd3).1;have ha4:=(abs_le.mp hd4).1
     dsimp only [P,M2]
     linarith only [hchkR,hm1,hm2,hm3,hm4,ha1,ha2,ha3,ha4]
   have hboth:M2 * δ ^ 2/8<=P ((a0:O) * δ)/\M2 * δ ^ 2/8<=P (((a0+1:ℕ):O) * δ):=by
     have hln_f:=hft.1;have hlp_f:=hft.2.1
     rcases he with he1 | he1
     . simp only [he1,↓reduceIte] at hact
       have hg:=check1ptBranchAux_get c0 c1 c2 c3 c4 cs (-1) _ allNegHalf fNeg (by omega) hbrN a0 (by omega) hact
       exact ⟨hend_ge a0 (by omega) (by simpa [fE,eL,he1,c0,c1,c2,c3,c4,cs] using hg.1),
         hend_ge (a0+1) (by omega) (by simpa [fE,eL,he1,c0,c1,c2,c3,c4,cs] using hg.2)⟩
     . simp only [he1,show ¬ ((1:ℤ) = -1) by decide,↓reduceIte] at hact
       have hg:=check1ptBranchAux_get c0 c1 c2 c3 c4 cs 1 _ allPosHalf fPos (by omega) hbrP a0 (by omega) hact
       exact ⟨hend_ge a0 (by omega) (by simpa [fE,eL,he1,c0,c1,c2,c3,c4,cs] using hg.1),
         hend_ge (a0+1) (by omega) (by simpa [fE,eL,he1,c0,c1,c2,c3,c4,cs] using hg.2)⟩
   have hmax:max (-P ((a0:O) * δ)) (-P (((a0+1:ℕ):O) * δ)) <= -(M2 * δ ^ 2/8) :=
     max_le (by linarith only [hboth.1]) (by linarith only [hboth.2])
   dsimp only [P] at hlow hmax
   linarith only [hlow,hmax]
 have hsum_nn:0<=∑ z ∈ D.X.erase x,
     ((c0:O)+(c1:O)*D.aFun x z+(c2:O)*D.aFun x z^2 +
       (c3:O)*D.aFun x z^3+(c4:O)*D.aFun x z^4+(cs:O)*(D.sgn x z:O)) :=
   Finset.sum_nonneg hpt
 obtain ⟨hm1,hm2,hm3,hm4⟩:=D.hmom1 x hx
 have hcardE:((D.X.erase x).card:O)=(N:O) - 1:=by
   have hpos:1<=D.X.card:=Finset.card_pos.mpr ⟨x,hx⟩
   rw [Finset.card_erase_of_mem hx,Nat.cast_sub hpos,D.hcard,Nat.cast_one]
 have hsgn_sum:∑ z ∈ D.X.erase x,(D.sgn x z:O)=(r:O):=by
   rw [<- hr];unfold rSm;push_cast;rfl
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
   hcardE,hm1,hm2,hm3,hm4,hsgn_sum] at hsum_nn
 have hmul_pos:=mul_nonneg hsum_nn hdd2.le
 have hrhsR:(((c0*((N:ℤ) - 1) - c1 - c3+cs*r)*(d:ℤ)*((d:ℤ)+2) +
     c2*((N:ℤ) - (d:ℤ))*((d:ℤ)+2) +
     c4*(3*(N:ℤ) - (d:ℤ)*((d:ℤ)+2)):ℤ):O) < 0:=by exact_mod_cast hrhs_lt
 push_cast at hrhsR
 have halg:((c0:O)*((N:O) - 1)+(c1:O) * -1+(c2:O)*((N:O)/(d:O) - 1) +
     (c3:O) * -1+(c4:O)*(3*((N:O)/((d:O)*((d:O)+2))) - 1) +
     (cs:O)*(r:O))*((d:O)*((d:O)+2)) =
     ((c0:O)*((N:O) - 1) - (c1:O) - (c3:O)+(cs:O)*(r:O))*(d:O)*((d:O)+2) +
     (c2:O)*((N:O) - (d:O))*((d:O)+2) +
     (c4:O)*(3*(N:O) - (d:O)*((d:O)+2)):=by
   field_simp;ring
 linarith only [hmul_pos,hrhsR,halg]
lemma f1Ts {α : Type} [DecidableEq α] {d N K M_half uNegN uPosN vN:ℕ}
   (hd:4<=d) (hM:0 < M_half) (hM256:M_half<=256) (B:DBd d)
   (huN:B.uNeg=(uNegN:O)/1000) (huP:B.uPos=(uPosN:O)/1000) (hv:B.v=(vN:O)/1000)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {r:ℤ} (hreg:∀ x ∈ D.X,rSm D x=r)
   {steps:List (Bool × ℕ × ℕ)} {hi:ℕ} (hhi:steps.length<=hi)
   {c:List ℤ} {eN eP:List ℕ}
   (hall:VAll D M_half
     ((akT (steps.take hi) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
     ((akT (steps.take hi) (MT.full 8) (MT.full 8)).2.toFullSymm M_half))
   (herr:c1EQ M_half uNegN uPosN vN eN eP=true)
   (hok:cF1T d N M_half r fNeg fPos steps c eN eP=true):False:=by
 rw [List.take_of_length_le hhi] at hall
 unfold cF1T at hok
 set tN:=(akT steps (MT.full 8) (MT.full 8)).1
 set tP:=(akT steps (MT.full 8) (MT.full 8)).2
 have hbal:=akTB steps (MT.full 8) (MT.full 8)
   (MT.full_balanced 8) (MT.full_balanced 8)
 have htakeN:(tN.toFullSymm M_half).take M_half=(tN.toListAux []).take M_half:=by
   unfold MT.toFullSymm
   have hl:((tN.toListAux []).take M_half).length=M_half:=by
     rw [List.length_take,MT.toList_length hbal.1];omega
   rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
 have htakeP:(tP.toFullSymm M_half).take M_half=(tP.toListAux []).take M_half:=by
   unfold MT.toFullSymm
   have hl:((tP.toListAux []).take M_half).length=M_half:=by
     rw [List.length_take,MT.toList_length hbal.2];omega
   rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
 have hpos:0 < D.X.card:=by have:=D.hcard;have:=D.hN;omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp hpos
 have hfn:=hall.1;have hfp:=hall.2.1
 have hallX:((tN.toListAux []).take M_half).length=M_half/\((tP.toListAux []).take M_half).length=M_half /\
     ∀ z ∈ D.X.erase x,∀ a0,a0 < M_half ->
       ∀ (hn:a0 < ((tN.toListAux []).take M_half).length) (hp:a0 < ((tP.toListAux []).take M_half).length),
       (iCl M_half a0 (D.θ z - D.θ x)\/iCl M_half a0 (-(D.θ z - D.θ x))) ->
       (if D.sgn x z = -1 then ((tN.toListAux []).take M_half)[a0]'hn
        else ((tP.toListAux []).take M_half)[a0]'hp)=true:=by
   rw [<- htakeN,<- htakeP]
   refine ⟨by simp [hfn];omega,by simp [hfp];omega,fun z hz a0 ha0 hn hp hcell => ?_⟩
   have hzX:=Finset.mem_of_mem_erase hz
   have hzx:=Finset.ne_of_mem_erase hz
   simp only [List.getElem_take]
   rcases hcell with hc1 | hc2
   . exact hall.2.2 x hx z hzX hzx a0 (by omega) (by omega) (by omega) hc1
   . have hneg:=hall.2.2 z hzX x hx hzx.symm a0 (by omega) (by omega) (by omega) (by simpa [neg_sub] using hc2)
     rw [D.hsgn_symm] at hneg;exact hneg
 exact c1Ks hd hM B huN huP hv D hft hx (hreg x hx) hallX herr hok
def ChOk (f:ℕ->ℕ->Bool):ℕ->List ℕ->Prop
 | _,[]=>True
 | lo,hi :: rest=>lo<=hi/\f lo hi=true/\ChOk f hi rest
def chEd:ℕ->List ℕ->ℕ
 | lo,[]=>lo
 | _,hi :: rest=>chEd hi rest
lemma cOkS {d N K M_half:ℕ} {r t:ℤ} {et:ETb} {fNeg fPos:List ℕ}
   {certs:List Cert} {allSteps:List (Bool × ℕ × ℕ)} :
   ∀ (bounds:List ℕ) (lo hi:ℕ),
     lo<=hi ->
     csf d N K M_half r t et fNeg fPos certs allSteps lo hi=true ->
     ChOk (csf d N K M_half r t et fNeg fPos certs allSteps) hi bounds ->
     csf d N K M_half r t et fNeg fPos certs allSteps lo (chEd hi bounds)=true
 | [],_,_,_,hcur,_=>hcur
 | nxt :: rest,lo,_,hle,hcur,⟨h1,h2,hrest⟩ =>
   cOkS rest lo nxt (le_trans hle h1) (csfM hle h1 hcur h2) hrest
lemma cOkC {α : Type} [DecidableEq α] {d N K M_half:ℕ}
   (hd:4<=d) (hM:0 < M_half) (hM256:M_half<=256) (B:DBd d)
   (hvd:B.v*delta M_half<=1/10) (hδ1:delta M_half<=1)
   (D:DDt α d N K) {fNeg fPos:List ℕ} (hft:VFT d M_half fNeg fPos)
   {et:ETb} (het:VET d N K M_half B et)
   {r:ℤ} (hreg:∀ x ∈ D.X,rSm D x=r)
   {certs:List Cert} {allSteps:List (Bool × ℕ × ℕ)} :
   ∀ (bounds:List ℕ) (lo:ℕ),
     VAll D M_half
       ((akT (allSteps.take lo) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
       ((akT (allSteps.take lo) (MT.full 8) (MT.full 8)).2.toFullSymm M_half) ->
     ChOk (rCU d N K M_half r et fNeg fPos certs allSteps) lo bounds ->
     VAll D M_half
       ((akT (allSteps.take (chEd lo bounds)) (MT.full 8) (MT.full 8)).1.toFullSymm M_half)
       ((akT (allSteps.take (chEd lo bounds)) (MT.full 8) (MT.full 8)).2.toFullSymm M_half)
 | [],_,hcur,_=>hcur
 | hi :: rest,_,hcur,⟨hle,hok,hrest⟩ =>
   cOkC hd hM hM256 B hvd hδ1 D hft het hreg rest hi
     (rCUs hd hM hM256 B hvd hδ1 D hft het hreg hle hcur hok) hrest
end S4D.Engine

namespace S4D.PartD
open S4D.Engine
abbrev CI:=Cert.infeas
abbrev CN:=Cert.int
abbrev T:=true
abbrev F:=false
def rleSteps (L:List (Bool × ℕ × ℕ × ℕ)):List (Bool × ℕ × ℕ) :=
 L.flatMap fun (b,lo,len,ci)=>(List.range len).map fun i=>(b,lo+i,ci)
def fNeg5:List ℕ:=[
 36417048,36448127,36541030,36694767,36907730,37177763,37502238,37878143,38302182,38770862,39280575,39827676,40408541,41019618,41657461,42318762,43000363,43699268,44412648,45137843,45872352,46613830,47360084,48109059,
 48858833,49607607,50353694,51095515,51831589,52560524,53281015,53991831,54691816,55379879,56054993,56716187,57362546,57993204,58607345,59204196,59783028,60343151,60883914,61404703,61904938,62384075,62841599,63277030,
 63689915,64079834,64446392,64789224,65107993,65402388,65672124,65916942,66136610,66330920,66499689,66642760,66759999,66851297,66916571,66955759,66968825]
def fPos5:List ℕ:=[
 7845619,7876698,7969602,8123338,8336301,8606335,8930809,9306715,9730754,10199433,10709146,11256247,11837112,12448189,13086033,13747334,14428934,15127839,15841220,16566415,17300923,18042401,18788655,19537631,
 20287405,21036178,21782265,22524086,23260160,23989096,24709586,25420403,26120387,26808451,27483564,28144759,28791117,29421776,30035917,30632768,31211599,31771722,32312485,32833274,33333509,33812646,34270171,34705601,
 35118487,35508405,35874963,36217796,36536565,36830959,37100695,37345513,37565181,37759491,37928260,38071331,38188570,38279869,38345142,38384330,38397397]
def errTbl5:ETb:=⟨⟨824270081446,1607384444727,1531422351489,2233875935352,2988015067192,1968787807810,2338656637159,2963033719003,3841919053342,2142878829453,2483112821320,2932013216592,3502578930584,4181811047979⟩,574716545644302,⟨824270081446,1607384444727,1531422351489,2010688341817,2095264693051,1968787807810,1923527713184,1897312959873,1732796294435,2142878829453,1949270416344,1782262328496,1531302409134,1185785429882⟩,452629785643628,⟨824270081446,1607384444727,1085047164418,1787500748282,2988015067192,914226428356,1336544342186,2132775871052,3841919053342,644866020405,1027550292562,1544679135177,2434894120630,4181811047979⟩,464485848206895,⟨824270081446,1607384444727,1085047164418,1564313154747,2095264693051,914226428356,1048632346526,1321488968552,1732796294435,644866020405,794257880730,929875430646,1064717585469,1185785429882⟩,352892848822035,⟨824270081446,1607384444727,1509103592135,2233875935352,2965696307838,1916059738837,2316337877806,2940714959650,3789190984369,2067978189001,2430384752348,2859317828983,3449850861611,4106910407527⟩,464485848206895,⟨824270081446,1607384444727,1509103592135,2010688341817,2072945933698,1916059738837,1901208953830,1874994200519,1680068225462,2067978189001,1896542347371,1709566940887,1478574340161,1110884789430⟩,352892848822035,⟨824270081446,1607384444727,1062728405065,1787500748282,2965696307838,861498359383,1314225582833,2110457111699,3789190984369,569965379952,974822223590,1471983747569,2382166051657,4106910407527⟩,374988238144487,⟨824270081446,1607384444727,1062728405065,1564313154747,2072945933698,861498359383,1026313587172,1299170209199,1680068225462,569965379952,741529811757,857180043037,1011989516496,1110884789430⟩,273888999375443⟩
def e1ptN5:List ℕ:=[7842,14576,18742,20400]
def e1ptP5:List ℕ:=[7842,10113,8196,5420]
def fNeg4:List ℕ:=[
 33333333,33340025,33360082,33393452,33440046,33499741,33572383,33657786,33755738,33865996,33988297,34122356,34267869,34424514,34591960,34769862,34957869,35155621,35362759,35578920,35803740,36036859,36277919,36526569,
 36782462,37045257,37314622,37590233,37871773,38158936,38451424,38748949,39051232,39358003,39669003,39983980,40302693,40624910,40950405,41278965,41610381,41944454,42280993,42619812,42960736,43303594,43648222,43994462,
 44342164,44691181,45041373,45392605,45744747,46097674,46451265,46805404,47159978,47514880,47870004,48225250,48580520,48935720,49290758,49645547,50000000,50354035,50707572,51060532,51412841,51764425,52115212,52465135,
 52814125,53162117,53509048,53854855,54199479,54542861,54884943,55225670,55564988,55902842,56239182,56573957,56907118,57238615,57568402,57896433,58222663,58547046,58869540,59190103,59508693,59825269,60139792,60452222,
 60762522,61070653,61376579,61680264,61981671,62280768,62577519,62871891,63163850,63453366,63740406,64024938,64306933,64586360,64863190,65137394,65408943,65677810,65943966,66207385,66468041,66725907,66980957,67233167,
 67482512,67728968,67972509,68213114,68450759,68685422,68917080,69145711,69371294,69593809,69813233,70029548,70242733,70452768,70659635,70863314,71063788,71261038,71455047,71645796,71833270,72017451,72198324,72375871,
 72550079,72720930,72888411,73052507,73213203,73370486,73524342,73674757,73821719,73965215,74105233,74241761,74374787,74504300,74630288,74752742,74871650,74987003,75098792,75207005,75311635,75412673,75510110,75603938,
 75694149,75780736,75863691,75943007,76018679,76090699,76159061,76223761,76284792,76342149,76395828,76445825,76492134,76534753,76573678,76608905,76640432,76668256,76692375,76712787,76729489,76742482,76751763,76757332,
 76759188]
def fPos4:List ℕ:=[
 0,6692,26749,60119,106712,166407,239049,324453,422404,532663,654964,789023,934535,1091181,1258627,1436529,1624535,1822288,2029426,2245586,2470406,2703525,2944586,3193236,
 3449129,3711924,3981289,4256900,4538440,4825603,5118091,5415616,5717899,6024670,6335670,6650647,6969360,7291576,7617072,7945632,8277048,8611121,8947659,9286479,9627403,9970261,10314889,10661129,
 11008830,11357847,11708039,12059271,12411414,12764341,13117932,13472071,13826645,14181547,14536671,14891917,15247187,15602387,15957425,16312214,16666667,17020702,17374238,17727199,18079508,18431091,18781879,19131801,
 19480791,19828784,20175714,20521522,20866146,21209527,21551610,21892337,22231654,22569509,22905849,23240624,23573784,23905282,24235069,24563100,24889329,25213713,25536207,25856770,26175360,26491936,26806459,27118889,
 27429189,27737320,28043246,28346930,28648338,28947435,29244185,29538557,29830517,30120033,30407072,30691605,30973600,31253027,31529857,31804061,32075610,32344476,32610633,32874052,33134708,33392574,33647624,33899834,
 34149179,34395634,34639176,34879781,35117426,35352089,35583746,35812378,36037961,36260475,36479900,36696214,36909399,37119435,37326301,37529981,37730455,37927705,38121713,38312463,38499937,38684118,38864991,39042538,
 39216745,39387597,39555078,39719174,39879870,40037153,40191008,40341424,40488386,40631882,40771900,40908428,41041453,41170966,41296955,41419408,41538317,41653670,41765458,41873672,41978302,42079340,42176777,42270605,
 42360816,42447402,42530357,42609674,42685345,42757365,42825728,42890427,42951458,43008816,43062495,43112491,43158801,43201420,43240345,43275572,43307099,43334923,43359042,43379453,43396156,43409148,43418429,43423998,
 43425855]
def errTbl4:ETb:=⟨⟨181284423829,348616552735,456665298829,626579123438,881019577735,732310080500,824582562244,1051790142844,1413932822300,961330034432,1057717838570,1248705770078,1505405187972,1856704733236⟩,445258734322400,⟨181284423829,348616552735,456665298829,570857524512,658133182032,732310080500,683272587368,702137109585,677404727700,961330034432,830737465551,776069372943,676627033104,556105109618⟩,348754320570500,⟨181284423829,348616552735,345222100977,515135925586,881019577735,364046033200,493484821427,769170193093,1413932822300,311030222624,449741144339,671805345897,1051444441933,1856704733236⟩,355048972248599,⟨181284423829,348616552735,345222100977,459414326661,658133182032,364046033200,389285431436,493738329603,677404727700,311030222624,345392699071,407322219380,467930142568,556105109618⟩,267653775394084,⟨181284423829,348616552735,448705070411,626579123438,873059349317,706005505693,816622333826,1043829914426,1387628247493,914880047875,1031413263763,1222171675352,1479100613165,1810254746678⟩,355048972248599,⟨181284423829,348616552735,448705070411,570857524512,650172953614,706005505693,675312358950,694176881167,651100152892,914880047875,804432890744,749535278217,650322458297,509655123060⟩,267653775394084,⟨181284423829,348616552735,337261872559,515135925586,873059349317,337741458393,485524593009,761209964675,1387628247493,264580236066,423436569532,645271251171,1025139867126,1810254746678⟩,282983422799797,⟨181284423829,348616552735,337261872559,459414326661,650172953614,337741458393,381325203018,485778101185,651100152892,264580236066,319088124263,380788124654,441625567761,509655123060⟩,204697442842667⟩
def e1ptN4:List ℕ:=[1684,4254,6827,8964]
def e1ptP4:List ℕ:=[1684,3140,3144,2461]
def fNeg7:List ℕ:=[
 35598807,35599783,35602712,35607590,35614418,35623192,35633909,35646564,35661154,35677671,35696110,35716464,35738724,35762883,35788931,35816858,35846654,35878307,35911806,35947138,35984290,36023248,36063999,36106526,
 36150814,36196849,36244612,36294087,36345258,36398104,36452609,36508753,36566518,36625882,36686827,36749332,36813376,36878939,36945998,37014532,37084519,37155936,37228763,37302974,37378549,37455464,37533695,37613219,
 37694013,37776053,37859315,37943776,38029411,38116196,38204108,38293122,38383214,38474360,38566536,38659718,38753881,38849002,38945056,39042019,39139868,39238578,39338126,39438488,39539640,39641559,39744221,39847603,
 39951682,40056434,40161837,40267868,40374503,40481721,40589500,40697816,40806648,40915973,41025771,41136019,41246696,41357780,41469251,41581088,41693269,41805775,41918584,42031677,42145034,42258634,42372458,42486487,
 42600701,42715082,42829609,42944265,43059031,43173888,43288819,43403805,43518829,43633872,43748918,43863950,43978949,44093900,44208785,44323588,44438293,44552883,44667343,44781656,44895807,45009781,45123562,45237136,
 45350486,45463599,45576460,45689054,45801367,45913385,46025094,46136480,46247530,46358229,46468566,46578527,46688098,46797267,46906021,47014348,47122234,47229669,47336640,47443135,47549142,47654650,47759646,47864121,
 47968061,48071457,48174298,48276572,48378269,48479378,48579889,48679792,48779077,48877733,48975750,49073120,49169832,49265876,49361244,49455926,49549913,49643196,49735766,49827614,49918732,50009111,50098743,50187619,
 50275731,50363071,50449631,50535403,50620380,50704554,50787917,50870462,50952182,51033069,51113116,51192317,51270664,51348151,51424771,51500517,51575383,51649363,51722450,51794638,51865921,51936294,52005749,52074282,
 52141887,52208558,52274290,52339078,52402915,52465797,52527719,52588676,52648663,52707674,52765706,52822754,52878813,52933879,52987947,53041013,53093073,53144123,53194158,53243176,53291172,53338142,53384082,53428990,
 53472862,53515694,53557482,53598225,53637919,53676560,53714146,53750673,53786140,53820543,53853880,53886148,53917345,53947468,53976516,54004486,54031375,54057183,54081906,54105543,54128093,54149554,54169923,54189201,
 54207384,54224472,54240463,54255357,54269152,54281847,54293441,54303934,54313324,54321611,54328795,54334874,54339849,54343718,54346482,54348141,54348694]
def fPos7:List ℕ:=[
 13376585,13377561,13380489,13385368,13392196,13400970,13411687,13424342,13438931,13455449,13473888,13494241,13516502,13540661,13566709,13594636,13624432,13656085,13689584,13724916,13762068,13801026,13841776,13884303,
 13928592,13974626,14022390,14071865,14123035,14175882,14230387,14286531,14344295,14403660,14464605,14527110,14591154,14656716,14723775,14792309,14862296,14933714,15006540,15080752,15156327,15233242,15311473,15390997,
 15471791,15553831,15637093,15721554,15807189,15893974,15981886,16070900,16160992,16252138,16344314,16437496,16531659,16626780,16722834,16819797,16917646,17016356,17115904,17216266,17317418,17419337,17521999,17625381,
 17729460,17834212,17939615,18045645,18152281,18259499,18367278,18475594,18584426,18693751,18803549,18913797,19024474,19135558,19247029,19358865,19471047,19583552,19696362,19809455,19922811,20036412,20150236,20264265,
 20378479,20492859,20607387,20722043,20836809,20951666,21066597,21181583,21296607,21411650,21526696,21641727,21756727,21871677,21986563,22101366,22216070,22330661,22445120,22559434,22673585,22787559,22901340,23014913,
 23128264,23241377,23354237,23466831,23579144,23691162,23802871,23914258,24025307,24136007,24246344,24356304,24465876,24575044,24683799,24792125,24900012,25007447,25114418,25220913,25326920,25432428,25537424,25641898,
 25745839,25849235,25952075,26054349,26156046,26257156,26357667,26457570,26556854,26655511,26753528,26850898,26947610,27043654,27139022,27233704,27327691,27420974,27513544,27605392,27696510,27786889,27876520,27965396,
 28053508,28140848,28227409,28313181,28398158,28482332,28565695,28648240,28729959,28810847,28890894,28970095,29048442,29125928,29202548,29278294,29353161,29427140,29500227,29572416,29643699,29714071,29783527,29852060,
 29919665,29986336,30052068,30116855,30180693,30243575,30305497,30366454,30426440,30485452,30543484,30600532,30656591,30711657,30765725,30818791,30870851,30921900,30971936,31020954,31068949,31115919,31161860,31206768,
 31250639,31293471,31335260,31376003,31415696,31454337,31491923,31528451,31563918,31598321,31631658,31663926,31695123,31725246,31754294,31782263,31809153,31834960,31859684,31883321,31905871,31927332,31947701,31966978,
 31985162,32002249,32018241,32033135,32046930,32059625,32071219,32081712,32091102,32099389,32106573,32112652,32117626,32121496,32124260,32125918,32126471]
def errTbl7:ETb:=⟨⟨27171533106,51643856959,35931226627,53395875572,68919919180,35028273391,42994806310,53698413427,67139094743,29830072300,35845395588,41811728116,49373902956,56887087036⟩,53683686663230,⟨27171533106,51643856959,35931226627,47963019677,47188495599,35028273391,35671316563,34346580728,30434720315,29830072300,28716793248,25964782875,22614197392,17226022041⟩,42735209038802,⟨27171533106,51643856959,25065514836,42530163782,68919919180,16676086177,24849067620,39051433934,67139094743,9999539803,15946539494,22838196039,35116698275,56887087036⟩,44345252659226,⟨27171533106,51643856959,25065514836,37097307886,47188495599,16676086177,19937765890,24523977270,30434720315,9999539803,12892122716,14512453036,16505363835,17226022041⟩,34185436436565,⟨27171533106,51643856959,35620777718,53395875572,68609470272,34503925185,42684357402,53387964519,66614746537,29263485657,35321047382,40826176026,48849554749,56320500393⟩,44345252659226,⟨27171533106,51643856959,35620777718,47963019677,46878046691,34503925185,35360867655,34036131820,29910372109,29263485657,28192445041,24979230785,22089849186,16659435398⟩,34185436436565,⟨27171533106,51643856959,24755065928,42530163782,68609470272,16151737971,24538618712,38740985025,66614746537,9432953160,15422191288,21852643949,34592350069,56320500393⟩,36579317082721,⟨27171533106,51643856959,24755065928,37097307886,46878046691,16151737971,19627316982,24213528361,29910372109,9432953160,12367774510,13526900946,15981015629,16659435398⟩,27208162261828⟩
def e1ptN7:List ℕ:=[255,340,332,281]
def e1ptP7:List ℕ:=[255,232,148,83]
def ct51:List Cert:=[
 CI ⟨-1542040,-1542040,127161,-3670514,127161,5000000,5000000,5000000,5000000,3227540,5000000,-5000000,5000000,3227540,459400,459085⟩,
 CI ⟨-1438254,-1508834,-53693,-3492178,-6025,5000000,4630148,4516256,5000000,3876397,5000000,-5000000,5000000,3729404,442063,461881⟩,
 CI ⟨-1783445,-1783445,430420,-5000000,430420,5000000,764381,764381,5000000,3807027,4942461,-5000000,4942461,3807027,828112,827687⟩
]
def st51:List (Bool × ℕ × ℕ):=rleSteps [(T,44,7,0),(T,51,8,1),(T,59,5,2)]
def ct52:List Cert:=[
 CI ⟨-2415387,451585,1246667,-3362657,-1242540,5000000,2956192,5000000,10916,413804,5000000,-5000000,3293059,1685953,729029,13110⟩,
 CI ⟨-2052389,812455,254767,-1903518,-1606546,5000000,1995169,2871896,0,3760457,5000000,-5000000,-3650303,2216786,602530,-170544⟩
]
def st52:List (Bool × ℕ × ℕ):=rleSteps [(T,44,6,0),(T,50,14,1)]
def ct53:List Cert:=[
 CN ⟨6231,6044,-3380,26016,-3062,-12182,-28770,-28543,-11505,0,-47936,0,-48052,0,-2576,-2518⟩ ⟨-3266,-2971,1538,-7575,614,9743,22327,22771,8974,-2071,-5201,-41472,-1977,0,864,803⟩ 0 (-1),
 CI ⟨-1045095,-1045095,-1424352,-715074,-1424352,4497305,5000000,5000000,4497305,5000000,-1741847,-5000000,-1741847,5000000,123864,123377⟩,
 CI ⟨-236229,-221672,-663200,1174605,-684527,1824067,1453840,1439166,1774247,2205646,-5000000,-5000000,-5000000,2193003,-56874,-61382⟩,
 CI ⟨-42987,-60827,-611149,1199081,-516549,1152846,1141385,1098400,1096411,1673353,-5000000,-5000000,-5000000,1389258,-93752,-85357⟩,
 CI ⟨154746,154746,-2146755,531368,-2146755,1677476,3078667,3078667,1677476,5000000,-5000000,-5000000,-5000000,5000000,-194153,-194540⟩
]
def st53:List (Bool × ℕ × ℕ):=rleSteps [(T,36,6,0),(T,42,2,1),(T,44,4,2),(T,48,6,3),(T,54,10,4)]
def ct41:List Cert:=[
 CI ⟨-1927127,-1927127,77053,-4145265,77053,5000000,5000000,5000000,5000000,2946690,5000000,-5000000,5000000,2946690,579884,579766⟩,
 CI ⟨-1719663,-1728149,342275,-3773351,346894,5000000,4426024,4411839,5000000,3202134,5000000,-5000000,5000000,3191426,512448,514669⟩,
 CI ⟨-1669837,-1698141,424358,-3813355,438963,5000000,4056845,4010116,5000000,3261375,5000000,-5000000,5000000,3225690,533875,541668⟩,
 CI ⟨-1646940,-1677081,481852,-3841871,491141,5000000,3831157,3778222,5000000,3284142,5000000,-5000000,5000000,3257958,555129,563373⟩,
 CI ⟨-1763703,-1814845,-24893,-5000000,-10718,5000000,1941527,1871820,5000000,4189633,5000000,-5000000,5000000,4138038,803636,818823⟩
]
def st41:List (Bool × ℕ × ℕ):=rleSteps [(T,129,10,0),(T,139,6,1),(T,145,6,2),(T,151,6,3),(T,157,35,4)]
def ct42:List Cert:=[
 CI ⟨-4292057,2358108,2190651,-4656822,-1692648,5000000,-877550,4263615,-5000000,-1674254,5000000,-5000000,3892309,-2211382,1504751,-119354⟩,
 CI ⟨-3590453,2056194,943216,-3567751,-1068138,5000000,-1468163,1954764,-3609625,1714533,5000000,-5000000,49001,-1848143,1294167,-141165⟩,
 CI ⟨-2371517,1011793,-100532,-2478626,-971511,4139446,-107956,1390343,-1229054,3301619,5000000,-1346811,0,0,805420,-76826⟩,
 CI ⟨-1778532,728003,-294561,-2039140,-763991,3298471,123874,846660,-890502,3212695,5000000,0,0,0,607332,-57877⟩,
 CI ⟨-1677009,645230,-283282,-1773674,-691474,3256773,262968,574014,-675965,3320605,5000000,0,-826488,0,568576,-69568⟩,
 CI ⟨-2376591,801149,-209225,-1211309,-1000033,5000000,674258,340514,-481894,4700858,5000000,-1626291,-5000000,-2686,744495,-182402⟩,
 CI ⟨-1802071,626282,680344,-686034,-455474,3427897,320093,-572281,-64319,2539767,5000000,-1019826,-5000000,0,617923,-176270⟩
]
def st42:List (Bool × ℕ × ℕ):=rleSteps [(T,129,6,0),(T,135,7,1),(T,142,8,2),(T,150,9,3),(T,159,9,4),(T,168,9,5),(T,177,15,6)]
def ct43:List Cert:=[
 CN ⟨4,-3,-8982,17934,-8954,1,-1,0,0,4047,-16061,24121,-16099,3998,-2504,-2499⟩ ⟨10056,12151,-28548,-37962,-23012,6781,0,0,0,55460,51780,1242,46388,42582,-3105,-3092⟩ 1 (-2),
 CN ⟨24,20,-9069,17980,-9041,0,-23,-19,-5,4159,-16152,24339,-16187,4108,-2512,-2508⟩ ⟨10517,12951,-31999,-38701,-24845,8878,0,1151,0,62625,52495,0,48092,44950,-3673,-3552⟩ 1 (-2),
 CN ⟨81,75,-9184,17856,-9130,0,-89,-84,-9,4371,-15942,24226,-16007,4273,-2536,-2528⟩ ⟨10931,13221,-34172,-38174,-27101,9011,1801,3351,0,65086,51629,779,48694,47124,-4148,-3969⟩ 1 (-2),
 CN ⟨130,122,-9273,17741,-9204,0,-151,-144,-11,4543,-15750,24104,-15835,4419,-2555,-2546⟩ ⟨11346,12923,-34460,-37195,-29321,6540,4827,5925,0,61410,50830,5590,48834,48320,-4374,-4208⟩ 1 (-2),
 CN ⟨171,162,-9380,17708,-9303,0,-200,-193,-12,4717,-15705,24176,-15800,4577,-2572,-2561⟩ ⟨11212,12597,-34107,-35944,-29799,5676,6576,7335,0,58866,49347,7039,47472,47929,-4419,-4283⟩ 1 (-2),
 CN ⟨222,211,-9542,17749,-9453,-270,-7,0,-282,4519,-15638,25035,-15750,4359,-2590,-2578⟩ ⟨11025,12279,-33705,-34658,-30099,5084,7929,8686,0,57060,47531,7395,46356,47591,-4440,-4341⟩ 1 (-2),
 CN ⟨244,244,-9578,17753,-9578,-315,0,0,-315,4496,-15694,25240,-15694,4496,-2594,-2595⟩ ⟨10995,12065,-33509,-34062,-30215,4518,8822,9388,0,55635,46916,8289,45698,47162,-4468,-4354⟩ 1 (-2),
 CN ⟨4674,4643,-3757,5211,-3643,-15749,-25922,-25923,-15690,225,20032,63925,19664,0,-1189,-1176⟩ ⟨-7068,-7022,4492,670,4375,21606,32273,32322,21529,-189,-34732,-86905,-34453,0,1042,1029⟩ 0 (-1),
 CN ⟨4426,4423,-3401,5477,-3412,-15092,-25369,-25347,-15015,0,18461,61180,18207,0,-1126,-1128⟩ ⟨-6854,-6839,4224,-1111,4178,20252,31468,31496,20237,-84,-28859,-80196,-28725,0,1086,1080⟩ 0 (-1),
 CN ⟨4314,4314,-3343,5620,-3343,-14615,-24799,-24799,-14615,0,17105,59033,17105,0,-1109,-1109⟩ ⟨-6627,-6586,4070,-2689,3957,18910,30656,30712,18864,-205,-23793,-74445,-23523,0,1126,1113⟩ 0 (-1),
 CN ⟨4069,4069,-3076,5876,-3076,-13901,-24287,-24287,-13901,0,15663,56391,15663,0,-1053,-1053⟩ ⟨-6484,-6471,3918,-3920,3856,17994,29995,30024,18002,-138,-19631,-69805,-19485,0,1162,1156⟩ 0 (-1),
 CI ⟨-1338078,-1369061,-568527,-2334071,-498762,4923153,4143856,4080596,5000000,4880019,2369564,-5000000,2067922,4762681,247331,251386⟩,
 CI ⟨-1380725,-1408574,-605206,-2429639,-530399,4943013,4399344,4349071,5000000,4849905,2476456,-5000000,2228170,4706322,257881,262077⟩,
 CI ⟨-998490,-990216,0,-2172273,0,3028844,3845962,3842183,3020550,2147266,2018220,-5000000,1970624,2126426,230571,227028⟩,
 CI ⟨-767289,-770327,260049,-1897995,271496,2045271,3376780,3354441,2067402,895354,1618768,-5000000,1505871,875332,202206,200658⟩,
 CI ⟨-595626,-584782,457160,-1717320,447970,1332501,2987813,2991603,1318444,0,1302770,-5000000,1292487,0,181179,177628⟩,
 CN ⟨276,268,-9677,17725,-9611,-346,-4,0,-355,4611,-15594,25344,-15677,4492,-2609,-2601⟩ ⟨670,748,-4411,-2297,-4396,1350,14232,14278,519,0,-9004,-12685,-6446,-18,-563,-546⟩ 1 (-2),
 CN ⟨441,425,-10081,17584,-9957,-585,-6,0,-598,4914,-15247,26094,-15413,4690,-2670,-2654⟩ ⟨623,677,-4466,-1891,-4472,1698,15030,15080,1028,-72,-10432,-15097,-8179,0,-621,-602⟩ 1 (-2),
 CN ⟨647,647,-10457,17311,-10457,-951,0,0,-951,5037,-14754,26991,-14754,5037,-2733,-2733⟩ ⟨615,655,-4613,-1486,-4622,2008,15943,16040,1412,-51,-12072,-17822,-9899,0,-696,-675⟩ 1 (-2),
 CN ⟨863,855,-10961,17158,-10905,-1317,-1,0,-1318,5352,-14352,28146,-14435,5251,-2805,-2798⟩ ⟨-1808,-1777,1333,1190,1125,7701,11701,11954,7563,-851,-20256,-36706,-17756,0,342,336⟩ 1 (-2),
 CN ⟨201,229,-3115,11301,-3366,-4367,-9576,-9642,-4044,0,0,32747,-592,411,-1125,-1184⟩ ⟨-2053,-1996,1640,1538,1265,8286,12560,12909,8325,-1285,-22163,-39707,-19415,0,390,357⟩ 1 (-2),
 CN ⟨2176,2214,-2121,-1393,-1642,-10343,-15935,-15917,-10180,1156,26230,49729,23932,0,-300,-292⟩ ⟨-2251,-2189,1764,1794,1372,8939,13364,13718,8985,-1318,-23634,-42333,-20909,0,408,375⟩ 1 (-2),
 CI ⟨-4373531,-4375056,5000000,1102681,5000000,-5000000,4988121,5000000,-5000000,5000000,-5000000,5000000,-5000000,5000000,4342861,4311698⟩
]
def st43:List (Bool × ℕ × ℕ):=rleSteps [(T,0,5,0),(T,5,5,1),(T,10,3,2),(T,13,2,3),(T,15,2,4),(T,17,1,5),(T,18,1,6),(T,90,2,7),(T,92,2,8),(T,94,2,9),(T,96,5,10),(T,101,2,11),(T,103,2,12),(T,105,1,13),(T,106,1,14),(T,107,1,15),(T,19,5,16),(T,24,5,17),(T,29,4,18),(T,33,5,19),(T,38,4,20),(T,42,3,21),(T,45,45,14),(T,108,84,22),(F,0,128,22),(F,128,64,23)]
def certs_d7_88_0:List Cert:=[
 CN ⟨4073,4073,-646,38177,-646,-7798,-34335,-34335,-7798,0,-93866,-15834,-93866,0,-2281,-2281⟩ ⟨-6399,-6399,-2331,-38545,-2331,24029,35047,35047,24029,28918,96570,13432,96570,28918,2531,2531⟩ 1 (-2),
 CN ⟨3839,3824,-1339,38342,-1286,-7645,-32942,-32946,-7643,0,-93684,-10356,-93745,-164,-2273,-2268⟩ ⟨-5633,-5633,0,-38473,0,17741,34061,34061,17741,15450,95678,10026,95678,15450,2518,2518⟩ 1 (-2),
 CN ⟨3250,3250,-242,37415,-242,-11506,-32044,-32044,-11506,-11795,-91070,0,-91070,-11795,-1982,-1982⟩ ⟨-4508,-4517,1539,-38676,1571,11154,32131,32132,11148,4359,95977,0,96019,4257,2385,2389⟩ 1 (-2),
 CN ⟨1183,1166,-4631,31822,-4624,-6216,-26175,-26174,-6167,-46,-69255,37642,-69177,0,-1445,-1441⟩ ⟨-4298,-4298,0,-37879,0,14258,29767,29767,14258,14989,92904,-7838,92904,14989,2263,2263⟩ 1 (-2),
 CN ⟨710,726,-4928,29659,-5023,-6042,-24574,-24575,-6010,-360,-61358,47852,-61227,0,-1246,-1254⟩ ⟨-3998,-3998,0,-37601,0,14364,28240,28240,14364,17020,91362,-13176,91362,17020,2204,2204⟩ 1 (-2),
 CN ⟨392,442,-4328,28351,-4499,-5372,-24309,-24307,-5402,-537,-56916,47292,-56757,0,-1120,-1138⟩ ⟨-1752,-1693,6398,-38525,6291,5121,19939,19959,4889,0,88489,-47349,88509,116,2085,2074⟩ 1 (-2),
 CN ⟨219,169,-4152,27388,-4212,-5055,-23806,-23759,-4797,-470,-53380,48775,-53194,0,-1049,-1040⟩ ⟨-941,-1004,6800,-38143,6801,3248,17716,17620,3340,0,85581,-54920,85632,75,1947,1961⟩ 1 (-2),
 CN ⟨2804,2795,-7548,39676,-7518,0,-29167,-29166,4,20229,-95937,11048,-95953,20143,-2374,-2370⟩ ⟨-2889,-2901,7355,-39370,7397,2631,27408,27428,2621,-13216,93687,-19316,93753,-13367,2368,2372⟩ 7 (-8),
 CN ⟨2584,2598,-7731,39780,-7695,138,-28449,-28485,0,19598,-95848,14032,-95907,19338,-2335,-2336⟩ ⟨-2980,-2953,7521,-39337,7529,2509,27535,27567,2391,-14517,93774,-18265,93829,-14663,2397,2392⟩ 7 (-8),
 CN ⟨1871,1894,-6499,39751,-6501,0,-28892,-28914,-105,14320,-96610,8985,-96662,14227,-2156,-2161⟩ ⟨-3389,-3390,8046,-40678,8050,1165,30079,30084,1162,-22067,101499,-16970,101502,-22081,2474,2474⟩ 7 (-8),
 CN ⟨2240,2224,-609,36975,-620,-108,-34623,-34683,0,7803,-92081,-26492,-92254,8011,-2034,-2032⟩ ⟨-3417,-3417,6399,-41129,6399,107,33775,33775,107,-22843,105875,-7244,105875,-22843,2371,2371⟩ 7 (-8),
 CN ⟨2458,2420,18,35134,0,911,-35805,-35875,1138,10791,-86736,-39711,-86973,11177,-2083,-2077⟩ ⟨-3050,-3050,3934,-40590,3934,-175,35440,35440,-175,-18034,105352,0,105352,-18034,2164,2164⟩ 7 (-8),
 CN ⟨2840,2800,19,33934,0,126,-36418,-36482,358,11484,-83041,-47017,-83259,11869,-2163,-2156⟩ ⟨-1835,-1818,13074,-41266,13070,547,13300,13318,484,-20456,92039,-76859,92059,-20496,2472,2469⟩ 7 (-8),
 CN ⟨2991,2954,-37,32957,-64,-221,-36456,-36501,0,11964,-79426,-52259,-79601,12354,-2201,-2195⟩ ⟨-1433,-1421,13685,-40860,13671,38,8144,8161,0,-19342,85994,-89191,86008,-19328,2474,2472⟩ 7 (-8),
 CN ⟨2999,2968,-337,31922,-381,-211,-35895,-35924,0,12822,-74901,-56396,-75032,13237,-2226,-2222⟩ ⟨-2720,-2725,7153,-38843,7155,7255,9871,9868,7272,-17,79204,-68541,79224,0,2471,2472⟩ 7 (-8),
 CN ⟨2964,3035,-296,31984,-323,272,-33841,-33961,0,13034,-72442,-54192,-72663,12888,-2261,-2279⟩ ⟨-614,-658,-984,-38208,-1002,-4108,34279,34280,-3920,-6381,97113,0,97094,-6131,1392,1400⟩ 7 (-8),
 CN ⟨2942,3016,-355,31386,-388,272,-33282,-33401,0,13105,-69483,-56441,-69681,12970,-2270,-2289⟩ ⟨-224,-264,-1924,-37631,-1916,-4539,34088,34071,-4390,-3902,95192,0,95191,-3780,1255,1263⟩ 7 (-8),
 CN ⟨2891,2965,-345,30752,-383,270,-32643,-32764,0,12882,-66249,-58898,-66425,12753,-2272,-2292⟩ ⟨299,265,-3132,-36687,-3129,-5021,33548,33535,-4887,-347,91750,0,91749,-222,1078,1084⟩ 7 (-8),
 CN ⟨10318,10317,10101,36644,10046,-26427,-66900,-67258,-26816,-19440,-109148,-124950,-110461,-20138,-2768,-2768⟩ ⟨-7243,-7172,-10905,-31435,-10803,14563,44907,45103,14220,14968,79763,88994,80366,14281,2560,2550⟩ 2 (-3),
 CN ⟨7851,7858,12109,35485,11939,-11015,-72347,-72746,-11449,0,-109396,-151731,-109970,-205,-2258,-2263⟩ ⟨-7228,-7174,-10819,-31585,-10669,14702,44920,45135,14367,15262,80272,88292,80908,14408,2556,2552⟩ 2 (-3),
 CN ⟨7692,7702,11771,35605,11602,-10775,-71056,-71444,-11203,0,-108843,-147390,-109393,-192,-2249,-2255⟩ ⟨-7265,-7210,-10693,-31909,-10561,15414,44879,45078,15090,16496,81362,86591,81954,15720,2558,2554⟩ 2 (-3),
 CN ⟨7605,7633,11620,35660,11388,-10620,-70437,-70805,-11057,0,-108603,-145286,-109077,0,-2242,-2254⟩ ⟨-7276,-7225,-10596,-32083,-10457,15755,44812,45012,15438,17075,81901,85541,82491,16275,2560,2556⟩ 2 (-3),
 CN ⟨7531,7543,11427,35723,11259,-10534,-69761,-70138,-10957,0,-108291,-143011,-108818,-179,-2239,-2245⟩ ⟨-7298,-7247,-10527,-32241,-10391,16099,44809,45004,15787,17629,82444,84788,83019,16846,2562,2559⟩ 2 (-3),
 CN ⟨7439,7470,11280,35777,11049,-10380,-69146,-69493,-10791,0,-107989,-140905,-108559,0,-2231,-2244⟩ ⟨-7313,-7264,-10439,-32408,-10305,16433,44777,44967,16127,18172,82991,83879,83552,17406,2564,2561⟩ 2 (-3),
 CN ⟨6213,6269,8469,36620,8261,-8660,-59353,-59646,-9127,0,-104091,-106760,-104346,0,-2163,-2180⟩ ⟨-6024,-5899,-3638,-35695,-3741,9682,43414,43489,9353,-5,93604,60584,93688,0,2557,2528⟩ 2 (-3),
 CN ⟨4216,4230,-347,38048,-303,-8042,-35717,-35781,-8218,0,-94621,-20394,-94799,-358,-2287,-2287⟩ ⟨-4313,-4328,4213,-39374,4267,10351,31398,31415,10342,197,96889,-4672,96964,0,2465,2471⟩ 1 (-2),
 CN ⟨4140,4154,-439,38057,-394,-7915,-35377,-35440,-8087,0,-94437,-19228,-94607,-351,-2277,-2278⟩ ⟨-4293,-4328,4203,-39332,4275,10289,31157,31170,10335,198,96521,-5197,96597,0,2463,2473⟩ 1 (-2),
 CN ⟨-721,-609,826,26142,445,0,-26422,-26342,-66,-890,-50104,16896,-49803,256,-801,-839⟩ ⟨-2440,-2404,8534,-39013,8428,7350,10826,10920,7407,0,81060,-68669,81249,483,2449,2438⟩ 1 (-2),
 CN ⟨-1640,-1566,2266,22103,2008,2598,-24334,-24281,2565,-787,-34772,20015,-34585,0,-472,-498⟩ ⟨-2329,-2308,8944,-38722,8834,6986,7345,7426,7094,-529,76843,-77522,76987,0,2477,2469⟩ 1 (-2),
 CN ⟨-2087,-2053,2644,18146,2530,3554,-22406,-22389,3535,-341,-20319,27467,-20243,0,-243,-255⟩ ⟨-2313,-2301,8847,-38155,8741,6796,4485,4552,6929,-528,72032,-83487,72139,0,2495,2489⟩ 1 (-2)
]
def certs_d7_88_1:List Cert:=[
 CN ⟨-1404,-1366,4623,14687,4509,59,-23755,-23728,0,-6327,-10257,22113,-10023,-6002,-171,-183⟩ ⟨-2181,-2188,8313,-37397,8331,6306,2146,2201,6355,-60,67081,-88172,67189,0,2457,2460⟩ 1 (-2),
 CN ⟨599,600,-15970,38519,-15972,-2045,-5038,-5241,-1984,10338,-75406,94521,-75805,10533,-2434,-2438⟩ ⟨-7221,-7174,-11317,-30122,-11366,18553,34604,34597,18558,25420,66079,59523,65584,25535,2567,2553⟩ 6 (-7),
 CN ⟨647,639,-15994,38580,-15972,-1888,-5426,-5619,-1811,11094,-75877,93441,-76295,11227,-2442,-2444⟩ ⟨-7227,-7181,-11251,-30185,-11303,18812,34508,34496,18821,25845,66242,58622,65744,25977,2563,2549⟩ 6 (-7),
 CN ⟨3341,3300,-14977,39112,-14675,-9183,-13353,-13380,-9217,10462,-82725,67792,-83354,9499,-2851,-2828⟩ ⟨-1665,-1695,17605,-50483,17564,9840,8168,8519,9905,0,114877,-142596,116006,-228,2404,2407⟩ 6 (-7),
 CN ⟨3264,3174,-15036,39365,-14700,-7690,-14383,-14427,-7587,13818,-84328,65051,-85027,12854,-2838,-2804⟩ ⟨-1709,-1740,16475,-49742,16432,9500,9783,10117,9577,0,113347,-131757,114424,-186,2372,2376⟩ 6 (-7),
 CN ⟨7537,7578,6227,37365,6206,-7765,-63889,-64035,-8084,11446,-111231,-122429,-111702,11038,-2559,-2567⟩ ⟨-1907,-1916,14727,-48526,14690,9242,12630,12951,9251,0,111193,-114177,112200,-223,2348,2347⟩ 6 (-7),
 CN ⟨3330,3424,-12791,39588,-12743,-1758,-23753,-23739,-2120,25783,-92209,32022,-92253,25363,-2736,-2752⟩ ⟨-1463,-1473,14930,-46712,14892,0,18701,19006,21,-20209,109563,-83209,110523,-20393,2324,2323⟩ 6 (-7),
 CN ⟨3433,3438,-12216,40161,-12219,-3530,-23282,-23269,-3577,21525,-93853,36211,-93927,21511,-2715,-2713⟩ ⟨-2242,-2252,11685,-46441,11644,8741,17732,18017,8777,0,107978,-84057,108872,-129,2303,2302⟩ 6 (-7),
 CN ⟨3660,3666,-11293,40537,-11296,-6099,-23113,-23093,-6154,15609,-95028,38574,-95095,15580,-2700,-2698⟩ ⟨-2480,-2582,11098,-45809,11358,9025,19140,19319,9086,0,107116,-76922,107859,-894,2329,2361⟩ 6 (-7),
 CN ⟨3777,3784,-10791,40735,-10792,-7330,-23144,-23120,-7393,12757,-95753,39431,-95816,12714,-2691,-2689⟩ ⟨-2720,-2799,10776,-45374,10960,9423,20087,20278,9488,0,106513,-71969,107238,-671,2366,2390⟩ 6 (-7),
 CN ⟨3638,3648,-11170,40794,-11169,-5757,-23583,-23561,-5826,16269,-96353,38268,-96415,16218,-2685,-2683⟩ ⟨-2868,-2947,10296,-44947,10481,9554,21115,21295,9625,0,105970,-66453,106651,-652,2378,2402⟩ 6 (-7),
 CN ⟨3508,3520,-11317,40825,-11314,-4950,-23607,-23551,-5034,17644,-96569,38423,-96485,17517,-2669,-2667⟩ ⟨-2955,-3051,10071,-44727,10310,9652,21645,21802,9729,0,105708,-63761,106350,-785,2387,2417⟩ 6 (-7),
 CN ⟨3371,3384,-11146,40819,-11142,-4377,-23755,-23697,-4464,17834,-96661,38105,-96570,17699,-2635,-2634⟩ ⟨-3060,-3155,9872,-44507,10107,9802,22162,22315,9882,0,105443,-61117,106065,-764,2401,2431⟩ 6 (-7),
 CN ⟨3503,3510,-10074,40920,-10073,-6639,-23517,-23453,-6710,11642,-96797,39590,-96700,11520,-2601,-2598⟩ ⟨-2451,-2516,11961,-43893,12097,1693,24517,24695,1771,-18579,105201,-50118,105841,-19068,2414,2433⟩ 6 (-7),
 CN ⟨3101,3074,-4631,38995,-4594,-2789,-31494,-31457,-2688,11634,-95330,0,-95319,11637,-2284,-2276⟩ ⟨-2956,-3036,8619,-39741,8751,2053,26654,26658,2181,-17145,94166,-21931,94298,-17461,2446,2468⟩ 7 (-8),
 CN ⟨3440,3487,-1432,28088,-1427,0,-31531,-31612,-205,13419,-54788,-65647,-54890,13204,-2509,-2520⟩ ⟨7143,7194,0,-26825,-237,-20040,12274,12387,-19929,-89,42659,-62310,42101,740,-284,-301⟩ 7 (-8),
 CN ⟨-9097,-9086,12385,36845,12232,32629,-31836,-31588,32790,-10293,-85433,0,-84402,-9666,692,684⟩ ⟨-7050,-6944,-11648,-27402,-11844,8390,44541,44318,7728,1531,64708,101288,64828,1322,2483,2455⟩ 2 (-3),
 CN ⟨-9128,-9061,12388,36856,12172,32628,-31617,-31421,32475,-10312,-85470,0,-84038,-9750,700,679⟩ ⟨-7022,-6931,-11605,-27506,-11787,8442,44297,44082,7851,1825,64838,100201,64948,1665,2483,2459⟩ 2 (-3),
 CN ⟨-9171,-9013,12439,36870,12020,32537,-31219,-31070,31887,-10741,-86067,0,-82778,-9617,713,668⟩ ⟨-6989,-6887,-11484,-27688,-11676,8464,43945,43737,7858,2025,65097,98636,65217,1890,2490,2464⟩ 2 (-3),
 CN ⟨-9288,-9014,12620,36895,12017,32255,-30638,-30670,31406,-11320,-84858,0,-83162,-10247,754,670⟩ ⟨-7022,-6955,-11657,-28395,-11740,8694,43882,43696,8225,3206,67069,98049,66570,2723,2527,2511⟩ 2 (-3),
 CI ⟨680713,682830,-4732956,-800112,-4845890,-5000000,-4919736,-5000000,-5000000,3133425,-5000000,5000000,-5000000,3470608,-107323,-112860⟩,
 CN ⟨8319,8338,8934,36162,8716,-13529,-67169,-67551,-13930,-41,-108647,-128808,-109096,0,-2501,-2511⟩ ⟨-1643,-1642,16656,-50124,16660,9784,9150,9337,9716,307,114293,-134853,114884,0,2362,2361⟩ 2 (-3),
 CN ⟨7985,7836,8212,37650,8303,-12384,-64538,-65004,-12392,629,-112383,-124639,-113389,0,-2527,-2492⟩ ⟨-6354,-6239,-5048,-35542,-5133,16065,38463,38551,15769,15314,88963,41963,89044,15303,2531,2506⟩ 2 (-3),
 CN ⟨6723,6691,9448,37398,9350,-8989,-62963,-63292,-9171,256,-109813,-123656,-110760,0,-2246,-2242⟩ ⟨-6082,-5932,-4265,-34910,-4412,10107,42728,42808,9689,1343,90031,59716,90406,1482,2534,2499⟩ 2 (-3),
 CN ⟨6113,6136,8050,37613,7907,-8268,-58254,-58519,-8550,180,-107153,-106109,-108034,0,-2204,-2212⟩ ⟨-5918,-5781,-3365,-35578,-3492,9710,43173,43233,9311,-85,92790,57665,93124,0,2523,2492⟩ 2 (-3),
 CN ⟨6036,6020,7817,37638,7748,-8135,-57583,-57879,-8357,330,-106783,-103722,-107639,0,-2201,-2199⟩ ⟨-5882,-5748,-3154,-35740,-3279,9754,43030,43088,9358,-82,93247,56312,93577,0,2522,2491⟩ 2 (-3),
 CN ⟨5965,5948,7577,37677,7511,-8092,-56889,-57178,-8303,320,-106441,-101030,-107282,0,-2200,-2198⟩ ⟨-5849,-5716,-2949,-35904,-3075,9832,42870,42926,9439,0,93696,54888,94025,84,2521,2489⟩ 2 (-3),
 CN ⟨3226,3364,-839,38789,-1211,-6012,-33239,-33220,-6312,0,-95537,-9097,-95128,865,-2109,-2150⟩ ⟨-4948,-4890,1977,-39060,1957,10723,36895,36887,10468,253,99894,16930,99823,0,2483,2471⟩ 1 (-2),
 CN ⟨-64,-62,-15266,34076,-15240,1825,-3934,-3864,1750,-4380,-64251,121667,-63999,-4688,-2397,-2396⟩ ⟨-48596,-48907,1299,-28113,789,126981,64135,62761,126394,334,63008,297413,61453,0,12011,12069⟩ 6 (-7),
 CN ⟨-62,-76,-15186,34057,-15159,2756,-4981,-4903,2760,0,-64141,112011,-63907,-217,-2393,-2389⟩ ⟨-46021,-46313,-470,-28112,-897,118206,64646,63404,117721,470,64739,289561,62906,0,11427,11483⟩ 6 (-7)
]
def certs_d7_88_2:List Cert:=[
 CN ⟨-52,-66,-15188,34387,-15159,1891,-4381,-4317,1902,0,-64039,110251,-63869,-190,-2387,-2382⟩ ⟨-7943,-8120,-13469,-28487,-13806,8709,50293,49763,9496,0,70967,124741,69252,1606,2655,2674⟩ 6 (-7),
 CN ⟨179,171,-18849,40071,-18819,-2821,0,365,-2933,18591,-70547,89904,-69556,17993,-2462,-2458⟩ ⟨-7687,-7888,-12921,-28482,-13205,8348,48577,48099,9277,0,69964,118130,68380,1692,2633,2659⟩ 6 (-7),
 CN ⟨245,235,-18032,39597,-17998,-3893,0,296,-3979,13899,-69595,91548,-68811,13387,-2443,-2438⟩ ⟨-7557,-7771,-12303,-29185,-12546,11916,43957,43511,12898,8560,69171,98158,67674,10225,2620,2651⟩ 6 (-7),
 CN ⟨731,712,-17010,39364,-16976,-7306,321,550,-7346,6209,-68999,94000,-68412,5807,-2491,-2484⟩ ⟨-7507,-7510,-11991,-31721,-12088,25781,31537,31159,25447,41776,68667,41903,67483,41328,2546,2544⟩ 6 (-7),
 CI ⟨1145815,1141682,-200733,-120733,-204075,-5000000,-263819,-279121,-5000000,-3390880,957256,-5000000,956222,-3403525,-214127,-213636⟩,
 CN ⟨5377,5401,-637,38023,-602,192,-48544,-48591,0,26166,-102791,-68127,-102935,25800,-2584,-2587⟩ ⟨-1770,-1885,15970,-43495,16504,207,17086,17136,0,-22877,98657,-77490,99171,-24692,2481,2531⟩ 6 (-7),
 CN ⟨5175,5193,-1041,38178,-999,170,-47078,-47125,0,25368,-102350,-61854,-102476,25008,-2562,-2563⟩ ⟨-1954,-2060,15706,-43181,16205,206,18207,18250,0,-23619,98554,-72438,99012,-25338,2508,2555⟩ 6 (-7),
 CN ⟨3831,3784,-7137,39886,-6929,-2267,-32234,-32298,-2358,19718,-98896,2646,-98810,18987,-2547,-2529⟩ ⟨-2087,-2191,15390,-43040,15875,669,18718,18761,476,-22884,98511,-70077,98945,-24552,2520,2565⟩ 6 (-7),
 CN ⟨3318,3263,-8754,40178,-8525,-928,-29468,-29530,-1000,21953,-98214,14896,-98086,21187,-2521,-2499⟩ ⟨-2229,-2331,15010,-42890,15481,1176,19297,19339,998,-22015,98489,-67391,98898,-23627,2530,2574⟩ 6 (-7),
 CN ⟨3233,3179,-8566,40111,-8344,-210,-29977,-30039,-281,22812,-98324,12907,-98204,22067,-2497,-2477⟩ ⟨-2364,-2464,14628,-42743,15084,1653,19868,19910,1489,-21178,98466,-64701,98851,-22736,2539,2582⟩ 6 (-7),
 CN ⟨3937,3921,-5122,40715,-5073,-9658,-29355,-29279,-9658,185,-100072,18925,-99931,0,-2418,-2411⟩ ⟨-4306,-4310,4080,-39349,4141,7375,34421,34451,7316,-6643,98783,7066,98894,-6907,2462,2466⟩ 7 (-8),
 CI ⟨-965822,-952675,2095367,-369758,2110165,4249306,2288212,2176809,4215622,-10843,5000000,-5000000,5000000,-122880,161447,154041⟩,
 CI ⟨-895215,-892110,2578454,-437820,2579083,5000000,2305648,2320899,5000000,1173818,5000000,-5000000,5000000,1188012,148502,148246⟩,
 CI ⟨-901448,-897441,2715801,-356971,2712624,5000000,2467846,2483120,5000000,838827,5000000,-5000000,5000000,864150,148008,147382⟩,
 CI ⟨-904083,-899070,2853991,-273239,2846578,5000000,2636209,2651644,5000000,509634,5000000,-5000000,5000000,547470,146316,145286⟩,
 CI ⟨751077,385068,-2240052,-533219,-1291372,2009509,-1486066,-2623732,2691954,5000000,257189,5000000,-3113846,4086525,-316796,-195671⟩,
 CI ⟨653277,553533,-1997016,-527756,-1798563,2335538,-1987074,-2294126,2593311,5000000,-1112125,5000000,-1949266,5000000,-287188,-258228⟩,
 CI ⟨628797,578145,-1974873,-480498,-1869929,2289113,-1943024,-2114403,2416994,5000000,-1308454,5000000,-1739747,5000000,-279830,-265307⟩,
 CI ⟨-1035634,-1019531,170981,-567924,230052,5000000,-390771,-257379,5000000,2285714,239641,5000000,496052,2138319,179223,178238⟩,
 CN ⟨7031,7417,9457,35040,9004,-9206,-57357,-57436,-10628,0,-99497,-113356,-98508,212,-2427,-2519⟩ ⟨-3470,-3527,14455,-44403,14663,13358,13957,13975,13326,691,99633,-91619,99844,0,2719,2740⟩ 2 (-3),
 CN ⟨6899,7227,7825,35374,7475,-9843,-54575,-54645,-11067,0,-98725,-99686,-98032,31,-2446,-2523⟩ ⟨-3240,-3267,11300,-43402,11428,11348,18626,18658,11300,474,99513,-67191,99655,0,2540,2552⟩ 2 (-3),
 CN ⟨6851,7149,7170,35516,6862,-10093,-53460,-53530,-11221,25,-98456,-94311,-97871,0,-2458,-2527⟩ ⟨-3244,-3263,10207,-42976,10310,10846,20441,20476,10799,401,99427,-58244,99549,0,2493,2502⟩ 2 (-3),
 CN ⟨4756,4756,-3223,39757,-3223,-10845,-33120,-33120,-10845,0,-98805,-783,-98805,0,-2495,-2495⟩ ⟨-5056,-4962,1881,-38879,1788,10899,36864,36859,10541,80,98858,17867,98982,0,2501,2479⟩ 1 (-2),
 CI ⟨-837330,-811072,-673676,515781,-704360,4997733,4389754,4143048,5000000,5000000,5000000,-5000000,4988241,5000000,-87748,-107371⟩,
 CN ⟨37,29,0,-19838,94,-10325,-13348,-13213,-10503,3099,101534,108345,101861,2717,936,950⟩ ⟨2146,2206,-488,6486,-561,2257,12605,12573,2151,0,-58384,-100572,-58830,0,-860,-878⟩ 1 (-2),
 CN ⟨45,36,0,-19742,82,-10342,-13326,-13188,-10495,3021,101184,108068,101500,2699,930,944⟩ ⟨1737,1796,-511,8303,-582,3689,12757,12727,3586,0,-63827,-100165,-64275,0,-851,-868⟩ 1 (-2),
 CN ⟨22,0,148,-19277,188,-10285,-13449,-13307,-10330,2508,99602,106996,99904,2423,921,936⟩ ⟨1293,1351,-539,10282,-610,5245,12930,12900,5145,0,-69749,-99748,-70198,0,-841,-859⟩ 1 (-2),
 CN ⟨24,16,0,-19362,70,-10228,-13285,-13138,-10368,2887,99921,107459,100210,2610,917,931⟩ ⟨811,867,-573,12446,-642,6939,13122,13093,6843,0,-76222,-99341,-76672,0,-832,-849⟩ 1 (-2),
 CN ⟨2,0,228,-18860,309,-10166,-13524,-13372,-10345,2256,98153,105878,98428,1906,909,923⟩ ⟨285,347,-597,14826,-639,8796,13307,13277,8646,0,-83355,-99086,-83805,-138,-823,-840⟩ 1 (-2),
 CN ⟨0,7,997,-17933,1030,-10327,-14310,-14162,-10482,169,94713,101684,94941,0,903,912⟩ ⟨-297,-237,-643,17469,-686,10843,13548,13520,10703,0,-91247,-98706,-91697,-124,-815,-831⟩ 1 (-2)
]
def certs_d7_88_3:List Cert:=[
 CN ⟨-22,-23,1003,-17878,1006,-10297,-14227,-14073,-10380,0,94565,101887,94780,0,905,914⟩ ⟨-767,-708,0,20242,-38,12325,13041,13012,12185,-1778,-100044,-101847,-100495,-1917,-806,-822⟩ 1 (-2),
 CN ⟨-249,-247,958,-16754,957,-9471,-14092,-13935,-9560,0,91149,102007,91348,0,903,912⟩ ⟨-1459,-1407,0,23573,-16,14795,13235,13199,14658,-1914,-110064,-102026,-110533,-2114,-803,-817⟩ 1 (-2),
 CI ⟨-608605,-635516,125502,-899745,279628,5000000,-2680253,-2888488,5000000,1526913,-1064554,5000000,-1667237,1286801,121929,134246⟩,
 CN ⟨5230,5243,-29,37780,0,-4208,-44396,-44462,-4340,14043,-99705,-51246,-99848,13789,-2480,-2482⟩ ⟨-2031,-2126,12833,-44186,13327,8806,13771,13821,8577,0,98358,-88762,98822,-1713,2373,2418⟩ 6 (-7),
 CN ⟨5365,5377,0,38438,25,-8595,-40870,-40859,-8735,4285,-99466,-35796,-99469,4005,-2493,-2493⟩ ⟨-3395,-3478,8487,-42023,8823,9921,23685,23718,9819,0,98920,-44558,99285,-1116,2451,2485⟩ 6 (-7),
 CN ⟨3947,3956,-5777,40605,-5773,-9866,-27749,-27606,-9976,200,-98036,23197,-97825,0,-2466,-2461⟩ ⟨-3513,-3591,8312,-41876,8629,10096,24079,24112,10000,0,98733,-42396,99078,-1056,2469,2501⟩ 6 (-7),
 CN ⟨2991,3000,-9683,42398,-9608,-9623,-21370,-21222,-9761,404,-99934,55961,-99638,0,-2427,-2421⟩ ⟨-4953,-4962,2978,-39499,3013,11257,34407,34433,11234,0,98886,7936,98948,-140,2531,2535⟩ 7 (-8),
 CI ⟨-412046,-435318,3449536,2078030,3564893,5000000,542119,451568,5000000,2719966,-4996716,-5000000,-5000000,2340446,77023,82123⟩,
 CI ⟨-863932,-865476,2700030,247730,2720325,5000000,3888115,3867559,5000000,1177804,5000000,-5000000,5000000,1112145,94875,94751⟩,
 CI ⟨-950725,-950969,3304112,266953,3316572,5000000,3789362,3780259,5000000,-621734,5000000,-5000000,5000000,-657411,133585,133450⟩,
 CI ⟨-931293,-931559,3410177,379345,3421884,5000000,4024688,4015152,5000000,-880652,5000000,-5000000,5000000,-914886,121564,121402⟩,
 CI ⟨-908658,-908969,3518279,499589,3529245,5000000,4277528,4267592,5000000,-1137310,5000000,-5000000,5000000,-1170128,108152,107973⟩,
 CI ⟨-882506,-882885,3629446,628636,3639665,5000000,4549997,4539739,5000000,-1392952,5000000,-5000000,5000000,-1424314,93232,93046⟩,
 CI ⟨-868178,-868373,3687857,696689,3696942,5000000,4694617,4683249,5000000,-1524377,5000000,-5000000,5000000,-1552074,85282,84981⟩,
 CI ⟨-852714,-852967,3748304,767277,3757026,5000000,4844341,4832994,5000000,-1656671,5000000,-5000000,5000000,-1683674,76898,76610⟩,
 CI ⟨-835958,-836397,3810306,840762,3818953,5000000,5000000,4989366,5000000,-1788341,4999447,-5000000,5000000,-1815558,68009,67804⟩,
 CI ⟨396165,409617,-306794,-2192274,-275956,5000000,-5000000,-5000000,4906693,2295510,-413562,5000000,-404745,2099821,-155903,-157183⟩,
 CN ⟨6649,6952,7193,35593,6876,-9602,-52540,-52603,-10712,0,-98187,-92319,-97606,26,-2443,-2514⟩ ⟨-3866,-3895,8637,-41972,8731,11274,23410,23434,11298,326,98544,-43569,98519,0,2567,2576⟩ 2 (-3),
 CN ⟨5838,6072,1786,37739,1469,-10684,-42766,-42830,-11461,0,-98492,-46431,-98044,312,-2499,-2558⟩ ⟨-3512,-3540,9180,-42259,9271,10820,22148,22173,10840,319,98573,-49199,98560,0,2513,2522⟩ 2 (-3),
 CN ⟨5777,6002,1549,37824,1244,-10664,-42309,-42373,-11409,0,-98477,-44181,-98058,299,-2496,-2552⟩ ⟨-3794,-3794,7636,-41617,7685,10677,24989,25021,10629,235,98499,-35653,98549,0,2507,2509⟩ 2 (-3),
 CN ⟨5019,5049,-1777,39073,-1799,-10725,-36701,-36690,-10812,2,-99214,-15444,-99165,0,-2476,-2483⟩ ⟨-5013,-4863,1404,-38775,1168,10209,37197,37155,9766,-355,98536,19736,98698,0,2479,2440⟩ 1 (-2),
 CI ⟨-275934,-274714,744274,-1755552,763354,5000000,-4012934,-4040684,5000000,-716794,-590411,5000000,-675056,-724802,56541,57013⟩,
 CN ⟨4119,4096,-6647,41010,-6636,-11137,-26827,-26752,-11019,0,-98419,26949,-98225,49,-2525,-2519⟩ ⟨-3788,-3848,7115,-41411,7321,10435,26220,26242,10395,0,98951,-31682,99149,-616,2469,2492⟩ 6 (-7),
 CN ⟨4155,4130,-5821,40657,-5806,-10664,-28374,-28300,-10536,0,-98478,20699,-98293,55,-2496,-2490⟩ ⟨-4086,-4143,6477,-41105,6656,10875,27604,27626,10850,0,98951,-24826,99139,-527,2502,2524⟩ 6 (-7),
 CN ⟨4265,4168,-5210,40373,-4949,-10231,-29948,-29900,-10117,652,-98796,14321,-98509,0,-2493,-2461⟩ ⟨-4293,-4337,5960,-40869,6084,11143,28600,28644,11142,0,98914,-19503,99031,-371,2524,2541⟩ 6 (-7),
 CI ⟨-5000000,-5000000,-5000000,-4092121,-5000000,-1705105,-5000000,-5000000,-1753705,-5000000,-4856791,5000000,-5000000,-5000000,1198936,1202232⟩
]
def ct78:List Cert:=certs_d7_88_0 ++ certs_d7_88_1 ++ certs_d7_88_2 ++ certs_d7_88_3
def st78:List (Bool × ℕ × ℕ):=rleSteps [(T,144,6,0),(T,150,22,1),(T,172,14,2),(T,186,6,3),(T,192,3,4),(T,195,2,5),(T,197,1,6),(F,149,3,7),(F,152,25,8),(F,177,15,9),(F,192,8,10),(F,200,5,11),(F,205,4,12),(F,209,4,13),(F,213,1,14),(F,214,2,15),(F,216,2,16),(F,218,1,17),(T,74,1,18),(T,75,2,19),(T,77,1,20),(T,78,1,21),(T,79,1,22),(T,80,1,23),(T,95,1,24),(T,142,1,25),(T,143,1,26),(T,198,6,27),(T,204,5,28),(T,209,4,29),(T,213,1,30),(F,65,1,31),(F,66,4,32),(F,79,4,33),(F,83,6,34),(F,89,5,35),(F,94,5,36),(F,99,3,37),(F,102,2,38),(F,104,2,39),(F,106,1,40),(F,107,1,41),(F,108,1,42),(F,109,1,43),(F,148,1,44),(F,219,1,17),(F,220,2,45),(T,55,1,46),(T,56,2,47),(T,58,3,48),(T,61,5,49),(T,68,6,50),(T,81,5,51),(T,86,5,52),(T,91,3,53),(T,94,1,24),(T,96,2,24),(T,98,1,54),(T,99,1,55),(T,100,1,56),(T,141,1,57),(T,214,2,30),(F,38,2,58),(F,40,2,59),(F,42,6,60),(F,48,6,61),(F,54,6,62),(F,60,5,63),(F,70,4,50),(F,74,4,64),(F,78,1,33),(F,110,2,65),(F,112,1,66),(F,113,1,67),(F,114,1,68),(F,115,1,69),(F,144,4,70),(F,222,2,45),(F,224,3,71),(F,227,2,72),(F,229,2,73),(F,231,1,74),(T,25,1,75),(T,26,1,76),(T,27,1,77),(T,28,27,78),(T,66,2,64),(T,101,1,55),(T,102,8,79),(T,110,3,80),(T,113,1,81),(T,136,5,82),(T,216,14,71),(T,230,2,83),(T,232,1,84),(T,233,1,85),(T,234,1,86),(T,235,1,87),(T,236,1,88),(T,237,1,89),(T,238,1,90),(T,239,1,91),(F,20,18,92),(F,116,5,93),(F,121,2,94),(F,123,2,95),(F,140,4,96),(F,232,4,83),(F,236,3,97),(F,239,1,98),(F,240,2,99),(F,242,2,100),(F,244,2,101),(F,246,1,102),(F,247,1,103),(F,248,1,104),(F,249,1,105),(T,11,14,106),(T,114,1,79),(T,115,4,107),(T,119,1,108),(T,120,1,109),(T,132,4,110),(T,240,8,105),(T,248,1,104),(T,249,1,105),(F,7,13,111),(F,125,2,112),(F,127,2,113),(F,129,3,114),(F,132,8,115),(F,250,6,105)]
def q_d5_q3:List ℤ:=[-6948,-29594,77381,16455,-184310,10000]
def q_d5_q5:List ℤ:=[-5795,-19876,71139,0,-200000,7307]
def q_d4_q1:List ℤ:=[-6153,-32358,71735,21910,-143691,10000]
def q_d7_88:List ℤ:=[6092,-88924,-200000,-200000,-200000,10000]
end S4D.PartD

namespace S4D.PartD
open OMA.S_arxiv_2609_31689 Finset S4D.Base S4D.Engine
noncomputable def dd4d {d:ℕ} (hd:4<=d)
   (X:Finset (Fin d->O)) (hc:X.card=d*(d+3)/2+2)
   (h:IsSphericalFourDesign X) :
   DDt (Fin d->O) d (d*(d+3)/2+2) (d*(d+3)/2):=by
 classical
 have hcomp:=S4D.Base.complement (by omega) hc h
 let u:=Classical.choose hcomp
 have hcomp1:=Classical.choose_spec hcomp
 let v:=Classical.choose hcomp1
 have hcomp2:=Classical.choose_spec hcomp1
 have huv:∀ x ∈ X,u x^2+v x^2=1:=hcomp2.1
 have hpair:∀ x ∈ X,∀ y ∈ X,y≠x ->
     (1+((d:O)+2)*dotProduct x y)^2*(d:O) =
       (d:O)*(d+3) - 4*((d:O)+2)*(u x*u y+v x*v y):=hcomp2.2.1
 let θ : (Fin d->O)->O:=fun x =>
   if hx:x ∈ X then Classical.choose (exAng (huv x hx)) else 0
 have hθ_cos:∀ x ∈ X,Real.cos (θ x)=u x:=fun x hx=>by
   dsimp only [θ];rw [dif_pos hx];exact (Classical.choose_spec (exAng (huv x hx))).1
 have hθ_sin:∀ x ∈ X,Real.sin (θ x)=v x:=fun x hx=>by
   dsimp only [θ];rw [dif_pos hx];exact (Classical.choose_spec (exAng (huv x hx))).2
 let sgn:(Fin d->O)->(Fin d->O)->ℤ:=fun x y =>
   if 1+((d:O)+2)*dotProduct x y < 0 then -1 else 1
 have hK_pos:(0:O) < ((d*(d+3)/2:ℕ):O):=by
   have:28<=d*(d+3):=by nlinarith
   have:14<=d*(d+3)/2:=by omega
   positivity
 refine
   { X:=X
     hN:=rfl
     hK:=by omega
     hcard:=hc
     aFun:=dotProduct
     sgn:=sgn
     θ := θ
     ha_symm:=S4D.Base.ip_comm
     hsgn_symm:=fun x y=>by dsimp only [sgn];rw [S4D.Base.ip_comm]
     hsgn_pm:=fun x _ y _=>by dsimp only [sgn];split_ifs <;> simp
     ha_eq:=fun x hx y hy hne => ?_
     hgram:=fun x hx y hy z hz=>S4D.Base.gram_nonneg h hx hy hz
     hmom2:=fun x hx y hy hne k => ?_
     hmom1:=fun x hx => ?_ }
 . have hd_pos:(0:O) < d:=by positivity
   have hd2_pos:(0:O) < (d:O)+2:=by positivity
   have hcos:u x*u y+v x*v y=Real.cos (θ y - θ x):=by
     rw [Real.cos_sub,hθ_cos y hy,hθ_cos x hx,hθ_sin y hy,hθ_sin x hx];ring
   have hsq:(1+((d:O)+2)*dotProduct x y)^2 =
       ((d:O)+3) - (4*((d:O)+2)/d)*Real.cos (θ y - θ x):=by
     have hp:=hpair x hx y hy hne
     rw [hcos] at hp
     have hdiv:=congrArg (fun z=>z/(d:O)) hp
     rw [mul_div_cancel_right₀ _ hd_pos.ne'] at hdiv
     rw [hdiv];field_simp
   have hsqrt : |1+((d:O)+2)*dotProduct x y| =
       Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos (θ y - θ x)):=by
     rw [<- hsq,Real.sqrt_sq_eq_abs]
   dsimp only [sgn];unfold fFun
   split_ifs with hlt
   . rw [abs_of_neg hlt] at hsqrt
     simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
     rw [<- hsqrt];field_simp;ring
   . rw [abs_of_nonneg (not_lt.mp hlt)] at hsqrt
     simp only [Int.cast_one,one_mul]
     rw [<- hsqrt];field_simp;ring
 . have hsum_erase:∀ f:(Fin d->O)->O,
       ∑ z ∈ (X.erase x).erase y,f z=(∑ z ∈ X,f z) - f x - f y:=by
     intro f
     have h1:=Finset.sum_erase_add (X.erase x) f (Finset.mem_erase.mpr ⟨hne,hy⟩)
     have h2:=Finset.sum_erase_add X f hx
     linarith
   rw [hsum_erase]
   unfold mVal
   rw [mul_div_cancel₀ _ hK_pos.ne']
   have hxx:dotProduct x x=1:=S4D.Base.ip_self h hx
   have hyy:dotProduct y y=1:=S4D.Base.ip_self h hy
   have hxy:dotProduct y x=dotProduct x y:=S4D.Base.ip_comm y x
   fin_cases k <;>
     simp only [mVl,mPm,mQm,muVal,pow_zero,pow_one,mul_one,one_mul,hxx,hyy,hxy,
       mul_zero,zero_sub]
   . rw [S4D.Base.ip_one h x];ring
   . rw [S4D.Base.ip_one h y];ring
   . have:=S4D.Base.ip_two h x x
     simp_rw [sq,this,hxx,hc];ring
   . have:=S4D.Base.ip_two h x y
     rw [this,hxy,hc];ring
   . have:=S4D.Base.ip_two h y y
     simp_rw [sq,this,hyy,hc];ring
   . rw [S4D.Base.ip_three h x];ring
   . rw [S4D.Base.mixed21 h x y];ring
   . have h21:∑ z ∈ X,dotProduct x z*dotProduct y z^2=0:=by
       simpa only [mul_comm] using S4D.Base.mixed21 h y x
     rw [h21];ring
   . rw [S4D.Base.ip_three h y];ring
   . rw [S4D.Base.ip_four h hx,hc];ring
   . rw [S4D.Base.mixed31 h hx y,hxy,hc];ring
   . rw [S4D.Base.mixed22 h hx hy,hc];ring
   . have h13:∑ z ∈ X,dotProduct x z*dotProduct y z^3 =
         3*((X.card:O)/((d:O)*(d+2)))*dotProduct x y:=by
       simpa only [mul_comm] using S4D.Base.mixed31 h hy x
     rw [h13,hc];ring
   . rw [S4D.Base.ip_four h hy,hc];ring
 . obtain ⟨_,h1,h2,h3,h4⟩:=S4D.Base.erMm h hx
   rw [hc] at h2 h4
   exact ⟨h1,h2,h3,h4⟩
lemma rsEq {d:ℕ} (hd:4<=d)
   (X:Finset (Fin d->O)) (hc:X.card=d*(d+3)/2+2)
   (h:IsSphericalFourDesign X) {x:Fin d->O} (hx:x ∈ X) :
   rSm (dd4d hd X hc h) x =
     ((d*(d+3)/2+1:ℕ):ℤ) - 2*((∑ z ∈ X,S4D.Base.nMk d x z:ℕ):ℤ):=by
 classical
 unfold rSm
 have h1:∀ z ∈ X.erase x,
     (dd4d hd X hc h).sgn x z=1 - 2*(S4D.Base.nMk d x z:ℤ):=by
   intro z _
   dsimp only [dd4d,S4D.Base.nMk]
   split_ifs <;> norm_num
 have heq:∑ z ∈ (dd4d hd X hc h).X.erase x,
     (dd4d hd X hc h).sgn x z =
     ∑ z ∈ X.erase x,((1:ℤ) - 2*(S4D.Base.nMk d x z:ℤ)) :=
   Finset.sum_congr rfl h1
 rw [heq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_erase_of_mem hx,hc,
   show d*(d+3)/2+2 - 1=d*(d+3)/2+1 by omega,nsmul_eq_mul,mul_one,
   <- Finset.mul_sum]
 have hneg:∑ z ∈ X.erase x,(S4D.Base.nMk d x z:ℤ)=((∑ z ∈ X,S4D.Base.nMk d x z:ℕ):ℤ):=by
   have hR:=S4D.Base.nMse h hx
   have hN:∑ z ∈ X.erase x,S4D.Base.nMk d x z=∑ z ∈ X,S4D.Base.nMk d x z:=by
     exact_mod_cast hR
   rw [<- hN,Nat.cast_sum]
 rw [hneg]
noncomputable def mkDB {d:ℕ} (hd:4<=d) {uNeg uPos v:O}
   (huN0:0<=uNeg) (huN1:uNeg<=1) (huP0:0<=uPos) (huP1:uPos<=1) (hv0:0<=v)
   (hRadMax:(d:O)+3+4*((d:O)+2)/(d:O)<=(uNeg*((d:O)+2) - 1)^2)
   (hRadMaxP:(d:O)+3+4*((d:O)+2)/(d:O)<=(uPos*((d:O)+2)+1)^2)
   (hV:(4*((d:O)+2)/(d:O))^2 <=
     (2*((d:O)+2)*v)^2*((d:O)+3 - 4*((d:O)+2)/(d:O)))
   (huN_big:1<=uNeg*((d:O)+2)) :
   DBd d:=by
 have hd_pos:(0:O) < d:=by positivity
 have hd2_pos:(0:O) < (d:O)+2:=by positivity
 have hrad_le:∀ t:O,Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t) <=
     Real.sqrt ((d:O)+3+4*((d:O)+2)/d):=fun t=>by
   apply Real.sqrt_le_sqrt
   have hB:0<=4*((d:O)+2)/d:=by positivity
   nlinarith [Real.neg_one_le_cos t]
 have hv_bd:(4*((d:O)+2)/d) /
     (2*((d:O)+2)*Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d))<=v:=by
   have hmin_pos:0 < ((d:O)+3) - 4*((d:O)+2)/d:=by
     have h4:(4:O)<=d:=by exact_mod_cast hd
     rw [sub_pos,div_lt_iff₀ hd_pos];nlinarith
   have hsq_pos:0 < Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d):=Real.sqrt_pos.mpr hmin_pos
   rw [div_le_iff₀ (by positivity)]
   have hsq:(4*((d:O)+2)/d)^2 <=
       (v*(2*((d:O)+2)*Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d)))^2:=by
     rw [mul_pow,mul_pow,Real.sq_sqrt hmin_pos.le];linarith only [hV,
       show v^2*((2*((d:O)+2))^2*(((d:O)+3) - 4*((d:O)+2)/d)) =
         (2*((d:O)+2)*v)^2*(((d:O)+3) - 4*((d:O)+2)/d) by ring]
   have hnn1:0<=4*((d:O)+2)/d:=by positivity
   have hnn2:0<=v*(2*((d:O)+2)*Real.sqrt (((d:O)+3) - 4*((d:O)+2)/d)):=by positivity
   nlinarith only [hsq,hnn1,hnn2]
 refine
   { uNeg:=uNeg,uPos:=uPos,v:=v
     huNeg_nn:=huN0,huNeg_le:=huN1,huPos_nn:=huP0,huPos_le:=huP1,hv_nn:=hv0
     hfNeg:=fun t => ?_
     hfPos:=fun t => ?_
     hf1:=fun e he t=>le_trans (abs_fFun'_le hd (by rcases he with rfl | rfl <;> norm_num) t) hv_bd
     hf2:=fun e he t=>le_trans (abs_fFun''_le hd (by rcases he with rfl | rfl <;> norm_num) t) hv_bd }
 . rw [abs_of_nonpos (fFun_neg_nonpos hd t)]
   unfold fFun
   have hsq1:Real.sqrt ((d:O)+3+4*((d:O)+2)/d)<=uNeg*((d:O)+2) - 1 :=
     Real.sqrt_le_iff.mpr ⟨by linarith only [huN_big],hRadMax⟩
   have h1:=le_trans (hrad_le t) hsq1
   have heq : -((-1*Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t) - 1)/((d:O)+2)) =
       (Real.sqrt (((d:O)+3) - (4*((d:O)+2)/d)*Real.cos t)+1)/((d:O)+2):=by ring
   rw [heq,div_le_iff₀ hd2_pos];linarith only [h1]
 . rw [abs_of_nonneg (fFun_pos_nonneg hd t)]
   unfold fFun
   have hsq1:Real.sqrt ((d:O)+3+4*((d:O)+2)/d)<=uPos*((d:O)+2)+1 :=
     Real.sqrt_le_iff.mpr ⟨by positivity,hRadMaxP⟩
   have h1:=le_trans (hrad_le t) hsq1
   rw [one_mul,div_le_iff₀ hd2_pos];linarith only [h1]
def sCC (cut M_half:ℕ) (steps:List (Bool × ℕ × ℕ)):Bool :=
 (List.range (M_half - cut)).all fun i=>steps.any fun s=>s.1&&decide (s.2.1=cut+i)
lemma sCCm {cut M_half:ℕ} {steps:List (Bool × ℕ × ℕ)}
   (hok:sCC cut M_half steps=true) {a0:ℕ} (h1:cut<=a0) (h2:a0 < M_half) :
   ∃ ci:ℕ,(true,a0,ci) ∈ steps:=by
 unfold sCC at hok
 have hi:a0 - cut ∈ List.range (M_half - cut):=List.mem_range.mpr (by omega)
 have hany:=List.all_eq_true.mp hok (a0 - cut) hi
 obtain ⟨⟨isNeg,b,ci⟩,hmem,hb⟩:=List.any_eq_true.mp hany
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
 rcases hb with ⟨rfl,hb2⟩
 exact ⟨ci,by rwa [show b=a0 by omega] at hmem⟩
def cutMask (cut M_half:ℕ):List Bool :=
 List.replicate cut true ++ List.replicate (M_half - cut) false
lemma cMs {α : Type} [DecidableEq α] {d N K M_half:ℕ} (hM:0 < M_half)
   (D:DDt α d N K) {cut:ℕ} (hcut:cut<=M_half) {x : α} (_hx:x ∈ D.X)
   (hkill:∀ z ∈ D.X.erase x,D.sgn x z = -1->∀ a0,cut<=a0->a0 < M_half ->
     ¬ iCl M_half a0 (D.θ z - D.θ x)/\¬ iCl M_half (2*M_half - 1 - a0) (D.θ z - D.θ x)) :
   (cutMask cut M_half).length=M_half/\(List.replicate M_half true).length=M_half /\
   ∀ z ∈ D.X.erase x,∀ a0,a0 < M_half ->
     ∀ (hn:a0 < (cutMask cut M_half).length) (hp:a0 < (List.replicate M_half true).length),
     (iCl M_half a0 (D.θ z - D.θ x)\/iCl M_half a0 (-(D.θ z - D.θ x))) ->
     (if D.sgn x z = -1 then (cutMask cut M_half)[a0]'hn
      else (List.replicate M_half true)[a0]'hp)=true:=by
 refine ⟨by unfold cutMask;simp;omega,List.length_replicate,fun z hz a0 ha0 hn hp hcell => ?_⟩
 split_ifs with hs
 . have hlt:a0 < cut:=by
     by_contra hge
     have hge':cut<=a0:=not_lt.mp hge
     have hk:=hkill z hz hs a0 hge' ha0
     rcases hcell with hc1 | hc2
     . exact hk.1 hc1
     . have hneg:=inCell_neg hM (by omega:a0 < 2*M_half) hc2
       rw [neg_neg] at hneg
       exact hk.2 hneg
   unfold cutMask at hn ⊢
   rw [List.getElem_append_left (by simp;omega)]
   simp
 . simp
noncomputable def dB5:DBd 5 :=
 mkDB (d:=5) (by omega) (uNeg:=670/1000) (uPos:=385/1000) (v:=260/1000)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma d5_ftbl_ok:checkFTbl 5 998795456205172 998795456205173 49067674327405 49067674327427 fNeg5 fPos5=true:=by decide +kernel
lemma d5_err_ok:cETQ 5 22 20 64 670 385 260 errTbl5=true:=by decide +kernel
lemma d5_1pt_err_ok:c1EQ 64 670 385 260 e1ptN5 e1ptP5=true:=by decide +kernel
lemma d5_fmaxN:fNeg5.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d5_fmaxP:fPos5.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d5_cov33:sCC 44 64 st51=true:=by decide +kernel
lemma d5_cov35:sCC 44 64 st52=true:=by decide +kernel
lemma d5_cov55:sCC 36 64 st53=true:=by decide +kernel
lemma d5_q3_ok:c1K 5 22 64 3 fNeg5 fPos5 (cutMask 44 64) (List.replicate 64 true) q_d5_q3 e1ptN5 e1ptP5=true:=by decide +kernel
lemma d5_q5_ok:c1K 5 22 64 5 fNeg5 fPos5 (cutMask 36 64) (List.replicate 64 true) q_d5_q5 e1ptN5 e1ptP5=true:=by decide +kernel
lemma d5_33_len:st51.length<=20:=by decide +kernel
lemma d5_35_len:st52.length<=20:=by decide +kernel
lemma d5_55_len:st53.length<=28:=by decide +kernel
lemma d5_33_ok:csf 5 22 20 64 3 3 errTbl5 fNeg5 fPos5 ct51 st51 0 20=true:=by decide +kernel
lemma d5_35_ok:csf 5 22 20 64 3 5 errTbl5 fNeg5 fPos5 ct52 st52 0 20=true:=by decide +kernel
lemma d5_55_ok:csf 5 22 20 64 5 5 errTbl5 fNeg5 fPos5 ct53 st53 0 28=true:=by decide +kernel
theorem exclude_five (X:Finset (Fin 5->O)) (hc:X.card=22):¬ IsSphericalFourDesign X:=by
 intro h
 classical
 let D:=dd4d (by omega) X hc h
 have hcs:=pi_div_64_cs
 have hft:VFT 5 64 fNeg5 fPos5:=vFTc (by omega) dB5
   ⟨by simpa using hcs.1,by simpa using hcs.2.1⟩
   ⟨by simpa using hcs.2.2.1,by simpa using hcs.2.2.2⟩ rfl rfl d5_fmaxN d5_fmaxP d5_ftbl_ok
 have het:VET 5 22 20 64 dB5 errTbl5 :=
   cETQs (by norm_num [dB5,mkDB])
     (by norm_num [dB5,mkDB]) (by norm_num [dB5,mkDB]) d5_err_ok
 have hδ1:delta 64<=1:=by
   have:=dApp (M_half:=64) (by omega);linarith
 have hvd:dB5.v*delta 64<=1/10:=by
   have:=dApp (M_half:=64) (by omega)
   have hv:dB5.v=260/1000:=rfl
   rw [hv];linarith
 have hrow_cases:∀ x ∈ X,rSm D x=3\/rSm D x=5:=fun x hx=>by
   have hrc:=rsEq (by omega) X hc h hx
   rcases S4D.Base.nC5 X hc h hx with h8 | h9
   . right;rw [hrc,h8];norm_num
   . left;rw [hrc,h9];norm_num
 have hno3:∀ x ∈ X,rSm D x≠3:=by
   intro x hx hr3
   have hkill:∀ z ∈ D.X.erase x,D.sgn x z = -1->∀ a0,44<=a0->a0 < 64 ->
       ¬ iCl 64 a0 (D.θ z - D.θ x)/\¬ iCl 64 (2*64 - 1 - a0) (D.θ z - D.θ x):=by
     intro z hz hs a0 h1 h2
     have hzX:=Finset.mem_of_mem_erase hz
     have hzx:=Finset.ne_of_mem_erase hz
     rcases hrow_cases z hzX with hzr3 | hzr5
     . obtain ⟨ci,hmem⟩:=sCCm d5_cov33 h1 h2
       exact csfS (by omega) (by omega) dB5 hvd hδ1 D hft het d5_33_len d5_33_ok hmem hx hzX hzx hr3 hzr3 hs
     . obtain ⟨ci,hmem⟩:=sCCm d5_cov35 h1 h2
       exact csfS (by omega) (by omega) dB5 hvd hδ1 D hft het d5_35_len d5_35_ok hmem hx hzX hzx hr3 hzr5 hs
   exact c1Ks (by omega) (by omega) dB5
     (by norm_num [dB5,mkDB]) (by norm_num [dB5,mkDB])
     (by norm_num [dB5,mkDB]) D hft hx hr3
     (cMs (by omega) D (by omega) hx hkill) d5_1pt_err_ok d5_q3_ok
 have hall5:∀ x ∈ X,rSm D x=5:=fun x hx=>(hrow_cases x hx).resolve_left (hno3 x hx)
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0 < X.card)
 have hkill5:∀ z ∈ D.X.erase x,D.sgn x z = -1->∀ a0,36<=a0->a0 < 64 ->
     ¬ iCl 64 a0 (D.θ z - D.θ x)/\¬ iCl 64 (2*64 - 1 - a0) (D.θ z - D.θ x):=by
   intro z hz hs a0 h1 h2
   obtain ⟨ci,hmem⟩:=sCCm d5_cov55 h1 h2
   exact csfS (by omega) (by omega) dB5 hvd hδ1 D hft het d5_55_len d5_55_ok hmem hx
     (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz) (hall5 x hx) (hall5 z (Finset.mem_of_mem_erase hz)) hs
 exact c1Ks (by omega) (by omega) dB5
   (by norm_num [dB5,mkDB]) (by norm_num [dB5,mkDB])
   (by norm_num [dB5,mkDB]) D hft hx (hall5 x hx)
   (cMs (by omega) D (by omega) hx hkill5) d5_1pt_err_ok d5_q5_ok
noncomputable def dB4:DBd 4 :=
 mkDB (d:=4) (by omega) (uNeg:=768/1000) (uPos:=435/1000) (v:=500/1000)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma d4_ftbl_ok:checkFTbl 4 999866137909561 999866137909562 16361731626473 16361731626535 fNeg4 fPos4=true:=by decide +kernel
lemma d4_err_ok:cETQ 4 16 14 192 768 435 500 errTbl4=true:=by decide +kernel
lemma d4_1pt_err_ok:c1EQ 192 768 435 500 e1ptN4 e1ptP4=true:=by decide +kernel
lemma d4_fmaxN:fNeg4.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d4_fmaxP:fPos4.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d4_fN_len:fNeg4.length=193:=by decide +kernel
lemma d4_fP_len:fPos4.length=193:=by decide +kernel
lemma d4_cov11:sCC 129 192 st41=true:=by decide +kernel
lemma d4_cov13:sCC 129 192 st42=true:=by decide +kernel
lemma d4_q1_ok:c1K 4 16 192 1 fNeg4 fPos4 (cutMask 129 192) (List.replicate 192 true) q_d4_q1 e1ptN4 e1ptP4=true:=by decide +kernel
lemma d4_11_len:st41.length<=63:=by decide +kernel
lemma d4_13_len:st42.length<=63:=by decide +kernel
lemma d4_33_len:st43.length<=384:=by decide +kernel
lemma d4_33_fin:cFET 192 st43=true:=by decide +kernel
abbrev s411:=csf 4 16 14 192 1 1 errTbl4 fNeg4 fPos4 ct41 st41
abbrev s413:=csf 4 16 14 192 1 3 errTbl4 fNeg4 fPos4 ct42 st42
abbrev c433:=rCU 4 16 14 192 3 errTbl4 fNeg4 fPos4 ct43 st43
set_option maxHeartbeats 4000000 in
lemma d4_11_ok:s411 0 63=true:=by
 have hc:ChOk s411 0 [3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63]:=by
   repeat refine ⟨by decide,by decide +kernel,?_⟩
   trivial
 exact cOkS [6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63] 0 3 hc.1 hc.2.1 hc.2.2
set_option maxHeartbeats 4000000 in
lemma d4_13_ok:s413 0 63=true:=by
 have hc:ChOk s413 0 [3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63]:=by
   repeat refine ⟨by decide,by decide +kernel,?_⟩
   trivial
 exact cOkS [6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63] 0 3 hc.1 hc.2.1 hc.2.2
set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
lemma a0:ChOk c433 0 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,34,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,127,129,131,133,135,137,139,141,143,146,149,152,155,158,161,164,167,170,173,176,179,182,185,188,191,194,197,200,203,206,209,212,215,218,221,224,227,230,233,236,239,242,245,248,251,255,259,263,267,271,275,279,283,287,291,295,299,303,307,311,315,320,326,332,338,344,350,356,362,368,374,380,384]:=by
 repeat refine ⟨by decide,by decide +kernel,?_⟩
 trivial
theorem exclude_four (X:Finset (Fin 4->O)) (hc:X.card=16):¬ IsSphericalFourDesign X:=by
 intro h
 classical
 let D:=dd4d (by omega) X hc h
 have hcs:=pi_div_192_cs
 have hft:VFT 4 192 fNeg4 fPos4:=vFTc (by omega) dB4
   ⟨by simpa using hcs.1,by simpa using hcs.2.1⟩
   ⟨by simpa using hcs.2.2.1,by simpa using hcs.2.2.2⟩ d4_fN_len d4_fP_len d4_fmaxN d4_fmaxP d4_ftbl_ok
 have het:VET 4 16 14 192 dB4 errTbl4 :=
   cETQs (by norm_num [dB4,mkDB])
     (by norm_num [dB4,mkDB]) (by norm_num [dB4,mkDB]) d4_err_ok
 have hδ1:delta 192<=1:=by have:=dApp (M_half:=192) (by omega);linarith
 have hvd:dB4.v*delta 192<=1/10:=by
   have:=dApp (M_half:=192) (by omega)
   have hv:dB4.v=500/1000:=rfl
   rw [hv];linarith
 have hrow_cases:∀ x ∈ X,rSm D x=1\/rSm D x=3:=fun x hx=>by
   have hrc:=rsEq (by omega) X hc h hx
   rcases S4D.Base.nC4 X hc h hx with h6 | h7
   . right;rw [hrc,h6];norm_num
   . left;rw [hrc,h7];norm_num
 have hno1:∀ x ∈ X,rSm D x≠1:=by
   intro x hx hr1
   have hkill:∀ z ∈ D.X.erase x,D.sgn x z = -1->∀ a0,129<=a0->a0 < 192 ->
       ¬ iCl 192 a0 (D.θ z - D.θ x)/\¬ iCl 192 (2*192 - 1 - a0) (D.θ z - D.θ x):=by
     intro z hz hs a0 h1 h2
     have hzX:=Finset.mem_of_mem_erase hz
     have hzx:=Finset.ne_of_mem_erase hz
     rcases hrow_cases z hzX with hzr1 | hzr3
     . obtain ⟨ci,hmem⟩:=sCCm d4_cov11 h1 h2
       exact csfS (by omega) (by omega) dB4 hvd hδ1 D hft het d4_11_len d4_11_ok hmem hx hzX hzx hr1 hzr1 hs
     . obtain ⟨ci,hmem⟩:=sCCm d4_cov13 h1 h2
       exact csfS (by omega) (by omega) dB4 hvd hδ1 D hft het d4_13_len d4_13_ok hmem hx hzX hzx hr1 hzr3 hs
   exact c1Ks (by omega) (by omega) dB4
     (by norm_num [dB4,mkDB]) (by norm_num [dB4,mkDB])
     (by norm_num [dB4,mkDB]) D hft hx hr1
     (cMs (by omega) D (by omega) hx hkill) d4_1pt_err_ok d4_q1_ok
 have hall3:∀ x ∈ X,rSm D x=3:=fun x hx=>(hrow_cases x hx).resolve_left (hno1 x hx)
 let sc {lo:ℕ} {bs:List ℕ} (hi:ℕ)
     (hp:VAll D 192
       ((akT (st43.take lo) (MT.full 8) (MT.full 8)).1.toFullSymm 192)
       ((akT (st43.take lo) (MT.full 8) (MT.full 8)).2.toFullSymm 192))
     (hc:ChOk c433 lo bs) (he:chEd lo bs=hi) :
     VAll D 192
       ((akT (st43.take hi) (MT.full 8) (MT.full 8)).1.toFullSymm 192)
       ((akT (st43.take hi) (MT.full 8) (MT.full 8)).2.toFullSymm 192) :=
   he ▸ cOkC (by omega) (by omega) (by omega) dB4 hvd hδ1 D hft het hall3 bs lo hp hc
 have h:VAll D 192
     ((akT (st43.take 0) (MT.full 8) (MT.full 8)).1.toFullSymm 192)
     ((akT (st43.take 0) (MT.full 8) (MT.full 8)).2.toFullSymm 192) :=
   vAFt (by omega) D
 have h:=sc 384 h a0 rfl
 exact fETs (by omega) (by omega) D d4_33_len h d4_33_fin
noncomputable def dB7:DBd 7 :=
 mkDB (d:=7) (by omega) (uNeg:=544/1000) (uPos:=322/1000) (v:=130/1000)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma d7_ftbl_ok:checkFTbl 7 999924701839144 999924701839145 12271538285682 12271538285765 fNeg7 fPos7=true:=by decide +kernel
lemma d7_err_ok:cETQ 7 37 35 256 544 322 130 errTbl7=true:=by decide +kernel
lemma d7_1pt_err_ok:c1EQ 256 544 322 130 e1ptN7 e1ptP7=true:=by decide +kernel
lemma d7_fmaxN:fNeg7.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d7_fmaxP:fPos7.all (fun x=>decide (x<=Q))=true:=by decide +kernel
lemma d7_fN_len:fNeg7.length=257:=by decide +kernel
lemma d7_fP_len:fPos7.length=257:=by decide +kernel
lemma d7_88_len:st78.length<=477:=by decide +kernel
lemma d7_88_fin:cF1T 7 37 256 8 fNeg7 fPos7 st78 q_d7_88 e1ptN7 e1ptP7=true:=by decide +kernel
abbrev c788:=rCU 7 37 35 256 8 errTbl7 fNeg7 fPos7 ct78 st78
set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
lemma b0:ChOk c788 0 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161]:=by
 repeat refine ⟨by decide,by decide +kernel,?_⟩
 trivial
set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
lemma b1:ChOk c788 161 [162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,203,205,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,257,259,261,263,265,266,267,268,269,270,271,272,273,274,275,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,336,339,342,345,348,351,353,355,357,359,362,365,368,371,374,377,379,381,383,385,387,389,392,395,398,401,404,407,410,413,416,419,422,424,427,430,433,436,439,442,446,450,454,457,460,463,467,471,475,477]:=by
 repeat refine ⟨by decide,by decide +kernel,?_⟩
 trivial
theorem exclude_seven (X:Finset (Fin 7->O)) (hc:X.card=37):¬ IsSphericalFourDesign X:=by
 intro h
 classical
 let D:=dd4d (by omega) X hc h
 have hcs:=pi_div_256_cs
 have hft:VFT 7 256 fNeg7 fPos7:=vFTc (by omega) dB7
   ⟨by simpa using hcs.1,by simpa using hcs.2.1⟩
   ⟨by simpa using hcs.2.2.1,by simpa using hcs.2.2.2⟩ d7_fN_len d7_fP_len d7_fmaxN d7_fmaxP d7_ftbl_ok
 have het:VET 7 37 35 256 dB7 errTbl7 :=
   cETQs (by norm_num [dB7,mkDB])
     (by norm_num [dB7,mkDB]) (by norm_num [dB7,mkDB]) d7_err_ok
 have hδ1:delta 256<=1:=by have:=dApp (M_half:=256) (by omega);linarith
 have hvd:dB7.v*delta 256<=1/10:=by
   have:=dApp (M_half:=256) (by omega)
   have hv:dB7.v=130/1000:=rfl
   rw [hv];linarith
 have hall8:∀ x ∈ X,rSm D x=8:=fun x hx=>by
   have hrc:=rsEq (by omega) X hc h hx
   rw [hrc,S4D.Base.nC7 X hc h hx];norm_num
 let sc {lo:ℕ} {bs:List ℕ} (hi:ℕ)
     (hp:VAll D 256
       ((akT (st78.take lo) (MT.full 8) (MT.full 8)).1.toFullSymm 256)
       ((akT (st78.take lo) (MT.full 8) (MT.full 8)).2.toFullSymm 256))
     (hc:ChOk c788 lo bs) (he:chEd lo bs=hi) :
     VAll D 256
       ((akT (st78.take hi) (MT.full 8) (MT.full 8)).1.toFullSymm 256)
       ((akT (st78.take hi) (MT.full 8) (MT.full 8)).2.toFullSymm 256) :=
   he ▸ cOkC (by omega) (by omega) (by omega) dB7 hvd hδ1 D hft het hall8 bs lo hp hc
 have h:VAll D 256
     ((akT (st78.take 0) (MT.full 8) (MT.full 8)).1.toFullSymm 256)
     ((akT (st78.take 0) (MT.full 8) (MT.full 8)).2.toFullSymm 256) :=
   vAFt (by omega) D
 have h:=sc 161 h b0 rfl
 have h:=sc 477 h b1 rfl
 exact f1Ts (by omega) (by omega) (by omega) dB7
   (by norm_num [dB7,mkDB]) (by norm_num [dB7,mkDB])
   (by norm_num [dB7,mkDB]) D hft hall8 d7_88_len h d7_1pt_err_ok d7_88_fin
end S4D.PartD

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31689.main := by
  intro d hd ⟨X, hc, h⟩
  by_cases h6 : d = 6
  · subst h6; exact S4D.Base.exclude_six X hc h
  by_cases h5 : d = 5
  · subst h5; exact S4D.PartD.exclude_five X hc h
  by_cases h4 : d = 4
  · subst h4; exact S4D.PartD.exclude_four X hc h
  by_cases h7 : d = 7
  · subst h7; exact S4D.PartD.exclude_seven X hc h
  by_cases hdet : 30 ≤ d ∨ d = 15 ∨ d = 16 ∨ d = 21 ∨ d = 23
  · obtain ⟨u, v, huv, hpair, _, _, _, _⟩ := S4D.Base.complement (by omega) hc h
    exact S4D.PartA.exclude_det d hdet X hc u v (fun x hx => S4D.Base.ip_self h hx) huv hpair
  · obtain ⟨u, v, huv, hpair, _, hZ0, hZ1, hZ2⟩ := S4D.Base.complement (by omega) hc h
    exact S4D.PartB.exclude_parity d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      X hc u v (fun x hx => S4D.Base.ip_self h hx) h.2.2.1 h.2.2.2.1 huv hpair hZ0 hZ1 hZ2
