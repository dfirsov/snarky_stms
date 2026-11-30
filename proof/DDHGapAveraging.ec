(* Probability-level lifting for generated public descriptions. The map from
   the fixed-group theories to a uniform generated-group execution is external.
   Finite support models the paper's bounded-length group descriptions. *)
require import AllCore Distr Finite RealExp StdOrder.
import RealOrder.
require FixMath.

lemma expectation_le ['a] (d:'a distr) (f g:'a -> real) :
 hasE d f => hasE d g =>
 (forall x, x \in d => f x<=g x) => E d f<=E d g.
proof.
move=> hf hg hle.
have h := exp_ge0 d (fun x => g x-f x) _; first by move=> x hx; smt().
by rewrite Distr.expB // in h; smt().
qed.

lemma signed_gap_average ['a] (d:'a distr) (p err r z:'a -> real) (q:real) :
 is_finite (support d) =>
 (forall x, x \in d => p x<=err x+q*(r x-z x)) =>
 E d p<=E d err+q*(E d r-E d z).
proof.
move=> hf hp.
have h := expectation_le d p (fun x => err x+q*(r x-z x))
 (hasE_finite d p hf) (hasE_finite d _ hf) hp.
have he : forall f, hasE d f by move=> f; apply hasE_finite.
move: h; rewrite Distr.expD; first 2 by apply he.
rewrite expZ Distr.expB; first 2 by apply he.
done.
qed.

lemma absolute_gap_average ['a] (d:'a distr) (p err r z:'a -> real) (q:real) :
 is_finite (support d) => 0%r<=q =>
 (forall x, x \in d => p x<=err x+q*(r x-z x)) =>
 E d p<=E d err+q*`|E d r-E d z|.
proof.
move=> hf hq hp; have h := signed_gap_average d p err r z q hf hp.
smt(ler_norm).
qed.

lemma constant_error_average ['a] (d:'a distr) (p r z:'a -> real) (eps q:real) :
 is_finite (support d) => is_lossless d => 0%r<=q =>
 (forall x, x \in d => p x<=eps+q*(r x-z x)) =>
 E d p<=eps+q*`|E d r-E d z|.
proof.
move=> hf hl hq hp.
have h := absolute_gap_average d p (fun _ => eps) r z q hf hq hp.
by rewrite expC hl /= in h.
qed.

lemma sqrt_average ['a] (d:'a distr) (b:'a -> real) :
 (forall x, 0%r<=b x<=1%r) =>
 E d (fun x => sqrt(b x))<=sqrt(E d b).
proof.
move=> hb.
have hs : forall x, 0%r<=sqrt(b x)<=1%r.
+ move=> x; have hsq := sqsqrt (b x) _; first by have := hb x; smt().
  have hn := ge0_sqrt (b x); have hx := hb x; smt(RField.expr2).
have h := FixMath.E_sq_le d (fun x => sqrt(b x)) hs.
have hsq : E d (fun x => sqrt(b x)^2)=E d b.
+ apply eq_exp => x hx; apply sqsqrt; have := hb x; smt().
move: h; rewrite /= hsq => h.
have he : 0%r<=E d (fun x => sqrt(b x)) by apply exp_ge0; smt(ge0_sqrt).
have hb0 : 0%r<=E d b by apply exp_ge0; smt().
have hroot := sqrt_mono ((E d (fun x => sqrt(b x)))^2) (E d b) _ hb0; first by smt(RField.expr2).
by rewrite sqrtsq_ge0 // in hroot; smt().
qed.

lemma scaled_sqrt_average ['a] (d:'a distr) (b:'a -> real) (l:real) :
 0%r<=l => (forall x, 0%r<=b x<=1%r) =>
 E d (fun x => sqrt(l*b x))<=sqrt(l*E d b).
proof.
move=> hl hb.
have -> : E d (fun x => sqrt(l*b x)) = sqrt l * E d (fun x => sqrt(b x)).
+ rewrite -expZ; apply eq_exp => x hx; apply sqrtM => //; have := hb x; smt().
have hb0 : 0%r<=E d b by apply exp_ge0; smt().
rewrite sqrtM //.
have h := sqrt_average d b hb; have := ge0_sqrt l; smt().
qed.

(* The shape needed by SchnorrSTMSFinal: two independently oriented DDH
   reductions and the commitment-binding square-root term. Other failure
   probabilities and fixed numerical errors are collected in err. *)
lemma composed_gap_average ['a] (d:'a distr)
 (p err b ra za rp zp:'a -> real) (l qa qp:real) :
 is_finite (support d) => 0%r<=l => 0%r<=qa => 0%r<=qp =>
 (forall x, 0%r<=b x<=1%r) =>
 (forall x, x \in d =>
  p x<=err x+sqrt(l*b x)+qa*(ra x-za x)+qp*(rp x-zp x)) =>
 E d p<=E d err+sqrt(l*E d b)
          +qa*`|E d ra-E d za|+qp*`|E d rp-E d zp|.
proof.
move=> hf hl ha hp hb hbound.
have he : forall f, hasE d f by move=> f; apply hasE_finite.
have h := expectation_le d p
 (fun x => err x+sqrt(l*b x)+qa*(ra x-za x)+qp*(rp x-zp x))
 (he _) (he _) hbound.
have hea : E d (fun x => qa*(ra x-za x))=qa*(E d ra-E d za).
+ rewrite expZ Distr.expB; first 2 by apply he.
  done.
have hep : E d (fun x => qp*(rp x-zp x))=qp*(E d rp-E d zp).
+ rewrite expZ Distr.expB; first 2 by apply he.
  done.
move: h; rewrite !Distr.expD; 1..6: by apply he.
rewrite hea hep => h.
have hs := scaled_sqrt_average d b l hl hb.
smt(ler_norm).
qed.
