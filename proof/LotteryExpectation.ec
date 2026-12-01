(* Lottery scores are bounded, so no finite-support hypothesis on the
   auxiliary oracle is needed for either averaging argument. *)
require import AllCore Distr RealSeries RealExp StdOrder.
require DDHGapAveraging.
import RealOrder RField.

lemma bounded_score ['a] (d:'a distr) (p:'a->real) :
 (forall x, 0%r <= p x <= 1%r) => hasE d p.
proof.
move=> hp; apply (hasE_le d p (fun _=>1%r) (hasEC d 1%r)) => x /=.
have := hp x; by rewrite !ger0_norm; smt().
qed.

lemma integrable_add ['a] (d:'a distr) (p q:'a->real) :
 hasE d p => hasE d q => hasE d (fun x=>p x+q x).
proof.
move=> hp hq; rewrite /hasE.
have -> : (fun x => (p x+q x)*mu1 d x) = (fun x => p x*mu1 d x+q x*mu1 d x)
 by apply fun_ext => x; ring.
exact (summableD _ _ hp hq).
qed.

lemma score_zero ['a] (d:'a distr) (p:'a->real) x :
 (forall z, 0%r <= p z <= 1%r) => E d p=0%r => x \in d => p x=0%r.
proof.
move=> hp; rewrite /E (sump_eq0P (fun z => p z * mu1 d z)) /=.
+ move=> z; apply mulr_ge0; [have := hp z; smt() | apply ge0_mu1].
+ exact (bounded_score d p hp).
by move=> h; have := h x; rewrite mulf_eq0 supportP; smt().
qed.

lemma lottery_average ['a] (d:'a distr) (p leading can predict:'a->real) (c tail:real) :
 is_lossless d => (forall x, 0%r<=p x<=1%r) => hasE d leading =>
 (forall x, 0%r<=can x<=1%r) => (forall x, 0%r<=predict x<=1%r) =>
 (forall x, x\in d => p x<=leading x+can x+c*predict x+tail) =>
 E d p<=E d leading+E d can+c*E d predict+tail.
proof.
move=> hl hp h1 hc hr hb.
have h2 := bounded_score d can hc.
have h3 := hasEZ d predict c (bounded_score d predict hr).
have h12 := integrable_add d leading can h1 h2.
have h123 := integrable_add d (fun x=>leading x+can x) (fun x=>c*predict x) h12 h3.
have e := in_ler_exp d p (fun x=>leading x+can x+c*predict x+tail) (bounded_score d p hp)
 (integrable_add d (fun x=>leading x+can x+c*predict x) (fun _=>tail) h123 (hasEC d tail)) hb.
move: e; rewrite (Distr.expD d (fun x=>leading x+can x+c*predict x) (fun _=>tail) h123 (hasEC d tail))
 (Distr.expD d (fun x=>leading x+can x) (fun x=>c*predict x) h12 h3)
 (Distr.expD d leading can h1 h2) expZ expC hl /=.
done.
qed.

lemma binding_average ['a] (d:'a distr) (p binding can predict:'a->real) (q c tail:real) :
 is_lossless d => 0%r<=q => (forall x, 0%r<=p x<=1%r) => (forall x, 0%r<=binding x<=1%r) =>
 (forall x, 0%r<=can x<=1%r) => (forall x, 0%r<=predict x<=1%r) =>
 (forall x, x\in d => p x<=sqrt(q*binding x)+can x+c*predict x+tail) =>
 E d p<=sqrt(q*E d binding)+E d can+c*E d predict+tail.
proof.
move=> hl hq hp hb hc hr hle.
have hroot : hasE d (fun x=>sqrt(q*binding x)).
+ apply (hasE_le _ _ (fun _=>sqrt q) (hasEC d (sqrt q))) => x /=.
  rewrite !ger0_norm ?ge0_sqrt // sqrt_mono; have := hb x; smt().
have he := lottery_average d p (fun x=>sqrt(q*binding x)) can predict c tail hl hp hroot hc hr hle.
have hs := DDHGapAveraging.scaled_sqrt_average d binding q hq hb.
smt().
qed.
