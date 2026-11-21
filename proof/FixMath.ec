(* ==================================================================== *)
(* Probability facts for the proof of [lem:fixing-from-binding] (fixing *)
(* from binding).                                                       *)
(*                                                                      *)
(*  - a most likely valid opening exists (the selector E);              *)
(*  - with E that opening, b^2 <= d for one saved prefix, where b is    *)
(*    the probability of a valid opening other than E and d that of two *)
(*    independent continuations giving two different valid openings;    *)
(*  - (E[b])^2 <= E[b^2] over the prefix distribution (Jensen);         *)
(*  - (sum_l sqrt x_l)^2 <= Q * sum_l x_l (Cauchy-Schwarz).             *)
(* ==================================================================== *)
require import AllCore List Distr Finite StdRing StdOrder StdBigop.
require import RealFun RealSeries.
require RealExp.
require import JensensInf SquareConvex.
import RField RealOrder Bigreal BRA.

(* -------------------------------------------------------------------- *)
(* The weight of a valid opening y: the probability of the outcome g y. *)
op pw ['a 'b] (d : 'b distr) (g : 'a -> 'b) (valid : 'a -> bool) (y : 'a) : real =
  if valid y then mu1 d (g y) else 0%r.

lemma pw_ge0 ['a 'b] (d : 'b distr) g valid (y : 'a) : 0%r <= pw d g valid y.
proof. by rewrite /pw; case: (valid y). qed.

(* A finite nonempty list has an element of maximal weight.             *)
lemma list_max ['a] (f : 'a -> real) (l : 'a list) :
  l <> [] => exists y, y \in l /\ forall z, z \in l => f z <= f y.
proof.
elim: l => // x l ih _.
case: (l = []) => [->> | hl].
- by exists x => /= z ->.
have [y [hy hmax]] := ih hl.
case: (f x <= f y) => hxy.
- exists y; rewrite /= hy /= => z [->> // | /hmax //].
exists x => /= z [->> // | /hmax hz]; smt().
qed.

(* A most likely valid opening exists.                                  *)
lemma pw_argmax ['a 'b] (d : 'b distr) (g : 'a -> 'b) (valid : 'a -> bool) :
  injective g =>
  exists ys, forall y, pw d g valid y <= pw d g valid ys.
proof.
move=> hg.
case: (forall y, pw d g valid y = 0%r) => [h0 | ].
- by exists witness => y; rewrite h0 (h0 witness).
rewrite negb_forall /= => -[y0 hy0].
have he : 0%r < pw d g valid y0 by smt(pw_ge0).
pose S := fun y => pw d g valid y0 <= pw d g valid y.
have hfin : is_finite S.
- apply/negbNE/negP => hinf.
  have [s [[hsz hu] hsub]] := NfiniteP (floor (inv (pw d g valid y0)) + 1) S _ hinf.
  + smt(floor_gt invr_ge0).
  have hmu : (size s)%r * pw d g valid y0 <= mu d (mem (map g s)).
  + rewrite mu_mem_uniq; 1: by rewrite map_inj_in_uniq // => a b _ _; apply hg.
    rewrite big_map /(\o) /=.
    have -> : (size s)%r * pw d g valid y0 = big predT (fun _ => pw d g valid y0) s.
    * by rewrite Bigreal.sumr_const count_predT.
    apply ler_sum_seq => y hy _ /=.
    have := hsub y hy; rewrite /S /pw; case: (valid y) => //= hv.
    by have := pw_ge0 d g valid y0; smt().
  have := le1_mu d (mem (map g s)).
  have : inv (pw d g valid y0) < (size s)%r by smt(floor_gt).
  move=> hlt hle1.
  have : 1%r < (size s)%r * pw d g valid y0.
  + have h1 : inv (pw d g valid y0) * pw d g valid y0 = 1%r by field; smt().
    have := ltr_pmul2r (pw d g valid y0) he (inv (pw d g valid y0)) (size s)%r.
    smt().
  smt().
have hne : to_seq S <> [] by apply/negP => h; have := mem_to_seq S y0 hfin; rewrite h /S.
have [ys [hys hmax]] := list_max (pw d g valid) (to_seq S) hne.
exists ys => y.
case: (S y) => hSy.
- by apply hmax; rewrite mem_to_seq.
have : S ys by rewrite -(mem_to_seq S ys hfin).
by rewrite /S; smt().
qed.

(* -------------------------------------------------------------------- *)
(* b^2 <= d for a most likely opening e.                                *)
op gev ['a 'b] (g : 'a -> 'b) (valid : 'a -> bool) (e : 'a) (o : 'b) =
  exists y, o = g y /\ valid y /\ y <> e.

op gdiff ['a 'b] (g : 'a -> 'b) (valid : 'a -> bool) (o : 'b * 'b) =
  exists y1 y2, o.`1 = g y1 /\ o.`2 = g y2 /\ valid y1 /\ valid y2 /\ y1 <> y2.

lemma b2_le_d ['a 'b] (d : 'b distr) (g : 'a -> 'b) (valid : 'a -> bool) (e : 'a) :
  injective g =>
  (forall y, pw d g valid y <= pw d g valid e) =>
  (mu d (gev g valid e)) ^ 2 <= mu (d `*` d) (gdiff g valid).
proof.
move=> hg hmax.
case: (valid e) => hve; last first.
- (* no valid opening has positive weight *)
  have -> : mu d (gev g valid e) = 0%r.
  + apply/mu0_false => o ho; rewrite /gev; apply/negP => -[y [->> [hv _]]].
    have := hmax y; rewrite /pw hv hve /=.
    by move: ho; rewrite supportP; smt(ge0_mu).
  by rewrite expr2 /=; smt(ge0_mu).
pose P1 := fun (o : 'b * 'b) => gev g valid e o.`1 /\ gev g valid e o.`2 /\ o.`1 <> o.`2.
pose P2 := fun (o : 'b * 'b) => gev g valid e o.`1 /\ o.`2 = o.`1.
pose P3 := fun (o : 'b * 'b) => gev g valid e o.`1 /\ o.`2 = g e.
have hsq : (mu d (gev g valid e)) ^ 2 = mu (d `*` d) P1 + mu (d `*` d) P2.
- rewrite expr2 -dprodE.
  rewrite (mu_split _ _ (fun (o : 'b * 'b) => o.`2 = o.`1)) addrC.
  congr; apply mu_eq => -[o1 o2]; rewrite /predI /predC /P1 /P2 /=; smt().
have h23 : mu (d `*` d) P2 <= mu (d `*` d) P3.
- rewrite dprod_dlet; apply mu_dlet_le => o1 _ /=.
  rewrite !dmapE /(\o) /P2 /P3 /=.
  case: (gev g valid e o1) => hg1 /=; last by rewrite !mu0.
  have [y [->> [hvy hne]]] := hg1.
  have := hmax y; rewrite /pw hvy hve /= => hle.
  by move: hle; rewrite /mu1 /pred1.
have h13 : mu (d `*` d) P1 + mu (d `*` d) P3 <= mu (d `*` d) (gdiff g valid).
- rewrite -mu_disjoint.
  + move=> -[o1 o2]; rewrite /predI /pred0 /P1 /P3 /=.
    apply/negP => -[[_ [[y2 [->> [_ hy2]]] _]] [_ he2]].
    by apply hy2; apply hg.
  apply mu_le => -[o1 o2] _; rewrite /predU /P1 /P3 /gdiff /=.
  case=> [[[y1 [->> [hv1 _]]] [[y2 [->> [hv2 _]]] hne]] |
          [[y1 [->> [hv1 hne1]]] ->>]].
  + by exists y1 y2; rewrite hv1 hv2 /=; apply/negP => ->>.
  by exists y1 e; rewrite hv1 hve hne1.
smt().
qed.

(* -------------------------------------------------------------------- *)
(* Jensen: (E[b])^2 <= E[b^2] for 0 <= b <= 1 and a subdistribution.    *)
lemma E_sq_le ['a] (D : 'a distr) (b : 'a -> real) :
  (forall x, 0%r <= b x <= 1%r) =>
  (E D b) ^ 2 <= E D (fun x => b x ^ 2).
proof.
move=> hb.
have hs1 : summable (fun x => b x * mu1 D x).
- apply (summable_le_pos _ (mu1 D)); [apply summable_mu1 | smt(ge0_mu1)].
have hs2 : summable (fun x => b x ^ 2 * mu1 D x).
- apply (summable_le_pos _ (mu1 D)); [apply summable_mu1 | ].
  move=> x /=; have := hb x; have := ge0_mu1 D x; smt(expr2).
case: (weight D = 0%r) => hw0.
- have h0 : forall x, mu1 D x = 0%r by move=> x; smt(mu_le_weight ge0_mu1).
  rewrite /E.
  have -> : (fun x => b x * mu1 D x) = (fun _ => 0%r) by apply fun_ext => x; rewrite h0.
  by rewrite sum0 expr0z /=; apply ge0_sum => x /=; rewrite h0.
have hw : 0%r < weight D by smt(ge0_weight).
pose X := dscale D.
have hX : forall x, mu1 X x = mu1 D x / weight D by move=> x; rewrite /X dscale1E.
have hEX : forall f, E X f = E D f / weight D.
- move=> f; rewrite /E.
  have -> : (fun x => f x * mu1 X x) = (fun x => (f x * mu1 D x) * inv (weight D)).
  + by apply fun_ext => x; rewrite hX.
  by rewrite sumZr.
have hll : is_lossless X by apply dscale_ll; smt().
have hJ := Jensen_inf X b square 0%r 1%r 0%r 1%r hll _ _ square_convex _ _.
- apply (hasE_le _ _ (fun _ => 1%r)); [apply hasEC | smt()].
- apply (hasE_le _ _ (fun _ => 1%r)); [apply hasEC | ].
  move=> x; rewrite /(\o) /square /=; have := hb x; smt(expr2).
- move=> x hx; rewrite /square; smt(expr2).
- by move=> x _; apply hb.
move: hJ; rewrite !hEX /square /(\o) /=.
have hE2 : 0%r <= E D (fun x => b x ^ 2).
- apply ge0_sum => x /=; have := ge0_mu1 D x; smt(expr2).
have hw1 : weight D <= 1%r by apply le1_mu.
move=> hJ.
have : (E D b) ^ 2 <= weight D * E D (fun x => b x ^ 2).
- have hJ' : (E D b) ^ 2 / (weight D * weight D) <= E D (fun x => b x ^ 2) / weight D.
  + have <- : (E D b / weight D) ^ 2 = (E D b) ^ 2 / (weight D * weight D).
    * by rewrite !expr2; field; [exact hw0 | rewrite expr2 mulf_neq0].
    exact hJ.
  have hww : 0%r < weight D * weight D by smt().
  have hw2 : weight D ^ 2 <> 0%r by rewrite expr2 mulf_neq0.
  have := ler_pmul2r (weight D * weight D) hww ((E D b) ^ 2 / (weight D * weight D))
                     (E D (fun x => b x ^ 2) / weight D).
  rewrite hJ' /=.
  have -> : (E D b) ^ 2 / (weight D * weight D) * (weight D * weight D) = (E D b) ^ 2.
  + by field; smt().
  have -> : E D (fun x => b x ^ 2) / weight D * (weight D * weight D)
            = weight D * E D (fun x => b x ^ 2).
  + by field; smt().
  done.
smt().
qed.

(* -------------------------------------------------------------------- *)
(* Cauchy-Schwarz for a finite sum of square roots.                     *)
lemma sum_sqrt_le (x : int -> real) (q : int) :
  0 <= q => (forall i, 0%r <= x i) =>
  bigi predT (fun i => RealExp.sqrt (x i)) 1 (q + 1)
  <= RealExp.sqrt (q%r * bigi predT x 1 (q + 1)).
proof.
move=> hq hx.
pose a := fun i => RealExp.sqrt (x i).
have ha : forall i, 0%r <= a i by move=> i; apply RealExp.ge0_sqrt.
have hsq : forall i, a i * a i = x i.
- by move=> i; rewrite /a -RealExp.sqrtM 1,2:hx -expr2 RealExp.sqrtsq_ge0 // hx.
(* (sum a)^2 <= n * sum a^2, by induction on n *)
have hcs : forall n, 0 <= n =>
  (bigi predT a 1 (n + 1)) ^ 2 <= n%r * bigi predT x 1 (n + 1).
- elim => [|n hn ih].
  + by rewrite range_geq //= big_nil expr2.
  rewrite (big_int_recr (n + 1)) 1:/# (big_int_recr (n + 1) _ x) 1:/# /=.
  pose S := bigi predT a 1 (n + 1).
  pose Q := bigi predT x 1 (n + 1).
  have hcross : 2%r * S * a (n + 1) <= Q + n%r * x (n + 1).
  + have -> : Q = bigi predT (fun i => a i * a i) 1 (n + 1).
    * by apply eq_big_int => i _ /=; rewrite hsq.
    have -> : n%r * x (n + 1) = bigi predT (fun _ => x (n + 1)) 1 (n + 1).
    * by rewrite Bigreal.sumr_const count_predT size_range; smt().
    rewrite /S mulr_sumr mulr_suml -big_split.
    apply ler_sum => i _ /=.
    have := hsq (n + 1); have := ha i; have := ha (n + 1).
    smt().
  have : (S + a (n + 1)) ^ 2 = S ^ 2 + 2%r * S * a (n + 1) + x (n + 1).
  + by rewrite !expr2 -hsq; ring.
  smt().
have hsum : 0%r <= bigi predT x 1 (q + 1) by apply sumr_ge0 => i _; apply hx.
have hS : 0%r <= bigi predT a 1 (q + 1) by apply sumr_ge0 => i _; apply ha.
rewrite -(RealExp.sqrtsq_ge0 (bigi predT a 1 (q + 1))) //.
rewrite RealExp.sqrt_mono; 1: smt(expr2).
- by apply mulr_ge0 => //; smt().
by apply hcs.
qed.
