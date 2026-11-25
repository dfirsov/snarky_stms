(* ==================================================================== *)
(* The lower Chernoff tail of the binomial distribution, and generic    *)
(* facts used to prove the coverage tail                                *)
(* ([eq:stms-honest-coverage-tail] and the product bound before it) in  *)
(* STMSCorr.                                                            *)
(* ==================================================================== *)
require import AllCore List Distr DBool DInterval DList RealExp StdOrder StdBigop.
require import LotteryCount.
import RealOrder Biased Bigreal.

(* -------------------------------------------------------------------- *)
(* Exponential bounds                                                   *)
(* -------------------------------------------------------------------- *)

(* 1 + x <= e^x for every real x.                                       *)
lemma exp_ge1D (x : real) : 1%r + x <= exp x.
proof. by have := le_ln_up (exp x) (exp_gt0 x); rewrite lnK /#. qed.

lemma exp_pow (a : real) (m : int) : 0 <= m => exp a ^ m = exp (m%r * a).
proof.
elim: m => [|m hm ih]; 1: by rewrite RField.expr0 (_ : 0%r * a = 0%r) 1:/# exp0.
rewrite RField.exprS // ih -expD; congr; rewrite fromintD; ring.
qed.

(* (1 + x)^m >= 1 + m x + m (m - 1)/2 x^2 for x >= 0.                   *)
lemma binom2 (x : real) (m : int) : 0%r <= x => 0 <= m =>
  1%r + m%r * x + m%r * (m%r - 1%r) / 2%r * (x * x) <= (1%r + x) ^ m.
proof.
move=> hx; elim: m => [|m hm ih]; 1: by rewrite RField.expr0.
rewrite RField.exprS // fromintD.
pose A := 1%r + m%r * x + m%r * (m%r - 1%r) / 2%r * (x * x).
have h1 : (1%r + x) * A <= (1%r + x) * (1%r + x) ^ m by apply ler_wpmul2l => /#.
have h2 : 0%r <= m%r * (m%r - 1%r) / 2%r * (x * (x * x)).
- have k1 : 0%r <= m%r * (m%r - 1%r).
  + case: (m = 0) => [->|?] /=; 1: done.
    by apply mulr_ge0; smt().
  have k2 : 0%r <= x * (x * x) by smt(mulr_ge0).
  have k3 : 0%r <= m%r * (m%r - 1%r) / 2%r by smt().
  by apply mulr_ge0.
have -> : 1%r + (m%r + 1%r) * x + (m%r + 1%r) * (m%r + 1%r - 1%r) / 2%r * (x * x)
        = (1%r + x) * A - m%r * (m%r - 1%r) / 2%r * (x * (x * x)) by rewrite /A; field.
smt().
qed.

(* e^l >= 1 + l + l^2/2 for l >= 0, from (1 + l/m)^m and the            *)
(* Archimedean property.                                                *)
lemma exp_quad (l : real) : 0%r <= l => 1%r + l + l * l / 2%r <= exp l.
proof.
move=> hl; rewrite lerNgt; apply/negP => hlt.
pose g := 1%r + l + l * l / 2%r - exp l.
have hg : 0%r < g by rewrite /g /#.
pose m := ceil (l * l / (2%r * g)) + 1.
have hc := ceil_ge (l * l / (2%r * g)).
have hll : 0%r <= l * l / (2%r * g) by apply divr_ge0; smt(mulr_ge0).
have hm : 1 <= m by rewrite /m; smt().
have hmr : 0%r < m%r by smt().
have hgap : l * l / (2%r * m%r) < g.
- rewrite ltr_pdivr_mulr 1:/#.
  have : l * l <= 2%r * g * (m%r - 1%r).
  + have := hc; rewrite ler_pdivr_mulr 1:/#; rewrite /m fromintD /#.
  smt().
have he : exp l = exp (l / m%r) ^ m by rewrite exp_pow 1:/#; congr; field; smt().
have h1 : (1%r + l / m%r) ^ m <= exp (l / m%r) ^ m.
- apply ler_pexp; 1: smt().
  have := exp_ge1D (l / m%r); have := divr_ge0 l m%r hl _; smt().
have h2 := binom2 (l / m%r) m _ _; 1,2: smt(divr_ge0).
have h3 : m%r * (l / m%r) = l by field; smt().
have h4 : m%r * (m%r - 1%r) / 2%r * (l / m%r * (l / m%r))
        = l * l / 2%r - l * l / (2%r * m%r) by field; smt().
have : 1%r + l + l * l / 2%r - l * l / (2%r * m%r) <= exp l by smt().
smt().
qed.

(* e^(-l) <= 1 - l + l^2/2 for l >= 0.                                  *)
lemma expN_quad (l : real) : 0%r <= l => exp (- l) <= 1%r - l + l * l / 2%r.
proof.
move=> hl; rewrite expN.
pose A := 1%r + l + l * l / 2%r.
pose B := 1%r - l + l * l / 2%r.
have hA : 0%r < A by rewrite /A; smt(mulr_ge0).
have hB : 0%r < B.
- have -> : B = (l - 1%r) * (l - 1%r) / 2%r + 1%r / 2%r by rewrite /B; field.
  smt(mulr_ge0).
have hAB : A * B = 1%r + (l * l) * (l * l) / 4%r by rewrite /A /B; field.
have h1 : inv (exp l) <= inv A by apply/(lef_pinv A (exp l) hA (exp_gt0 l)); apply exp_quad.
have h2 : inv A <= B.
- have hiA : 0%r <= inv A by smt(invr_gt0).
  have e1 : inv A * (A * B) = B by field; smt().
  have : inv A * 1%r <= inv A * (A * B) by apply ler_wpmul2l => //; smt(mulr_ge0).
  smt().
smt().
qed.

(* -------------------------------------------------------------------- *)
(* The lower binomial tail                                              *)
(* -------------------------------------------------------------------- *)

(* Markov's inequality on e^(-l X), by induction on the number of       *)
(* trials: Pr[Bin(m, p) < T] <= e^(l T) (1 - p + p e^(-l))^m.           *)
lemma bt_lower_mgf (p l : real) (m T : int) : 0 <= m => 0%r <= p <= 1%r => 0%r <= l =>
  1%r - bt m p T <= exp (l * T%r) * (1%r - p + p * exp (- l)) ^ m.
proof.
move=> hm hp hl; elim: m hm T => [|m hm ih] T.
- rewrite bt0 RField.expr0 /=; case: (T <= 0) => hT; 1: smt(exp_gt0).
  have := exp_ge1D (l * T%r); have : 0%r <= l * T%r by smt(mulr_ge0).
  smt().
rewrite bt_rec // RField.exprS //.
pose q := 1%r - p + p * exp (- l).
pose Q := q ^ m.
have hq : 0%r <= q by rewrite /q; smt(exp_gt0 mulr_ge0).
have hQ : 0%r <= Q by rewrite /Q RealOrder.expr_ge0.
have h1 := ih (T - 1); have h2 := ih T.
have hE : exp (l * (T - 1)%r) = exp (l * T%r) * exp (- l).
- by rewrite -expD; congr; rewrite fromintB; ring.
have g1 : p * (1%r - bt m p (T - 1)) <= p * (exp (l * T%r) * exp (- l) * Q).
- by apply ler_wpmul2l; smt().
have g2 : (1%r - p) * (1%r - bt m p T) <= (1%r - p) * (exp (l * T%r) * Q).
- by apply ler_wpmul2l; smt().
have -> : exp (l * T%r) * (q * Q)
        = p * (exp (l * T%r) * exp (- l) * Q) + (1%r - p) * (exp (l * T%r) * Q)
  by rewrite /q; ring.
smt().
qed.

(* Pr[Bin(m, p) < T] <= exp(-(b - T/m)^2/(2b) m) for 0 < b <= p and     *)
(* T/m < b: the lower Chernoff tail, with l = 1 - T/(m b) in the        *)
(* Markov bound above.                                                  *)
lemma binomial_lower_tail (m T : int) (p b : real) :
  1 <= m => 0%r < b => b <= p => p <= 1%r => T%r / m%r < b =>
  1%r - bt m p T <= exp (- ((b - T%r / m%r) ^ 2 / (2%r * b)) * m%r).
proof.
move=> hm hb hbp hp1 hT.
have hmr : 0%r < m%r by smt().
pose mu := m%r * b.
have hmu : 0%r < mu by rewrite /mu mulr_gt0.
have hTmu : T%r < mu.
- by have := hT; rewrite ltr_pdivr_mulr 1:// /mu /#.
pose l := (mu - T%r) / mu.
have hl : 0%r <= l by rewrite /l divr_ge0 /#.
have h1 := bt_lower_mgf p l m T _ _ hl; 1,2: smt().
pose c := 1%r - exp (- l).
have hc : 0%r <= c by rewrite /c; smt(exp_mono exp0).
have hcq : l - l * l / 2%r <= c by rewrite /c; smt(expN_quad).
(* the base of the power *)
have hq0 : 0%r <= 1%r - p + p * exp (- l) by smt(exp_gt0 mulr_ge0).
have hq1 : 1%r - p + p * exp (- l) <= exp (- (b * c)).
- have -> : 1%r - p + p * exp (- l) = 1%r - p * c by rewrite /c; ring.
  have : b * c <= p * c by apply ler_wpmul2r.
  smt(exp_ge1D).
have h2 : (1%r - p + p * exp (- l)) ^ m <= exp (- (b * c)) ^ m.
- by apply ler_pexp; smt().
rewrite exp_pow 1:/# in h2.
have h3 : exp (m%r * - (b * c)) <= exp (- (mu * (l - l * l / 2%r))).
- rewrite exp_mono /mu.
  have k1 : b * (l - l * l / 2%r) <= b * c by apply ler_wpmul2l; smt().
  have k2 : m%r * (b * (l - l * l / 2%r)) <= m%r * (b * c) by apply ler_wpmul2l; smt().
  smt().
have h4 : exp (l * T%r) * exp (- (mu * (l - l * l / 2%r)))
        = exp (- ((b - T%r / m%r) ^ 2 / (2%r * b)) * m%r).
- rewrite -expD; congr; rewrite /l /mu RField.expr2; field; smt().
have h5 : exp (l * T%r) * (1%r - p + p * exp (- l)) ^ m
       <= exp (l * T%r) * exp (- (mu * (l - l * l / 2%r))).
- apply ler_wpmul2l; 1: smt(exp_gt0).
  smt().
smt().
qed.

(* -------------------------------------------------------------------- *)
(* Products of numbers in [0, 1]                                        *)
(* -------------------------------------------------------------------- *)

lemma prod01 ['a] (F : 'a -> real) (s : 'a list) :
  (forall x, x \in s => 0%r <= F x <= 1%r) =>
  0%r <= BRM.big predT F s <= 1%r.
proof.
elim: s => [|x s ih] hs; 1: by rewrite BRM.big_nil.
rewrite BRM.big_consT /=.
have [h0 h1] := ih _; 1: by move=> y hy; apply hs; rewrite in_cons hy.
have [g0 g1] := hs x _; 1: done.
split; 1: by apply mulr_ge0.
by have := ler_pmul _ _ _ _ g0 h0 g1 h1.
qed.

(* Perturbing each factor of a product of numbers in [0, 1] by at most  *)
(* e changes the product by at most |s| e.                              *)
lemma prod_perturb ['a] (F G : 'a -> real) (e : real) (s : 'a list) :
  0%r <= e =>
  (forall x, x \in s => 0%r <= F x <= 1%r /\ 0%r <= G x <= 1%r /\ F x <= G x + e) =>
  BRM.big predT F s <= BRM.big predT G s + (size s)%r * e.
proof.
move=> he; elim: s => [|x s ih] hs; 1: by rewrite !BRM.big_nil.
rewrite !BRM.big_consT /=.
have hs' : forall y, y \in s =>
  0%r <= F y <= 1%r /\ 0%r <= G y <= 1%r /\ F y <= G y + e.
- by move=> y hy; apply hs; rewrite in_cons hy.
have hF := ih hs'.
have [hF0 hF1] := prod01 F s _; 1: by move=> y /hs' /#.
have [hG0 hG1] := prod01 G s _; 1: by move=> y /hs' /#.
have [[fx0 fx1] [[gx0 gx1] fxg]] := hs x _; 1: done.
have s0 : 0%r <= (size s)%r * e by smt(size_ge0 mulr_ge0).
have k1 : F x * BRM.big predT F s <= F x * (BRM.big predT G s + (size s)%r * e).
- by apply ler_wpmul2l.
have k2 : F x * ((size s)%r * e) <= (size s)%r * e.
- by have := ler_wpmul2r ((size s)%r * e) s0 (F x) 1%r fx1.
have k3 : F x * BRM.big predT G s <= (G x + e) * BRM.big predT G s.
- by apply ler_wpmul2r.
have k4 : e * BRM.big predT G s <= e by have := ler_wpmul2l e he _ _ hG1.
have -> : (1 + size s)%r = 1%r + (size s)%r by rewrite fromintD.
smt().
qed.

(* -------------------------------------------------------------------- *)
(* Lists of pairs                                                       *)
(* -------------------------------------------------------------------- *)

(* A list of independent pairs is a pair of independent lists.          *)
lemma dlist_dprod ['a 'b] (d1 : 'a distr) (d2 : 'b distr) (k : int) : 0 <= k =>
  dmap (dlist d1 k `*` dlist d2 k) (fun (p : 'a list * 'b list) => zip p.`1 p.`2)
  = dlist (d1 `*` d2) k.
proof.
move=> hk.
apply (dmap_bij _ _ _ (fun (ps : ('a * 'b) list) => (unzip1 ps, unzip2 ps))).
- move=> [xs ys]; rewrite supp_dprod /= !supp_dlist // => -[[sx ax] [sy ay]].
  split; 1: by rewrite size_zip /#.
  rewrite allP => -[x y] /= hxy; rewrite supp_dprod /=.
  move: ax ay; rewrite !allP => ax ay.
  have /mem_zip [hx hy] := hxy.
  by split; [apply ax | apply ay].
- move=> ps; rewrite supp_dlist // => -[hs _].
  rewrite dprod1E !dlist1E // !size_map hs /=.
  clear hs; elim: ps => [|[x y] ps ih] /=; 1: by rewrite !BRM.big_nil.
  rewrite !BRM.big_consT /= dprod1E ih; ring.
- move=> [xs ys]; rewrite supp_dprod /= !supp_dlist // => -[[sx _] [sy _]] /=.
  by rewrite unzip1_zip 1:/# unzip2_zip 1:/#.
by move=> ps _ /=; rewrite zip_unzip.
qed.

(* -------------------------------------------------------------------- *)
(* Coverage of independent uniform rows                                 *)
(* -------------------------------------------------------------------- *)

(* Index j is covered when some row i has a value below its threshold   *)
(* there (the definition of [covered] in STMSCorr).                     *)
op covered_rows (ths : int list) (rows : int list list) (j : int) =
  exists i, 0 <= i < size ths /\ nth 0 (nth [] rows i) j < nth 0 ths i.

(* A column is hit when one of its entries is below the threshold of    *)
(* its row.                                                             *)
op colhit (ths : int list) (hs : int list) =
  exists i, 0 <= i < size ths /\ nth 0 hs i < nth 0 ths i.

lemma covered_cons (ths hs : int list) (rows : int list list) j :
  size hs = size ths => size rows = size ths =>
  covered_rows ths (map (fun (p : int * int list) => p.`1 :: p.`2) (zip hs rows)) j
  = if j = 0 then colhit ths hs else covered_rows ths rows (j - 1).
proof.
move=> hh hr; rewrite /covered_rows /colhit.
have hn : forall i, 0 <= i < size ths =>
  nth [] (map (fun (p : int * int list) => p.`1 :: p.`2) (zip hs rows)) i
  = nth 0 hs i :: nth [] rows i.
- move=> i hi; rewrite (nth_map (0, [])) /=; 1: by rewrite size_zip /#.
  by rewrite nth_zip 1:/#.
case: (j = 0) => [->|hj] /=.
- apply eq_iff; split => -[i [hi hlt]]; exists i; split => //.
  + by move: hlt; rewrite hn.
  by rewrite hn.
apply eq_iff; split => -[i [hi hlt]]; exists i; split => //.
- by move: hlt; rewrite hn //= hj.
by rewrite hn //= hj.
qed.

(* The covered indices of independent rows are independent, each with   *)
(* the probability that one column is hit.                              *)
lemma covered_dist (d : int distr) (ths : int list) (m : int) :
  is_lossless d => 0 <= m =>
  dmap (dlist (dlist d m) (size ths)) (fun rows => map (covered_rows ths rows) (range 0 m))
  = dlist (dbiased (mu (dlist d (size ths)) (colhit ths))) m.
proof.
move=> hd; elim: m => [|m hm ih].
- rewrite (dlist0 (dbiased _) 0) //.
  rewrite (eq_dmap _ _ (fun _ => [])) => [rows|]; 1: by rewrite range_geq.
  by rewrite dmap_cst //; apply/dlist_ll/dlist_ll.
have hk := size_ge0 ths.
rewrite dlistS // dlist_dmap -(dlist_dprod d (dlist d m) (size ths) hk) !dmap_comp.
rewrite (eq_dmap_in _ _ (fun (p : int list * int list list) =>
   colhit ths p.`1 :: map (covered_rows ths p.`2) (range 0 m))).
- move=> [hs rows]; rewrite supp_dprod /= !supp_dlist // => -[[sh _] [sr _]].
  rewrite /= range_ltn 1:/# /= covered_cons 1,2:/# /=.
  rewrite (range_add 0 m 1) /= -map_comp.
  rewrite (iffLR _ _ (eq_in_map _ (covered_rows ths rows) (range 0 m))) //.
  move=> j /mem_range hj; rewrite /(\o) covered_cons 1,2:/#.
  by have -> /= : 1 + j <> 0 by smt(); congr; ring.
rewrite (dmap_dprod_comp _ _ (colhit ths) (fun rows => map (covered_rows ths rows) (range 0 m))
           (fun (a : bool) (b : bool list) => a :: b)) /=.
by rewrite ih dmap_pred 1:dlist_ll // dlistS.
qed.

lemma mu_ge_thr (M c : int) : 1 <= M => 0 <= c <= M =>
  mu [0 .. M - 1] (fun v => c <= v) = 1%r - c%r / M%r.
proof.
move=> hM hc.
have hlt : mu [0 .. M - 1] (fun v => v < c) = c%r / M%r.
- rewrite dinterE (range_cat c) 1,2:/# filter_cat.
  have -> : filter (fun v => v < c) (range 0 c) = range 0 c.
  + by rewrite -all_filterP allP => v /mem_range /#.
  have -> : filter (fun v => v < c) (range c (M - 1 + 1)) = [].
  + rewrite -(List.filter_pred0 (range c (M - 1 + 1))).
    by apply List.eq_in_filter => v /mem_range /#.
  by rewrite cats0 size_range /#.
have := mu_not [0 .. M - 1] (fun v => v < c).
rewrite dinter_ll 1:/# hlt => <-.
by apply mu_eq => v; rewrite /predC /= /#.
qed.

(* Probability that a column of uniform values in [0, M) is hit: one    *)
(* minus the product of the miss probabilities of its rows.             *)
lemma colhit_prob (M : int) (ths : int list) : 1 <= M =>
  (forall c, c \in ths => 0 <= c <= M) =>
  mu (dlist [0 .. M - 1] (size ths)) (colhit ths)
  = 1%r - BRM.bigi predT (fun i => 1%r - (nth 0 ths i)%r / M%r) 0 (size ths).
proof.
move=> hM hths.
have hll : is_lossless (dlist [0 .. M - 1] (size ths)).
- by apply dlist_ll; apply dinter_ll; smt().
have := mu_not (dlist [0 .. M - 1] (size ths)) (colhit ths).
rewrite hll => hn.
have <- : mu (dlist [0 .. M - 1] (size ths))
            (fun xs => forall i, (0 <= i) && (i < size ths) =>
                       (fun j v => nth 0 ths j <= v) i (nth 0 xs i))
          = BRM.bigi predT (fun i => 1%r - (nth 0 ths i)%r / M%r) 0 (size ths).
- rewrite (dlistE 0); apply BRM.eq_big_int => i hi /=.
  by apply mu_ge_thr => //; apply hths; apply mem_nth.
have -> : mu (dlist [0 .. M - 1] (size ths))
            (fun xs => forall i, (0 <= i) && (i < size ths) =>
                       (fun j v => nth 0 ths j <= v) i (nth 0 xs i))
          = mu (dlist [0 .. M - 1] (size ths)) (predC (colhit ths)).
- by apply mu_eq => xs; rewrite /predC /colhit /=; smt().
smt().
qed.

(* The product of e^(w_i c) is e^(sum w c).                             *)
lemma prod_exp_nth (ws : int list) (c : real) :
  BRM.bigi predT (fun i => exp ((nth 0 ws i)%r * c)) 0 (size ws) = exp ((sumz ws)%r * c).
proof.
elim: ws => [|w ws ih] /=.
- by rewrite BRM.big_geq // /sumz /= exp0.
rewrite addrC BRM.big_int_recl 1:size_ge0 /=.
rewrite (BRM.eq_big_int _ _ _ (fun i => exp ((nth 0 ws i)%r * c))) => [i hi /=|].
- by have -> /= : i + 1 <> 0 by smt().
rewrite ih -expD /sumz /= fromintD; congr; ring.
qed.
