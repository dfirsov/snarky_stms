(* ==================================================================== *)
(* [eq:public-cumulative-lottery]: the cumulative counting bound.       *)
(*                                                                      *)
(* An adaptive experiment queries a lazily sampled random oracle H on   *)
(* cells (x, j, z) (context x, index j in [1..n], projection z) with    *)
(* values in [0, M), at most Q distinct cells in all.  At the first     *)
(* query in a context x it fixes a cap map z |-> p_{x,z} (numerators   *)
(* c in [0..M], p = c / M); the game keeps the map of the first query.  *)
(* LotWin on context x: the product of (1 - p_{x,z}) over the queried   *)
(* rows z of x is at least 1 - zeta, and at least t indices j have a    *)
(* queried cell with H(x, j, z) < M p_{x,z}.  Then                      *)
(*                                                                      *)
(*   Pr[LotWin] <= Q * Pr[Bin(n, zeta) >= t].                           *)
(*                                                                      *)
(* The proof follows the paper: rows are sampled whole at their first   *)
(* query (PROM eager sampling), and the potential                       *)
(*   sum_{x seen} V_x + (Q - #contexts) * F(0, 1),                      *)
(*   V_x = if q_x < b then 0 else F(K_x, q_x),                          *)
(* is a supermartingale (expectation Hoare logic), by the binomial      *)
(* thinning identity E[F(k + X, q (1 - p))] = F(k, q).                  *)
(* ==================================================================== *)
require import AllCore List FSet FMap Distr DBool DInterval DList.
require import StdBigop StdOrder Xreal.
require PROM.
import RealOrder Biased Bigreal.

(* -------------------------------------------------------------------- *)
(* Binomial tails                                                       *)
(* -------------------------------------------------------------------- *)

(* Pr[Bin(m, r) >= T]                                                   *)
op bt (m : int) (r : real) (T : int) : real =
  mu (dlist (dbiased r) m) (fun bs => T <= count idfun bs).

lemma bt_ge0 m r T : 0%r <= bt m r T.
proof. by rewrite /bt ge0_mu. qed.

lemma bt_le1 m r T : bt m r T <= 1%r.
proof. by rewrite /bt le1_mu. qed.

(* xreal arithmetic on nonnegative reals                                *)
lemma xr_add (x y : real) : 0%r <= x => 0%r <= y => x%xr + y%xr = (x + y)%xr.
proof. by move=> hx hy; rewrite /= of_realD. qed.

lemma xr_smul (c x : real) : 0%r <= c => 0%r <= x => c ** x%xr = (c * x)%xr.
proof. by move=> hc hx; rewrite smulrp /= of_realM. qed.

lemma xr_inj (x y : real) : 0%r <= x => 0%r <= y => x%xr = y%xr => x = y.
proof. by move=> hx hy h; have := congr1 Rpbar.to_real _ _ h; rewrite /= /#. qed.

lemma Ep_dlistS ['a] (d : 'a distr) m (f : 'a list -> xreal) : 0 <= m =>
  Ep (dlist d (m + 1)) f = Ep d (fun x => Ep (dlist d m) (fun xs => f (x :: xs))).
proof.
move=> hm; rewrite dlistS // dapply_dmap Ep_dmap dprod_dlet Ep_dlet /=.
apply eq_Ep => x _ /=; rewrite Ep_dlet /=; apply eq_Ep => xs _ /=.
by rewrite Ep_dunit.
qed.

lemma bt_xr m r T : (bt m r T)%xr = Ep (dlist (dbiased r) m) (fun bs => (T <= count idfun bs)%xr).
proof. by rewrite Ep_mu. qed.

lemma bt0 r T : bt 0 r T = b2r (T <= 0).
proof. by rewrite /bt dlist0E. qed.

(* Pr[Bin(m+1, r) >= T] = r Pr[Bin(m, r) >= T-1] + (1-r) Pr[Bin(m, r) >= T] *)
lemma bt_rec m r T : 0 <= m => 0%r <= r <= 1%r =>
  bt (m + 1) r T = r * bt m r (T - 1) + (1%r - r) * bt m r T.
proof.
move=> hm hr; apply xr_inj; 1,2: smt(bt_ge0).
rewrite bt_xr Ep_dlistS // Ep_dbiased //=.
have -> : Ep (dlist (dbiased r) m) (fun xs => (T <= b2i true + count idfun xs)%xr)
          = (bt m r (T - 1))%xr.
- by rewrite bt_xr; apply eq_Ep => xs _ /=; rewrite /b2i /=; smt().
have -> : Ep (dlist (dbiased r) m) (fun xs => (T <= b2i false + count idfun xs)%xr)
          = (bt m r T)%xr.
- by rewrite bt_xr; apply eq_Ep => xs _ /=; rewrite /b2i.
rewrite xr_smul 1:/# 1:bt_ge0 xr_smul 1:/# 1:bt_ge0 xr_add //; smt(bt_ge0).
qed.

(* -------------------------------------------------------------------- *)
(* Selection: counting the successes of iid draws at selected positions *)
(* -------------------------------------------------------------------- *)
op cnt ['a] (P : 'a -> bool) (mask : bool list) (rs : 'a list) : int =
  count (fun (br : bool * 'a) => br.`1 /\ P br.`2) (zip mask rs).

lemma dmap_pred ['a] (d : 'a distr) (P : 'a -> bool) : is_lossless d =>
  dmap d P = dbiased (mu d P).
proof.
move=> hd; apply eq_distr => b; rewrite dmap1E dbiased1E clamp_id; 1: smt(mu_bounded).
case: b => /= _.
- by apply mu_eq => x; rewrite /(\o) /pred1 /=; smt().
have -> : 1%r - mu d P = mu d (predC P) by rewrite mu_not hd.
by apply mu_eq => x; rewrite /(\o) /pred1 /predC /=; smt().
qed.

lemma Ep_sel ['a] (d : 'a distr) (P : 'a -> bool) (mask : bool list) (G : int -> xreal) :
  is_lossless d =>
  Ep (dlist d (size mask)) (fun rs => G (cnt P mask rs))
  = Ep (dlist (dbiased (mu d P)) (count idfun mask)) (fun bs => G (count idfun bs)).
proof.
move=> hd; elim: mask G => [|b ms ih] G.
- by rewrite /= !dlist0 // !Ep_dunit /cnt.
rewrite /= addzC Ep_dlistS 1:size_ge0.
case: b => /=.
- rewrite addzC Ep_dlistS 1:count_ge0.
  have -> : (fun x => Ep (dlist d (size ms)) (fun xs => G (cnt P (true :: ms) (x :: xs))))
          = (fun x => (fun c => Ep (dlist (dbiased (mu d P)) (count idfun ms))
                                   (fun bs => G (b2i c + count idfun bs))) (P x)).
  + apply fun_ext => x /=; rewrite -(ih (fun k => G (b2i (P x) + k))) /=.
    by apply eq_Ep => xs _ /=; rewrite /cnt /=; smt().
  rewrite -(Ep_dmap d P (fun c => Ep (dlist (dbiased (mu d P)) (count idfun ms))
                                     (fun bs => G (b2i c + count idfun bs)))).
  by rewrite dmap_pred //; apply eq_Ep => c _ /=.
move=> _; rewrite /b2i /=.
have -> : (fun x => Ep (dlist d (size ms)) (fun xs => G (cnt P (false :: ms) (x :: xs))))
        = (fun _ => Ep (dlist (dbiased (mu d P)) (count idfun ms)) (fun bs => G (count idfun bs))).
- by apply fun_ext => x /=; rewrite -ih; apply eq_Ep => xs _ /=; rewrite /cnt.
by rewrite EpC hd smul1m.
qed.

(* -------------------------------------------------------------------- *)
(* Binomial thinning                                                    *)
(*   E_{X ~ Bin(m, p)} Pr[Bin(m - X, r) >= T - X] = Pr[Bin(m, p + (1-p) r) >= T] *)
(* -------------------------------------------------------------------- *)
lemma Ep_smul ['a] (d : 'a distr) (c : real) (f : 'a -> xreal) : 0%r <= c =>
  Ep d (fun x => c ** f x) = c ** Ep d f.
proof.
move=> hc; case: (c = 0%r) => [-> | nz].
- rewrite smul0m.
  have -> : (fun (x : 'a) => 0%r ** f x) = (fun _ => '0)
    by apply fun_ext => x; rewrite smul0m.
  by rewrite EpC smulrp /=.
rewrite /( ** ) /=.
have hnz : c%rp <> of_reald 0%r by smt(of_reald_pinj).
by rewrite hnz /= EpZ.
qed.

lemma xr_comb (p r A B : real) : 0%r <= p <= 1%r => 0%r <= r <= 1%r =>
  0%r <= A => 0%r <= B =>
  p ** A%xr + (1%r - p) ** (r ** A%xr + (1%r - r) ** B%xr)
  = ((p + (1%r - p) * r) * A + (1%r - (p + (1%r - p) * r)) * B)%xr.
proof.
move=> hp hr hA hB.
rewrite (xr_smul r) 1,2:/# (xr_smul (1%r - r)) 1,2:/# xr_add 1,2:/#.
rewrite (xr_smul p) 1,2:/# (xr_smul (1%r - p)) 1,2:/# xr_add 1,2:/#.
have -> : p * A + (1%r - p) * (r * A + (1%r - r) * B)
          = (p + (1%r - p) * r) * A + (1%r - (p + (1%r - p) * r)) * B by ring.
done.
qed.

lemma thinning m p r T : 0 <= m => 0%r <= p <= 1%r => 0%r <= r <= 1%r =>
  Ep (dlist (dbiased p) m) (fun bs => (bt (m - count idfun bs) r (T - count idfun bs))%xr)
  = (bt m (p + (1%r - p) * r) T)%xr.
proof.
move=> hm hp hr; move: hm T; elim/natind: m => [m hm0 | m hm ih] hm' T.
- have -> : m = 0 by smt().
  by rewrite dlist0 // Ep_dunit /= !bt0.
have hp' : 0%r <= p + (1%r - p) * r <= 1%r by smt().
rewrite Ep_dlistS // Ep_dbiased //=.
have -> : (fun xs => (bt (m + 1 - count idfun (true :: xs)) r (T - count idfun (true :: xs)))%xr)
        = (fun xs => (bt (m - count idfun xs) r (T - 1 - count idfun xs))%xr).
- by apply fun_ext => xs /=; rewrite /b2i /=; congr; congr; ring.
rewrite (ih hm (T - 1)).
rewrite (eq_Ep _ _ (fun xs => r ** (bt (m - count idfun xs) r (T - 1 - count idfun xs))%xr
                         + (1%r - r) ** (bt (m - count idfun xs) r (T - count idfun xs))%xr)).
- move=> xs hx /=; have hs : size xs = m by smt(supp_dlist_size).
  have hc : count idfun xs <= m by smt(count_size).
  have h := bt_rec (m - count idfun xs) r (T - count idfun xs) _ hr; 1: smt().
  rewrite /b2i /=.
  have -> : m + 1 - count idfun xs = m - count idfun xs + 1 by ring.
  rewrite h -of_realM 1:/# 1:bt_ge0 -of_realM 1:/# 1:bt_ge0 -of_realD; 1,2: smt(bt_ge0).
  by have -> : T - 1 - count idfun xs = T - count idfun xs - 1 by ring.
rewrite EpD Ep_smul 1:/# Ep_smul 1:/# (ih hm (T - 1)) (ih hm T).
rewrite (bt_rec m (p + (1%r - p) * r) T) // xr_comb //.
qed.

(* ==================================================================== *)
(* The counting experiment                                              *)
(* ==================================================================== *)
abstract theory Counting.

type ctx, prj.

op n : int.
axiom ge1_n : 1 <= n.
op t : int.
axiom t_bnd : 1 <= t <= n.
op M : int.
axiom ge1_M : 1 <= M.
op Q : int.
op zb : real.

type cell = ctx * int * prj.

(* Caps are numerators c with p = c / M, clamped to [0..M].             *)
op capn (c : int) : int = max 0 (min M c).

module type CountO = {
  proc h(x : ctx, j : int, z : prj, cap : prj -> int) : int
}.

module type Adv_Count (O : CountO) = {
  proc run() : ctx
}.

(* H lazily sampled on cells, at most Q distinct cells in all; caps[x]  *)
(* is the cap map handed in with the first query in context x.          *)
module CO : CountO = {
  var mh   : (cell, int) fmap
  var caps : (ctx, prj -> int) fmap

  proc h(x : ctx, j : int, z : prj, cap : prj -> int) : int = {
    var v, r;

    r <- 0;
    if (1 <= j <= n) {
      if ((x, j, z) \in mh) {
        r <- oget mh.[(x, j, z)];
      } else {
        if (card (fdom mh) < Q) {
          if (x \notin caps) {
            caps.[x] <- cap;
          }
          v <$ [0 .. M - 1];
          mh.[(x, j, z)] <- v;
          r <- v;
        }
      }
    }
    return r;
  }
}.

op capv (caps : (ctx, prj -> int) fmap) (x : ctx) (z : prj) : int =
  capn ((oget caps.[x]) z).

(* T*[x]: the projections whose row in x was queried.                  *)
op rowsq (mh : (cell, int) fmap) (x : ctx) : prj fset =
  image (fun (c : cell) => c.`3) (filter (fun (c : cell) => c.`1 = x) (fdom mh)).

op qprod (caps : (ctx, prj -> int) fmap) (x : ctx) (zs : prj fset) : real =
  BRM.big predT (fun z => 1%r - (capv caps x z)%r / M%r) (elems zs).

(* The indices with a queried winning cell in x.                        *)
op covq (mh : (cell, int) fmap) (caps : (ctx, prj -> int) fmap) (x : ctx) : int fset =
  filter (fun j => exists z, (x, j, z) \in mh /\ oget mh.[(x, j, z)] < capv caps x z)
         (oflist (range 1 (n + 1))).

op lotwin (mh : (cell, int) fmap) (caps : (ctx, prj -> int) fmap) (x : ctx) : bool =
  1%r - zb <= qprod caps x (rowsq mh x) /\ t <= card (covq mh caps x).

module Count (A : Adv_Count) = {
  proc main() : bool = {
    var x;

    CO.mh   <- empty;
    CO.caps <- empty;
    x <@ A(CO).run();
    return lotwin CO.mh CO.caps x;
  }
}.

(* -------------------------------------------------------------------- *)
(* The potential                                                        *)
(* -------------------------------------------------------------------- *)
op bb : real = 1%r - zb.

(* F(k, q) = Pr[Bin(n - k, 1 - b / q) >= t - k]                         *)
op F (k : int) (q : real) : real = bt (n - k) (1%r - bb / q) (t - k).

op rowz (rows : (ctx * prj, int list) fmap) (x : ctx) : prj fset =
  image snd (filter (fun (p : ctx * prj) => p.`1 = x) (fdom rows)).

op qx (caps : (ctx, prj -> int) fmap) (rows : (ctx * prj, int list) fmap) (x : ctx) : real =
  BRM.big predT (fun z => 1%r - (capv caps x z)%r / M%r) (elems (rowz rows x)).

op covr (caps : (ctx, prj -> int) fmap) (rows : (ctx * prj, int list) fmap) (x : ctx) : int fset =
  filter (fun j => exists z, (x, z) \in rows /\ nth 0 (oget rows.[(x, z)]) (j - 1) < capv caps x z)
         (oflist (range 1 (n + 1))).

op vx (caps : (ctx, prj -> int) fmap) (rows : (ctx * prj, int list) fmap) (x : ctx) : real =
  if qx caps rows x < bb then 0%r else F (card (covr caps rows x)) (qx caps rows x).

op phi (caps : (ctx, prj -> int) fmap) (rows : (ctx * prj, int list) fmap) : real =
  BRA.big predT (vx caps rows) (elems (fdom caps)) + (Q - card (fdom caps))%r * F 0 1%r.

op cinv (mh : (cell, int) fmap) (caps : (ctx, prj -> int) fmap)
        (rows : (ctx * prj, int list) fmap) : bool =
     fdom caps = image (fun (c : cell) => c.`1) (fdom mh)
  /\ fdom rows = image (fun (c : cell) => (c.`1, c.`3)) (fdom mh)
  /\ (forall x j z, (x, j, z) \in mh =>
        1 <= j <= n /\ (x, z) \in rows
        /\ mh.[(x, j, z)] = Some (nth 0 (oget rows.[(x, z)]) (j - 1)))
  /\ (forall p, p \in rows => size (oget rows.[p]) = n)
  /\ card (fdom mh) <= Q.

(* -------------------------------------------------------------------- *)
(* Pure lemmas                                                          *)
(* -------------------------------------------------------------------- *)
lemma elemsU1 ['a] (s : 'a fset) x : ! x \in s =>
  perm_eq (elems (s `|` fset1 x)) (x :: elems s).
proof.
move=> hx; have := perm_to_rem (s `|` fset1 x) x _; 1: by rewrite in_fsetU in_fset1.
have -> // : (s `|` fset1 x) `\` fset1 x = s.
by apply fsetP => y; rewrite in_fsetD in_fsetU in_fset1 /#.
qed.

lemma sumU1 (f : 'a -> real) (s : 'a fset) x : ! x \in s =>
  BRA.big predT f (elems (s `|` fset1 x)) = f x + BRA.big predT f (elems s).
proof. by move=> hx; rewrite (BRA.eq_big_perm _ _ _ _ (elemsU1 s x hx)) BRA.big_cons. qed.

lemma prodU1 (f : 'a -> real) (s : 'a fset) x : ! x \in s =>
  BRM.big predT f (elems (s `|` fset1 x)) = f x * BRM.big predT f (elems s).
proof. by move=> hx; rewrite (BRM.eq_big_perm _ _ _ _ (elemsU1 s x hx)) BRM.big_cons. qed.

lemma cnt_range (P : int -> bool) (R : int -> bool) (rs : int list) a :
  count (fun j => P j /\ R (nth 0 rs (j - a))) (range a (a + size rs))
  = cnt R (map P (range a (a + size rs))) rs.
proof.
elim: rs a => [|r rs ih] a.
- by rewrite /= range_geq.
rewrite /= range_ltn; 1: smt(size_ge0).
rewrite /= /cnt /=.
have -> : a + (1 + size rs) = (a + 1) + size rs by ring.
have := ih (a + 1); rewrite /cnt => <-; congr.
apply eq_in_count => j /mem_range hj /=.
smt().
qed.

lemma card_filter_range (P : int -> bool) a b :
  card (filter P (oflist (range a b))) = count P (range a b).
proof.
have -> : filter P (oflist (range a b)) = oflist (filter P (range a b)).
- by apply fsetP => x; rewrite in_filter !mem_oflist mem_filter /#.
rewrite cardE -size_filter; apply perm_eq_size; rewrite perm_eq_sym.
by apply oflist_uniq; rewrite filter_uniq range_uniq.
qed.

lemma mu_lt c : 0 <= c <= M => mu [0 .. M - 1] (fun v => v < c) = c%r / M%r.
proof.
move=> hc; rewrite dinterE.
rewrite (range_cat c) 1,2:/# filter_cat.
have -> : filter (fun v => v < c) (range 0 c) = range 0 c.
- by rewrite -all_filterP allP => v /mem_range /#.
have -> : filter (fun v => v < c) (range c (M - 1 + 1)) = [].
- by rewrite -(List.filter_pred0 (range c (M - 1 + 1))); apply List.eq_in_filter => v /mem_range /#.
by rewrite cats0 size_range /#.
qed.

section Counting.

declare module A <: Adv_Count {-CO}.

(* The query budget and the stake budget zeta = phi(alpha).            *)
declare axiom ge0_Q : 0 <= Q.
declare axiom zb_bnd : 0%r <= zb < 1%r.

lemma bb_bnd : 0%r < bb <= 1%r.
proof. by rewrite /bb; smt(zb_bnd). qed.

lemma capv_bnd caps x z : 0 <= capv caps x z <= M.
proof. by rewrite /capv /capn; smt(ge1_M). qed.

lemma capv_set (caps : (ctx, prj -> int) fmap) x c y z : y <> x =>
  capv caps.[x <- c] y z = capv caps y z.
proof. by move=> hy; rewrite /capv get_setE hy. qed.

lemma qx_bnd caps rows x : 0%r <= qx caps rows x <= 1%r.
proof.
rewrite /qx; elim: (elems (rowz rows x)) => [|z zs ih]; 1: by rewrite BRM.big_nil.
rewrite BRM.big_cons /predT /=; smt(capv_bnd ge1_M).
qed.

lemma mem_rowz rows x z : z \in rowz rows x <=> (x, z) \in rows.
proof.
rewrite /rowz imageP; split.
- by case=> -[x0 z0]; rewrite in_filter mem_fdom /= => -[[<<- h] <<-].
by move=> h; exists (x, z); rewrite in_filter mem_fdom.
qed.

lemma rowz_set (rows : (ctx * prj, int list) fmap) x z rs y :
  rowz rows.[(x, z) <- rs] y = if y = x then rowz rows x `|` fset1 z else rowz rows y.
proof.
apply fsetP => z'; rewrite mem_rowz; case: (y = x) => [->> | hy].
- by rewrite in_fsetU in_fset1 mem_rowz mem_set /#.
by rewrite mem_rowz mem_set /#.
qed.

lemma qx_add caps (rows : (ctx * prj, int list) fmap) x z rs : (x, z) \notin rows =>
  qx caps rows.[(x, z) <- rs] x = (1%r - (capv caps x z)%r / M%r) * qx caps rows x.
proof.
move=> h; rewrite /qx rowz_set /= prodU1 //.
by rewrite mem_rowz.
qed.

lemma qx_rows caps (rows : (ctx * prj, int list) fmap) x z rs y : y <> x =>
  qx caps rows.[(x, z) <- rs] y = qx caps rows y.
proof. by move=> hy; rewrite /qx rowz_set hy. qed.

lemma qx_caps (caps : (ctx, prj -> int) fmap) rows x c y : y <> x =>
  qx caps.[x <- c] rows y = qx caps rows y.
proof. by move=> hy; rewrite /qx; apply BRM.eq_big => // z _ /=; rewrite capv_set. qed.

lemma covr_rows caps (rows : (ctx * prj, int list) fmap) x z rs y : y <> x =>
  covr caps rows.[(x, z) <- rs] y = covr caps rows y.
proof.
move=> hy; apply fsetP => j; rewrite /covr !in_filter; congr; apply eq_iff.
by split=> -[z0 [hz hl]]; exists z0; move: hz hl; rewrite mem_set get_setE /#.
qed.

lemma covr_caps (caps : (ctx, prj -> int) fmap) rows x c y : y <> x =>
  covr caps.[x <- c] rows y = covr caps rows y.
proof.
move=> hy; apply fsetP => j; rewrite /covr !in_filter; congr; apply eq_iff.
by split=> -[z0 [hz hl]]; exists z0; move: hl; rewrite capv_set.
qed.

lemma vx_rows caps (rows : (ctx * prj, int list) fmap) x z rs y : y <> x =>
  vx caps rows.[(x, z) <- rs] y = vx caps rows y.
proof. by move=> hy; rewrite /vx qx_rows // covr_rows. qed.

lemma vx_caps (caps : (ctx, prj -> int) fmap) rows x c y : y <> x =>
  vx caps.[x <- c] rows y = vx caps rows y.
proof. by move=> hy; rewrite /vx qx_caps // covr_caps. qed.

lemma covr_sub caps rows x : covr caps rows x \subset oflist (range 1 (n + 1)).
proof. by move=> j; rewrite /covr in_filter. qed.

lemma card_covr caps rows x : 0 <= card (covr caps rows x) <= n.
proof.
split=> [|_]; 1: by apply fcard_ge0.
have := subset_leq_fcard _ _ (covr_sub caps rows x).
have h := card_filter_range predT 1 (n + 1).
have <- : filter predT (oflist (range 1 (n + 1))) = oflist (range 1 (n + 1)).
- by apply fsetP => j; rewrite in_filter.
rewrite h count_predT size_range; smt(ge1_n).
qed.

(* Adding a row: the newly covered indices are those not yet covered    *)
(* where the row is below the cap.                                      *)
lemma covr_add caps (rows : (ctx * prj, int list) fmap) x z rs :
  (x, z) \notin rows => size rs = n =>
  card (covr caps rows.[(x, z) <- rs] x)
  = card (covr caps rows x)
    + cnt (fun v => v < capv caps x z)
          (map (fun j => ! j \in covr caps rows x) (range 1 (n + 1))) rs.
proof.
move=> hr hs; pose C := covr caps rows x.
pose N := filter (fun j => ! j \in C /\ nth 0 rs (j - 1) < capv caps x z) (oflist (range 1 (n + 1))).
have -> : covr caps rows.[(x, z) <- rs] x = C `|` N.
- apply fsetP => j; rewrite in_fsetU /N /C /covr !in_filter mem_oflist mem_range.
  split=> [[[z0 [hz hl]] hj] | ].
  + move: hz hl; rewrite mem_set get_setE => hz hl.
    case: (z0 = z) => [->> | hz0].
    * move: hl => /= hl.
      case: (exists z1, (x, z1) \in rows /\ nth 0 (oget rows.[x, z1]) (j - 1) < capv caps x z1).
      - by move=> h; left.
      by move=> h; right; rewrite in_filter /#.
    by left; split=> //; exists z0; move: hz hl; rewrite hz0.
  case=> [[[z0 [hz hl]] hj] | [[_ hl] hj]].
  + split=> //; exists z0; rewrite mem_set get_setE.
    by have -> /= : (x, z0) <> (x, z) by smt().
  by split=> //; exists z; rewrite mem_set get_setE.
rewrite fcardUI_indep.
- apply fsetP => j; rewrite in_fsetI in_fset0 /N in_filter.
  by rewrite in_filter /=; smt(in_filter).
congr; rewrite /N card_filter_range.
have := cnt_range (fun j => ! j \in C) (fun v => v < capv caps x z) rs 1.
by rewrite hs addzC.
qed.

lemma count_mask caps rows x :
  count idfun (map (fun j => ! j \in covr caps rows x) (range 1 (n + 1)))
  = n - card (covr caps rows x).
proof.
rewrite count_map; pose C := covr caps rows x.
have := count_predC (fun j => j \in C) (range 1 (n + 1)).
have -> : count (fun j => j \in C) (range 1 (n + 1)) = card C.
- rewrite -card_filter_range; congr; apply fsetP => j.
  by rewrite in_filter mem_oflist /C; smt(covr_sub mem_oflist).
rewrite size_range; smt(ge1_n).
qed.

(* A fresh row in context x does not increase V_x in expectation.      *)
lemma row_step caps (rows : (ctx * prj, int list) fmap) x z :
  (x, z) \notin rows =>
  Ep (dlist [0 .. M - 1] n) (fun rs => (vx caps rows.[(x, z) <- rs] x)%xr)
  <= (vx caps rows x)%xr.
proof.
move=> hr.
pose c := capv caps x z; pose q := qx caps rows x; pose K := card (covr caps rows x).
pose p := c%r / M%r; pose q' := (1%r - p) * q.
pose mask := map (fun j => ! j \in covr caps rows x) (range 1 (n + 1)).
have hc := capv_bnd caps x z; have hq := qx_bnd caps rows x.
have hK := card_covr caps rows x; have hbb := bb_bnd.
have hM : 0%r < M%r by smt(ge1_M).
have hp : 0%r <= p <= 1%r.
- by rewrite /p; split; [smt() | move=> _; rewrite ler_pdivr_mulr //; smt()].
rewrite (eq_Ep _ _ (fun rs => if q' < bb then 0%xr
                              else (F (K + cnt (fun v => v < c) mask rs) q')%xr)).
- move=> rs hrs /=; have hs : size rs = n by smt(supp_dlist_size ge1_n).
  rewrite /vx qx_add // covr_add //.
  by rewrite -/c -/q -/K -/p -/q' -/mask; case: (q' < bb).
case: (q' < bb) => hq'.
- by rewrite EpC smulrp /=; smt().
have hqq : bb <= q by smt().
rewrite /vx -/q -/K (_ : !(q < bb)) 1:/# /=.
have hsz : size mask = n by rewrite /mask size_map size_range; smt(ge1_n).
rewrite -{1}hsz (Ep_sel _ (fun v => v < c) _ (fun k => (F (K + k) q')%xr)).
- by apply dinter_ll; smt(ge1_M).
rewrite count_mask mu_lt // -/K -/p.
rewrite (eq_Ep _ _ (fun bs => (bt ((n - K) - count idfun bs) (1%r - bb / q') ((t - K) - count idfun bs))%xr)).
- by move=> bs _ /=; rewrite /F; congr; congr; ring.
rewrite thinning 1:/# //.
- have h1 : bb / q' <= 1%r by rewrite ler_pdivr_mulr; smt().
  have h2 : 0%r <= bb / q' by apply divr_ge0; smt().
  smt().
have hp1 : 0%r < 1%r - p by smt().
have -> : p + (1%r - p) * (1%r - bb / q') = 1%r - bb / q.
- by rewrite /q'; field; smt().
by rewrite /F.
qed.

lemma F_ge0 k q : 0%r <= F k q.
proof. by rewrite /F bt_ge0. qed.

lemma vx_ge0 caps rows x : 0%r <= vx caps rows x.
proof. by rewrite /vx; case: (qx caps rows x < bb) => _ //; apply F_ge0. qed.

lemma phi_dec caps rows x : x \in caps =>
  phi caps rows
  = vx caps rows x
    + (BRA.big (predC1 x) (vx caps rows) (elems (fdom caps))
       + (Q - card (fdom caps))%r * F 0 1%r).
proof.
move=> hx; rewrite /phi (BRA.bigD1 _ _ x) ?uniq_elems; 1: by rewrite -memE mem_fdom.
by ring.
qed.

lemma phi_step caps (rows : (ctx * prj, int list) fmap) x z :
  x \in caps => (x, z) \notin rows => card (fdom caps) <= Q =>
  Ep (dlist [0 .. M - 1] n) (fun rs => (phi caps rows.[(x, z) <- rs])%xr)
  <= (phi caps rows)%xr.
proof.
move=> hx hr hQ.
pose R := BRA.big (predC1 x) (vx caps rows) (elems (fdom caps))
          + (Q - card (fdom caps))%r * F 0 1%r.
have hR : 0%r <= R.
- apply addr_ge0; 2: by apply mulr_ge0; smt(F_ge0).
  by apply sumr_ge0 => y _; apply vx_ge0.
rewrite (phi_dec _ _ _ hx) -/R.
rewrite (eq_Ep _ _ ((fun rs => (vx caps rows.[(x, z) <- rs] x)%xr) + (fun _ => R%xr))).
- move=> rs _ /=; rewrite (phi_dec _ _ _ hx).
  have -> : BRA.big (predC1 x) (vx caps rows.[(x, z) <- rs]) (elems (fdom caps))
            = BRA.big (predC1 x) (vx caps rows) (elems (fdom caps)).
  + by apply BRA.eq_big => // y hy; rewrite vx_rows.
  by rewrite -/R of_realD // vx_ge0.
have hll : is_lossless (dlist [0 .. M - 1] n) by apply dlist_ll; apply dinter_ll; smt(ge1_M).
rewrite EpD EpC hll smul1m.
have -> : (vx caps rows x + R)%xr = (vx caps rows x)%xr + R%xr by rewrite xr_add // vx_ge0.
by apply xler_addr; apply row_step.
qed.

(* A context without rows.                                              *)
lemma vx_empty caps rows x : (forall z, (x, z) \notin rows) => vx caps rows x = F 0 1%r.
proof.
move=> h; have hz : rowz rows x = fset0.
- by apply fsetP => z; rewrite mem_rowz in_fset0 h.
have hc : covr caps rows x = fset0.
- by apply fsetP => j; rewrite /covr in_filter in_fset0; smt().
rewrite /vx /qx hz hc elems_fset0 BRM.big_nil fcards0 /=.
by have /# := bb_bnd.
qed.

lemma phi_new caps rows x c : x \notin caps => (forall z, (x, z) \notin rows) =>
  phi caps.[x <- c] rows = phi caps rows.
proof.
move=> hx hr; rewrite /phi fdom_set sumU1 ?mem_fdom //.
rewrite vx_empty // fcardU1 mem_fdom hx /=.
rewrite (BRA.eq_big_seq _ (vx caps rows)).
- move=> y; rewrite -memE mem_fdom => hy /=; rewrite vx_caps //; smt().
by rewrite /b2i /=; smt().
qed.

lemma cinv_ctx mh caps rows x z : cinv mh caps rows => (x, z) \in rows => x \in caps.
proof.
case=> hc [hr _] h; rewrite -mem_fdom hc imageP.
move: h; rewrite -mem_fdom hr imageP => -[c [hcm /= hc']].
by exists c; rewrite hcm /=; move: hc' => [<- _].
qed.

lemma card_caps mh caps rows : cinv mh caps rows => card (fdom caps) <= Q.
proof.
case=> hc [_ [_ [_ hq]]]; rewrite hc.
by apply (lez_trans (card (fdom mh))) => //; apply fcard_image_leq.
qed.

lemma cinv_old mh caps rows x j z cap : cinv mh caps rows =>
  (x, j, z) \notin mh => 1 <= j <= n => card (fdom mh) < Q => (x, z) \in rows =>
  cinv mh.[(x, j, z) <- nth 0 (oget rows.[(x, z)]) (j - 1)]
       (if x \in caps then caps else caps.[x <- cap]) rows.
proof.
move=> hi hm hj hQ hr; have hx := cinv_ctx _ _ _ _ _ hi hr; rewrite hx /=.
case: hi => hc [hrs [hcell [hsz hq]]]; split.
- rewrite fdom_set imageU image1 -hc; apply fsetP => y; rewrite in_fsetU in_fset1.
  by rewrite mem_fdom; smt(mem_fdom).
split.
- rewrite fdom_set imageU image1 -hrs; apply fsetP => y; rewrite in_fsetU in_fset1.
  by rewrite mem_fdom; smt(mem_fdom).
split.
- move=> x0 j0 z0; rewrite mem_set get_setE.
  case: ((x0, j0, z0) = (x, j, z)) => [[->> ->> ->>] /= | hne /= hin]; 1: by rewrite hr.
  by apply hcell; smt().
split=> // ; rewrite fdom_set fcardU1 mem_fdom hm /=; smt().
qed.

lemma cinv_new mh caps (rows : (ctx * prj, int list) fmap) x j z cap rs : cinv mh caps rows =>
  (x, j, z) \notin mh => 1 <= j <= n => card (fdom mh) < Q => (x, z) \notin rows =>
  size rs = n =>
  cinv mh.[(x, j, z) <- nth 0 rs (j - 1)]
       (if x \in caps then caps else caps.[x <- cap]) rows.[(x, z) <- rs].
proof.
move=> hi hm hj hQ hr hs; case: hi => hc [hrs [hcell [hsz hq]]]; split.
- rewrite fdom_set imageU image1 -hc; apply fsetP => y; rewrite in_fsetU in_fset1.
  by case: (x \in caps) => hx; rewrite ?fdom_set ?in_fsetU ?in_fset1 mem_fdom; smt(mem_fdom).
split.
- by rewrite !fdom_set imageU image1 -hrs.
split.
- move=> x0 j0 z0; rewrite mem_set !get_setE.
  case: ((x0, j0, z0) = (x, j, z)) => [[->> ->> ->>] /= | hne /= hin]; 1: by rewrite mem_set.
  have [h1 [h2 h3]] : 1 <= j0 <= n /\ (x0, z0) \in rows
                      /\ mh.[x0, j0, z0] = Some (nth 0 (oget rows.[x0, z0]) (j0 - 1)).
  + by apply hcell; smt().
  have hne' : (x0, z0) <> (x, z) by smt().
  rewrite mem_set h2 hne' /=.
  by rewrite h3 /=; smt().
split.
- by move=> p0; rewrite mem_set get_setE; case: (p0 = (x, z)) => [-> | hne] /=; [ | apply hsz].
by rewrite fdom_set fcardU1 mem_fdom hm /=; smt().
qed.

lemma cinv_norow mh caps rows x z : cinv mh caps rows => x \notin caps => (x, z) \notin rows.
proof. by move=> hi hx; apply: contra hx; apply (cinv_ctx _ _ _ _ _ hi). qed.

lemma bt_triv m r T : T <= 0 => 0%r <= r <= 1%r => bt m r T = 1%r.
proof.
move=> hT hr; rewrite /bt -(dlist_ll (dbiased r) m _) 1:dbiased_ll //.
by apply mu_eq_support => bs _ /=; smt(count_ge0).
qed.

lemma lotwin_phi mh caps rows x : cinv mh caps rows => lotwin mh caps x =>
  1%r <= phi caps rows.
proof.
move=> hi [hq hc]; have [hcd [hrd [hcell [_ hQ]]]] := hi.
have hsub : covq mh caps x \subset covr caps rows x.
- move=> j; rewrite /covq /covr !in_filter => -[[z [hz hl]] hj]; split=> //.
  have [_ [hr hv]] := hcell x j z hz.
  by exists z; rewrite hr /=; move: hl; rewrite hv.
have ht := t_bnd.
have hK : t <= card (covr caps rows x).
- by apply (lez_trans (card (covq mh caps x))) => //; apply subset_leq_fcard.
have [j hj] : exists j, j \in covq mh caps x.
- case: (exists j, j \in covq mh caps x) => // hne.
  have h0 : covq mh caps x = fset0 by apply fsetP => j; rewrite in_fset0; smt().
  by move: hc; rewrite h0 fcards0; smt().
have hx : x \in caps.
- move: hj; rewrite /covq in_filter => -[[z [hz _]] _].
  by rewrite -mem_fdom hcd imageP; exists (x, j, z); rewrite mem_fdom.
have hrq : rowsq mh x = rowz rows x.
- apply fsetP => z; rewrite mem_rowz -mem_fdom hrd /rowsq !imageP.
  split=> -[c [hc' hcz]].
  + by exists c; move: hc'; rewrite in_filter => -[<- ->] /=; move: hcz => <-.
  by exists c; rewrite in_filter hc' /=; move: hcz => [<- <-].
have hqx : bb <= qx caps rows x by move: hq; rewrite hrq /qprod /qx /bb.
rewrite (phi_dec _ _ _ hx).
have -> : vx caps rows x = 1%r.
- rewrite /vx (_ : !(qx caps rows x < bb)) 1:/# /= /F bt_triv 1:/# //.
  have hb0 := bb_bnd; have hq0 := qx_bnd caps rows x.
  have h1 : bb / qx caps rows x <= 1%r by rewrite ler_pdivr_mulr; smt().
  have h2 : 0%r <= bb / qx caps rows x by apply divr_ge0; smt().
  smt().
have : 0%r <= BRA.big (predC1 x) (vx caps rows) (elems (fdom caps))
              + (Q - card (fdom caps))%r * F 0 1%r.
- apply addr_ge0; 1: by apply sumr_ge0 => y _; apply vx_ge0.
  by apply mulr_ge0; [smt(card_caps) | apply F_ge0].
smt().
qed.

(* Relation between a cell RO map and whole rows (proof of the eager   *)
(* sampling step).  The exception (xe, ze) is a row just sampled whose  *)
(* first cell is not yet recorded in mh.                                *)
op rowrel (m : (cell, int) fmap) (rows : (ctx * prj, int list) fmap) =
  forall x j z, m.[(x, j, z)]
    = if (x, z) \in rows /\ 1 <= j <= n
      then Some (nth 0 (oget rows.[(x, z)]) (j - 1)) else None.

op rinv (m : (cell, int) fmap) (rows : (ctx * prj, int list) fmap) (mh : (cell, int) fmap) (e : (ctx * prj) option) =
     rowrel m rows
  /\ (forall x z, (x, z) \in rows <=> (exists j, (x, j, z) \in mh) \/ e = Some (x, z))
  /\ (forall p, p \in rows => size (oget rows.[p]) = n)
  /\ (forall x j z, (x, j, z) \in mh => 1 <= j <= n /\
        mh.[(x, j, z)] = Some (nth 0 (oget rows.[(x, z)]) (j - 1))).

(* The loop sampling row (x, z): cells 1 .. k-1 are drawn.              *)
op loopinv (m : (cell, int) fmap) (rows : (ctx * prj, int list) fmap) x z k (l : int list) =
  forall x' j' z', m.[(x', j', z')]
    = if (x', z') = (x, z)
      then (if 1 <= j' < k then Some (nth 0 l (j' - 1)) else None)
      else (if (x', z') \in rows /\ 1 <= j' <= n
            then Some (nth 0 (oget rows.[(x', z')]) (j' - 1)) else None).

lemma loopinv0 m rows x z : rowrel m rows => (x, z) \notin rows => loopinv m rows x z 1 [].
proof. by move=> h hr x' j' z'; rewrite h; case: ((x', z') = (x, z)) => [[->> ->>] | //]; rewrite hr /#. qed.

lemma loopinvS m rows x z k l r : 1 <= k => loopinv m rows x z k l => size l = k - 1 =>
  (x, k, z) \notin m /\ loopinv m.[(x, k, z) <- r] rows x z (k + 1) (l ++ [r]).
proof.
move=> hk h hs; split.
- by rewrite domE h /=; smt().
move=> x' j' z'; rewrite get_setE h.
case: ((x', j', z') = (x, k, z)) => [[->> ->> ->>] /= | hne].
- by rewrite nth_cat hs /=; smt().
case: ((x', z') = (x, z)) => [[->> ->>] | //] /=.
have hj : j' <> k by smt().
by rewrite nth_cat hs; smt().
qed.

lemma loopinv_end m rows x z l : loopinv m rows x z (n + 1) l => size l = n =>
  rowrel m rows.[(x, z) <- l].
proof.
move=> h hs x' j' z'; rewrite h mem_set get_setE.
by case: ((x', z') = (x, z)) => [[->> ->>] | hne] /=; smt().
qed.

lemma rinv_row m m' rows mh x z l : rinv m rows mh None => (x, z) \notin rows =>
  size l = n => loopinv m' rows x z (n + 1) l =>
  rinv m' rows.[(x, z) <- l] mh (Some (x, z)).
proof.
move=> [hrr [hrw [hsz hc]]] hr hs hl; split; 1: by apply loopinv_end.
split.
- by move=> x' z'; rewrite mem_set hrw /=; smt().
split.
- by move=> p; rewrite mem_set get_setE; case: (p = (x, z)) => //= _; apply hsz.
move=> x' j' z' hm; have [hj hv] := hc x' j' z' hm.
have hne : (x', z') <> (x, z).
- case: ((x', z') = (x, z)) => // heq; apply hr; rewrite hrw; left; exists j'; smt().
by rewrite hj get_setE hne.
qed.

lemma rinv_cell m rows mh x j z : rinv m rows mh (Some (x, z)) => (x, z) \in rows =>
  1 <= j <= n => (x, j, z) \notin mh =>
  (x, j, z) \in m /\ oget m.[(x, j, z)] = nth 0 (oget rows.[(x, z)]) (j - 1)
  /\ rinv m rows mh.[(x, j, z) <- nth 0 (oget rows.[(x, z)]) (j - 1)] None.
proof.
move=> [hrr [hrw [hsz hc]]] hr hj hm.
split; 1: by rewrite domE hrr hr hj.
split; 1: by rewrite hrr hr hj.
split=> //; split.
- move=> x' z'; rewrite /=; split.
  + move=> h; case: ((x', z') = (x, z)) => [[->> ->>] | hne].
    * by exists j; rewrite mem_set.
    have [j' hj'] : exists j', (x', j', z') \in mh by smt().
    by exists j'; rewrite mem_set hj'.
  case=> j'; rewrite mem_set => -[h | heq]; 2: smt().
  by rewrite hrw; left; exists j'.
split=> // x' j' z'; rewrite mem_set get_setE.
case: ((x', j', z') = (x, j, z)) => [[->> ->> ->>] | hne] /=; 1: by rewrite hj.
by move=> h; apply hc; smt().
qed.

local clone PROM.FullRO as R with
  type in_t    <- cell,
  type out_t   <- int,
  op   dout    <- (fun (_ : cell) => [0 .. M - 1]),
  type d_in_t  <- unit,
  type d_out_t <- bool.

local clone DList.Program as LS with
  type t <- int,
  op   d <- [0 .. M - 1].

(* The lazy game with an RO that may sample a whole row at its first    *)
(* query: with R.LRO the extra samples are no-ops (Count), with R.RO   *)
(* they sample the row.                                                 *)
local module DO (G : R.RO) : CountO = {
  proc h(x : ctx, j : int, z : prj, cap : prj -> int) : int = {
    var v, r, k;

    r <- 0;
    if (1 <= j <= n) {
      if ((x, j, z) \in CO.mh) {
        r <- oget CO.mh.[(x, j, z)];
      } else {
        if (card (fdom CO.mh) < Q) {
          if (x \notin CO.caps) {
            CO.caps.[x] <- cap;
          }
          if (! (exists j', (x, j', z) \in CO.mh)) {
            k <- 1;
            while (k <= n) {
              G.sample((x, k, z));
              k <- k + 1;
            }
          }
          v <@ G.get((x, j, z));
          CO.mh.[(x, j, z)] <- v;
          r <- v;
        }
      }
    }
    return r;
  }
}.

local module D (G : R.RO) = {
  proc distinguish(u : unit) : bool = {
    var x;

    CO.mh   <- empty;
    CO.caps <- empty;
    x <@ A(DO(G)).run();
    return lotwin CO.mh CO.caps x;
  }
}.

(* The eager form: rows sampled whole at their first query.            *)
local module CR : CountO = {
  var mh   : (cell, int) fmap
  var caps : (ctx, prj -> int) fmap
  var rows : (ctx * prj, int list) fmap

  proc h(x : ctx, j : int, z : prj, cap : prj -> int) : int = {
    var v, r, rs;

    r <- 0;
    if (1 <= j <= n) {
      if ((x, j, z) \in mh) {
        r <- oget mh.[(x, j, z)];
      } else {
        if (card (fdom mh) < Q) {
          if (x \notin caps) {
            caps.[x] <- cap;
          }
          if ((x, z) \notin rows) {
            rs <$ dlist [0 .. M - 1] n;
            rows.[(x, z)] <- rs;
          }
          v <- nth 0 (oget rows.[(x, z)]) (j - 1);
          mh.[(x, j, z)] <- v;
          r <- v;
        }
      }
    }
    return r;
  }
}.

(* The same with the row drawn by a loop of single samples.            *)
local module CRL : CountO = {
  proc h(x : ctx, j : int, z : prj, cap : prj -> int) : int = {
    var v, r, rs;

    r <- 0;
    if (1 <= j <= n) {
      if ((x, j, z) \in CR.mh) {
        r <- oget CR.mh.[(x, j, z)];
      } else {
        if (card (fdom CR.mh) < Q) {
          if (x \notin CR.caps) {
            CR.caps.[x] <- cap;
          }
          if ((x, z) \notin CR.rows) {
            rs <@ LS.LoopSnoc.sample(n);
            CR.rows.[(x, z)] <- rs;
          }
          v <- nth 0 (oget CR.rows.[(x, z)]) (j - 1);
          CR.mh.[(x, j, z)] <- v;
          r <- v;
        }
      }
    }
    return r;
  }
}.

local ehoare cr_h : CR.h :
  (cinv CR.mh CR.caps CR.rows) `|` (phi CR.caps CR.rows)%xr
  ==> (cinv CR.mh CR.caps CR.rows) `|` (phi CR.caps CR.rows)%xr.
proof.
proc; auto => &hr.
move: (CR.mh{hr}) (CR.caps{hr}) (CR.rows{hr}) (x{hr}) (j{hr}) (z{hr}) (cap{hr})
  => {&hr} mh caps rows x j z cap.
apply xle_cxr_r => hi.
case: (1 <= j <= n) => hj /=; last by apply xle_cxr_l.
case: ((x, j, z) \in mh) => hm /=; 1: by apply xle_cxr_l.
case: (card (fdom mh) < Q) => hQ /=; last by apply xle_cxr_l.
have hcQ : card (fdom caps) < Q.
- have : card (fdom caps) <= card (fdom mh); 2: smt().
  by case: hi => -> _; apply fcard_image_leq.
case: (x \in caps) => hx /=.
- case: ((x, z) \in rows) => hr /=.
  + apply xle_cxr_l; 2: by apply xlexx.
    by have := cinv_old mh caps rows x j z cap hi hm hj hQ hr; rewrite hx.
  apply (xle_trans (Ep (dlist [0 .. M - 1] n) (fun rs => (phi caps rows.[(x, z) <- rs])%xr))).
  + apply le_Ep => rs hrs /=; apply xle_cxr_l; 2: by apply xlexx.
    have hs : size rs = n by smt(supp_dlist_size ge1_n).
    have := cinv_new mh caps rows x j z cap rs hi hm hj hQ hr hs; rewrite hx /=.
    by rewrite get_set_sameE.
  by apply phi_step => //; smt().
have hr := cinv_norow _ _ _ x z hi hx; rewrite hr /=.
apply (xle_trans (Ep (dlist [0 .. M - 1] n)
                     (fun rs => (phi caps.[x <- cap] rows.[(x, z) <- rs])%xr))).
- apply le_Ep => rs hrs /=; apply xle_cxr_l; 2: by apply xlexx.
  have hs : size rs = n by smt(supp_dlist_size ge1_n).
  by have := cinv_new mh caps rows x j z cap rs hi hm hj hQ hr hs; rewrite hx /= get_set_sameE.
rewrite -(phi_new caps rows x cap hx); 1: by move=> z0; apply (cinv_norow _ _ _ x z0 hi hx).
apply phi_step => //; 1: by rewrite mem_set.
by rewrite fdom_set fcardU1 mem_fdom hx /=; smt().
qed.

local module GR = {
  proc main() : bool = {
    var x;

    CR.mh   <- empty;
    CR.caps <- empty;
    CR.rows <- empty;
    x <@ A(CR).run();
    return lotwin CR.mh CR.caps x;
  }
}.

local module GRL = {
  proc main() : bool = {
    var x;

    CR.mh   <- empty;
    CR.caps <- empty;
    CR.rows <- empty;
    x <@ A(CRL).run();
    return lotwin CR.mh CR.caps x;
  }
}.

(* Count is the lazy game with the extra samples as no-ops.             *)
local lemma count_lro &m :
  Pr[Count(A).main() @ &m : res] = Pr[R.MainD(D, R.LRO).distinguish() @ &m : res].
proof.
byequiv => //; proc; inline *; wp.
call (: ={CO.mh, CO.caps} /\ R.RO.m{2} = CO.mh{2}); last by auto.
proc; sp; if => //; if => //; 1: by auto.
if => //; seq 1 1 : (#pre); 1: by auto.
seq 0 1 : (#pre).
- if{2}; 2: by auto.
  while{2} true (n + 1 - k{2}); 2: by auto => /#.
  by move=> _ z; inline *; auto => /#.
inline *.
rcondt{2} 3; 1: by auto => /> /#.
by wp; rnd; auto => /> &1 *; smt(get_setE).
qed.

(* With the row samples, the RO holds whole rows (CRL).                 *)
local lemma ro_crl &m :
  Pr[R.MainD(D, R.RO).distinguish() @ &m : res] = Pr[GRL.main() @ &m : res].
proof.
byequiv => //; proc; inline R.MainD(D, R.RO).distinguish D(R.RO).distinguish R.RO.init; wp.
call (: CO.mh{1} = CR.mh{2} /\ CO.caps{1} = CR.caps{2}
        /\ rinv R.RO.m{1} CR.rows{2} CR.mh{2} None).
- proc; sp; if => //.
  if => //; 1: by auto.
  if => //.
  seq 1 1 : (={x, j, z} /\ 1 <= j{2} <= n /\ (x, j, z){2} \notin CR.mh{2}
             /\ CO.mh{1} = CR.mh{2} /\ CO.caps{1} = CR.caps{2}
             /\ rinv R.RO.m{1} CR.rows{2} CR.mh{2} None).
  + by auto => /> &1 &2 *; smt().
  seq 1 1 : (={x, j, z} /\ 1 <= j{2} <= n /\ (x, j, z){2} \notin CR.mh{2}
             /\ CO.mh{1} = CR.mh{2} /\ CO.caps{1} = CR.caps{2}
             /\ (x, z){2} \in CR.rows{2}
             /\ rinv R.RO.m{1} CR.rows{2} CR.mh{2} (Some (x{2}, z{2}))).
  + if; 1: by move=> /> &1 &2 *; smt().
    * inline LS.LoopSnoc.sample; wp.
      while (={x, z} /\ k{1} = i{2} + 1 /\ n{2} = Counting.n /\ 0 <= i{2} <= Counting.n
             /\ size l{2} = i{2} /\ (x, z){2} \notin CR.rows{2}
             /\ loopinv R.RO.m{1} CR.rows{2} x{2} z{2} k{1} l{2}).
      - inline *; wp; rnd; auto => /> &1 &2 h0 _ hr hl _ hlt r _.
        have [hn hl'] := loopinvS R.RO.m{1} CR.rows{2} x{2} z{2} (size l{2} + 1) l{2} r _ hl _;
          1,2: smt().
        rewrite hn /=; split; 1: smt(size_cat).
        smt().
      auto => /> &1 &2 hj hm hr hi hrows hsz hc hnr.
      have hnr' : (x{2}, z{2}) \notin CR.rows{2} by rewrite hrows.
      split.
      + split; 2: smt(ge1_n).
        by split; [smt(ge1_n) | split=> //; apply loopinv0].
      move=> mL lR h1 h2 h3 h4 _ hl.
      have hs : size lR = Counting.n by smt().
      have := rinv_row R.RO.m{1} mL CR.rows{2} CR.mh{2} x{2} z{2} lR _ hnr' hs _.
      + by split=> //.
      + by move: hl; rewrite hs.
      by move=> [a [b [c d]]]; rewrite mem_set /=; smt().
    by auto => /> &1 &2 *; smt().
  inline *; rcondf{1} 3.
  + auto => &hr [#] 3!-> hj1 hj2 hm _ _ hr hi.
    by have := rinv_cell _ _ _ _ _ _ hi hr _ hm; smt().
  wp; rnd{1}; wp; skip => &1 &2 [#] 3!-> hj1 hj2 hm hmh hcaps hr hi.
  by have := rinv_cell _ _ _ _ _ _ hi hr _ hm; smt(dinter_ll ge1_M).
by auto => />; smt(mem_empty emptyE).
qed.

local lemma crl_cr &m :
  Pr[GRL.main() @ &m : res] = Pr[GR.main() @ &m : res].
proof.
byequiv => //; proc; wp.
call (: ={CR.mh, CR.caps, CR.rows}); last by auto.
proc; sp; if => //; if => //; 1: by auto.
if => //; seq 1 1 : (#pre); 1: by auto.
seq 1 1 : (#pre); 2: by auto.
if => //; wp.
by rewrite equiv[{1} 1 -LS.Sample_LoopSnoc_eq]; inline *; auto.
qed.

local lemma gr_bound &m : Pr[GR.main() @ &m : res] <= Q%r * bt n zb t.
proof.
byehoare (_ : (Q%r * bt n zb t)%xr ==> res%xr) => //.
proc; wp.
call (: (cinv CR.mh CR.caps CR.rows) `|` (phi CR.caps CR.rows)%xr
        ==> (lotwin CR.mh CR.caps res)%xr).
- proc ((cinv CR.mh CR.caps CR.rows) `|` (phi CR.caps CR.rows)%xr) => //.
  + move=> &hr; apply xle_cxr_r => hi.
    case: (lotwin CR.mh{hr} CR.caps{hr} res{hr}) => hw /=.
    * have := lotwin_phi _ _ _ _ hi hw; smt().
    smt().
  by apply cr_h.
- auto => &hr; apply xle_cxr_l.
  + rewrite /cinv !fdom0 !image0 fcards0 /=; split=> [x j z|]; 1: by rewrite mem_empty.
    by split=> [p|]; [rewrite mem_empty | apply ge0_Q].
  rewrite /phi fdom0 elems_fset0 BRA.big_nil fcards0 /F /bb /=.
  by have -> : 1%r - (1%r - zb) = zb by ring.
by apply mulr_ge0; [smt(ge0_Q) | apply bt_ge0].
qed.

lemma public_cumulative_lottery &m :
  Pr[Count(A).main() @ &m : res] <= Q%r * bt n zb t.
proof.
rewrite (count_lro &m).
have -> : Pr[R.MainD(D, R.LRO).distinguish() @ &m : res]
          = Pr[R.MainD(D, R.RO).distinguish() @ &m : res].
- have hll : forall (c : cell), is_lossless ((fun (_ : cell) => [0 .. M - 1]) c).
  + by move=> c /=; apply dinter_ll; smt(ge1_M).
  byequiv (: ={glob A, CO.mh, CO.caps, arg} ==> ={res}) => //.
  by symmetry; conseq (R.FullEager.RO_LRO D hll) => /> /#.
by rewrite (ro_crl &m) (crl_cr &m) (gr_bound &m).
qed.

end section Counting.

end Counting.
