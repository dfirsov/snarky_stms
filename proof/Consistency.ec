(* ==================================================================== *)
(* Consistency of the global axioms.                                    *)
(*                                                                      *)
(* A global axiom is assumed by every theorem of the development, so    *)
(* contradictory global axioms would make all of them vacuous.  This    *)
(* file clones LotteryBounds, the top theory of the STMS chain, which  *)
(* includes all the other STMS theories, and the separate theory        *)
(* SchnorrMS, with concrete parameters, and proves every global axiom   *)
(* of the development (see HYPOTHESES.md, "Global axioms") for them.    *)
(* The final SInputModel supplies the additional finite Schnorr-input  *)
(* enumeration required by SchnorrOracle.                              *)
(* Hence the axioms have a model.                                       *)
(*                                                                      *)
(* EasyCrypt does not report the axioms that a clone leaves unproved,   *)
(* so the list below was compiled by hand: the axioms and [lossless]    *)
(* operators of proof/*.eca, and of the library theories they clone     *)
(* (only FinType has one).  The section hypotheses (declare axiom) are  *)
(* premises of the theorems and are not covered here.                   *)
(*                                                                      *)
(* The model is degenerate: n = t = Nmax = W_max = 1, M = 2, phi the     *)
(* identity.                                                            *)
(* It shows consistency only.  In particular the premise                *)
(* t/n < phi(beta) - Nmax/M of coverage_tail fails, so this model does  *)
(* not test the Chernoff bound itself.                                  *)
(* ==================================================================== *)
require import AllCore List Distr.
require LotteryBounds SchnorrMS FinType.
require (*--*) Group.

(* MS messages: tagged topics and tagged full messages.                 *)
type tmsg = [
  | MT of (int * int * int) * int
  | MB of ((int * int * int) * int) * int
].

(* A lexicographic order on the share fields.  The key, opening and     *)
(* signature types are unit, so the integer fields determine a share.   *)
type senc = int * int * unit * int * unit * unit * unit.

op lex (e1 e2 : senc) =
     e1.`1 < e2.`1
  \/ e1.`1 = e2.`1 /\ (e1.`2 < e2.`2
  \/ e1.`2 = e2.`2 /\ e1.`4 <= e2.`4).

clone LotteryBounds as Model with
  type ms_pp   <- int,
  type vk      <- unit,
  type ms_msg  <- tmsg,
  type sig     <- unit,
  type opening <- unit,
  type com     <- int,
  type utag    <- int,
  type body    <- int,
  type vc_pp   <- int,
  type hin     <- unit,
  type sproj   <- int,
  type lin     <- tmsg * int * int,
  op   n       <- 1,
  op   t       <- 1,
  op   nmax    <- 1,
  op   wmax    <- 1,
  op   M       <- 2,
  op   phi     <- (fun (r : real) => r),
  op   alpha   <- 0%r,
  op   beta_   <- 1%r,
  op   qgen    <- 1,
  op   enc_top  <- MT,
  op   enc_full <- MB,
  op   enc_lot  <- (fun (x : tmsg) (j : int) (z : int) =>
                      if j = 1 then Some (x, j, z) else None),
  op   app_msp  <- (fun _ => true),
  op   MS.msp   <- (fun _ _ => true),
  op   enc_lex  <- lex,
  op   VC.dsetup <- dunit 0,
  op   VC.commit <- (fun _ _ => None),
  op   VC.verify <- (fun _ _ _ _ _ => false),
  op   dO       <- dunit witness,
  op   HinFin.enum <- [tt]
proof *.

realize ge1_t        by done.
realize t_le_n       by done.
realize ge1_nmax     by done.
realize ge1_wmax     by done.
realize M_ge2        by done.
realize alpha_bounds by done.
realize beta_bounds  by done.
realize ge1_qgen     by done.

realize phi_range by done.

realize enc_top_inj  by move=> x y; smt().
realize enc_full_inj by move=> x y; smt().
realize enc_top_full by done.

realize enc_lot_idx by move=> x j z; case: (j = 1).
realize enc_lot_inj by move=> x j z x' j' z' /=; case: (j = 1); case: (j' = 1).

realize app_msp_ms by done.

realize enc_lex_total by rewrite /lex; smt().
realize enc_lex_anti.
proof.
move=> [a1 b1 c1 d1 e1 f1 g1] [a2 b2 c2 d2 e2 f2 g2]; rewrite /lex /=.
by case: c1 c2 e1 e2 f1 f2 g1 g2 => [] [] [] [] [] [] [] []; smt().
qed.
realize enc_lex_trans by rewrite /lex; smt().

realize VC.dsetup_ll  by apply dunit_ll.
realize VC.commit_size by done.
realize VC.verify_pos  by done.

realize dO_ll by apply dunit_ll.

realize HinFin.enum_spec by case.

(* The premise t/n < phi(beta) - Nmax/M fails: 1 < 1/2 is false.        *)
realize coverage_tail.
proof. by move=> ws ww _ _; rewrite /bminus /=; smt(). qed.

(* -------------------------------------------------------------------- *)
(* SchnorrMS ([sec:schnorr-ms]): a separate theory, with its own global  *)
(* axioms.  Model: the additive group Z_2 (prime order 2), generator 1;  *)
(* projections are group elements and enc is the identity.             *)
(* -------------------------------------------------------------------- *)
clone Group.ZModPCyclic as Z2 with
  op order <- 2
proof ge2_order by done.

clone SchnorrMS as SModel with
  type G.group  <- Z2.zmod,
  op   G.elems  <- map Z2.ZModRing.inzmod (range 0 2),
  op   G.e      <- Z2.ZModC.e,
  op   G.( * )  <- Z2.ZModC.( * ),
  op   G.inv    <- Z2.ZModC.inv,
  op   G.g      <- Z2.ZModC.g,
  type msg      <- unit,
  type hk       <- unit,
  type sproj    <- Z2.zmod,
  op   msp_dom  <- (fun _ => true),
  op   dhk      <- dunit tt,
  op   enc      <- (fun (x : Z2.zmod) => x),
  op   dh       <- dunit witness
proof *.

realize G.elems_spec    by apply Z2.ZModC.elems_spec.
realize G.mulcC         by apply Z2.ZModC.mulcC.
realize G.mul1c         by apply Z2.ZModC.mul1c.
realize G.mulcA         by apply Z2.ZModC.mulcA.
realize G.mulVc         by apply Z2.ZModC.mulVc.
realize G.monogenous    by apply Z2.ZModC.monogenous.
realize prime_order.
proof.
have -> : SModel.G.order = 2.
+ by rewrite /SModel.G.order size_map size_range.
by apply IntDiv.prime2.
qed.
realize dhk_ll by apply dunit_ll.
realize enc_inj by done.
realize dh_ll by apply dunit_ll.

(* The additional finite Schnorr-input assumption used by SchnorrOracle
   also has a model with these same group/message/hash-key choices.
   Enumerate all six group fields of an H_2 transcript. *)
op schnorr_inputs = undup
  (SModel.Q1 tt tt :: map (fun (xs : Z2.zmod list) =>
     SModel.Q2 tt (tt, nth witness xs 0, nth witness xs 1,
       nth witness xs 2, nth witness xs 3, nth witness xs 4, nth witness xs 5))
     (alltuples 6 (map Z2.ZModRing.inzmod (range 0 2)))).

lemma schnorr_inputs_full (x : SModel.in_t) : x \in schnorr_inputs.
proof.
rewrite /schnorr_inputs mem_undup /=.
case: x => [k m | k tr]; case: k => /=.
- by case: m.
case: tr => m a b c d e f; case: m => /=.
apply/mapP; exists [a; b; c; d; e; f]; split => //.
by rewrite alltuplesP /= !SModel.G.elemsP.
qed.

clone FinType.FinType as SInputModel with
  type t <- SModel.in_t,
  op enum <- schnorr_inputs
proof enum_spec.
realize enum_spec.
proof.
move=> x; rewrite count_uniq_mem.
- by apply undup_uniq.
by rewrite schnorr_inputs_full.
qed.
