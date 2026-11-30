(* ==================================================================== *)
(* Consistency of the global axioms.                                    *)
(*                                                                      *)
(* A global axiom is assumed by every theorem of the development, so    *)
(* contradictory global axioms would make all of them vacuous.  This    *)
(* file gives three models.                                             *)
(*                                                                      *)
(* 1. Model clones LotteryBounds, the top theory of the generic STMS    *)
(*    chain.  It is degenerate: n = t = Nmax = W_max = 1, M = 2, phi    *)
(*    the identity, a VC that never commits.                            *)
(* 2. SModel clones SchnorrMS over the group Z_2; SInputModel supplies  *)
(*    the finite Schnorr-input enumeration required by SchnorrOracle.  *)
(* 3. Combined clones SchnorrSTMSFinal, the top of the end-to-end       *)
(*    Schnorr STMS chain.  It contains SchnorrProduct (hence SchnorrMS) *)
(*    as S and STMSMachineFinalize (hence LotteryBounds) as T, over     *)
(*    shared types, with the encoding axioms relating them.  So it      *)
(*    subsumes 1 and 2.  Besides its global axioms, the model satisfies *)
(*    every premise of schnorr_end_to_end_vc_ddh_security: phi is the   *)
(*    paper's phi(r) = 1 - (1-f)^r with f = 1/2, W_max <= f(1-f)M,      *)
(*    the VC is perfectly correct, the lottery encoding parses, the     *)
(*    counts satisfy schnorr_count_parameters, and the explicit         *)
(*    adversary, PS and extractor kernels satisfy the losslessness,     *)
(*    budget and setup-simulation premises.  combined_end_to_end is the *)
(*    final theorem instantiated in this model with no premises left.   *)
(*                                                                      *)
(* All models show consistency only.  The parameters are small (group  *)
(* order 2), so the instantiated bound is trivial.  (The coverage tail  *)
(* is a proved lemma of STMSCorr, not an axiom, so it needs no model.)  *)
(*                                                                      *)
(* Every clone below uses "proof *", which turns all of its axioms     *)
(* into obligations.  EasyCrypt refuses any later declaration while one *)
(* is open ("cannot process ... inside a proof script"); only at the    *)
(* end of a file would an open obligation pass silently.  Each clone    *)
(* here is followed by further declarations, so a missing realize      *)
(* fails compilation.  (easycrypt cli lists open obligations as         *)
(* "Remaining lemmas to prove".)  The section hypotheses (declare      *)
(* axiom) are premises of the theorems, not global axioms; for the      *)
(* final theorem they are discharged in model 3.                        *)
(* ==================================================================== *)
require import AllCore List Distr RealExp.
require LotteryBounds SchnorrMS SchnorrSTMSFinal FinType.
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
realize M_ge1        by done.
realize alpha_bounds by done.
realize beta_bounds  by done.
realize ge1_qgen     by done.

realize phi_range by done.

realize enc_top_inj  by move=> x y; smt().
realize enc_full_inj by move=> x y; smt().
realize enc_top_full by done.

realize enc_lot_idx by move=> x j z; case: (j = 1).
realize enc_lot_distinct by move=> x j j' z /=; case: (j = 1); case: (j' = 1).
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
  type hk       <- bool,
  type sproj    <- Z2.zmod,
  op   msp_dom  <- (fun _ => true),
  op   dhk1     <- dunit false,
  op   dhk2     <- dunit true,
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
realize dhk1_ll by apply dunit_ll.
realize dhk2_ll by apply dunit_ll.
realize enc_inj by done.
realize dh_ll by apply dunit_ll.

lemma schnorr_distinct_hash_keys (O <: SModel.MS.Oracle) :
  phoare [SModel.Schnorr(O).setup : true ==> res = (false, true)] = 1%r.
proof. by proc; auto => />; smt(dunit_ll supp_dunit). qed.

(* The additional finite Schnorr-input assumption used by SchnorrOracle
   also has a model with these same group/message/hash-key choices.
   Enumerate all six group fields of an H_2 transcript. *)
op schnorr_inputs = undup (flatten (map (fun k =>
  SModel.Q1 k tt :: map (fun (xs : Z2.zmod list) =>
    SModel.Q2 k (tt, nth witness xs 0, nth witness xs 1,
      nth witness xs 2, nth witness xs 3, nth witness xs 4, nth witness xs 5))
    (alltuples 6 (map Z2.ZModRing.inzmod (range 0 2)))) [false; true])).

lemma schnorr_inputs_full (x : SModel.in_t) : x \in schnorr_inputs.
proof.
rewrite /schnorr_inputs mem_undup -flatten_mapP.
case: x => [k m | k tr]; exists k; split; 1,3: by case: k.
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

(* -------------------------------------------------------------------- *)
(* The combined Schnorr STMS theory (SchnorrSTMSFinal).                 *)
(*                                                                      *)
(* Group Z_2 (as above), projections are group elements, hash keys     *)
(* unit.  STMS: n = t = Nmax = W_max = 1, M = 4, f = 1/2, so           *)
(* W_max = f(1-f)M.  Commitments, openings, tags and bodies are unit,   *)
(* so valid topics and messages are finite; the four MS messages tag   *)
(* valid and malformed topics and full messages.  The VC accepts every  *)
(* position in [1..Nmax]: perfectly correct, not binding (binding      *)
(* enters the theorem only as a reduction advantage).  The lottery     *)
(* domain is message * projection (j = 1 is the only index), with a     *)
(* unit lottery key.  The kernels stop immediately; the PS and the     *)
(* extractor output the same (default) parameters.  Query capacities    *)
(* are the least values meeting schnorr_count_parameters for            *)
(* kernel_cap = 0.                                                      *)
(* -------------------------------------------------------------------- *)
type smsg = [ TopOk | TopBad | FullOk | FullBad ].
op smsgs = [TopOk; TopBad; FullOk; FullBad].
op zs = map Z2.ZModRing.inzmod (range 0 2).

lemma smsgs_full m : m \in smsgs.
proof. by case: m. qed.

lemma b2i_true (b : bool) : b => b2i b = 1.
proof. by move=> ->. qed.

lemma zs_full (z : Z2.zmod) : z \in zs.
proof. by rewrite -has_pred1 has_count; have := Z2.ZModC.elems_spec z; rewrite /zs => ->. qed.

(* Lexicographic order on integer lists; enc_lex compares the integer *)
(* fields of a share and the residues of its group/exponent fields.   *)
op lexl (a b : int list) : bool =
  with a = [] => true
  with a = x :: xs => b <> [] /\ (x < head 0 b \/ x = head 0 b /\ lexl xs (behead b)).

lemma lexl_total a b : lexl a b \/ lexl b a.
proof. by elim: a b => [|x xs ih] [|y ys] //=; smt(). qed.
lemma lexl_anti a b : lexl a b => lexl b a => a = b.
proof. by elim: a b => [|x xs ih] [|y ys] //=; smt(). qed.
lemma lexl_trans a b c : lexl a b => lexl b c => lexl a c.
proof. by elim: a b c => [|x xs ih] [|y ys] [|z zs'] //=; smt(). qed.

op trs = flatten (map (fun m => map (fun (xs : Z2.zmod list) =>
  (m, nth witness xs 0, nth witness xs 1, nth witness xs 2,
      nth witness xs 3, nth witness xs 4, nth witness xs 5))
  (alltuples 6 zs)) smsgs).

clone SchnorrSTMSFinal as Combined with
  type S.G.group <- Z2.zmod,
  op   S.G.elems <- map Z2.ZModRing.inzmod (range 0 2),
  op   S.G.e     <- Z2.ZModC.e,
  op   S.G.( * ) <- Z2.ZModC.( * ),
  op   S.G.inv   <- Z2.ZModC.inv,
  op   S.G.g     <- Z2.ZModC.g,
  type S.msg     <- smsg,
  type S.hk      <- unit,
  type S.sproj   <- Z2.zmod,
  type S.aux_in  <- unit,
  type S.aux_out <- unit,
  op   S.msp_dom <- predT,
  op   S.dhk1    <- dunit tt,
  op   S.dhk2    <- dunit tt,
  op   S.enc     <- (fun (x : Z2.zmod) => x),
  op   S.dh      <- dunit witness,
  op   S.dAux    <- dunit witness,
  op   S.InputFin.enum <- undup (map (Combined.S.Q1 tt) smsgs ++ map (Combined.S.Q2 tt) trs),
  op   S.qchal   <- 1604,
  op   S.qsign   <- 0,
  op   S.qsign_pred <- 399,
  op   S.qgen    <- 1,
  op   S.kout    <- 1,
  type hin           <- smsg * Z2.zmod,
  type lottery_key   <- unit,
  type lottery_input <- smsg * Z2.zmod,
  op   lottery_encode <- (fun (_ : unit) (z : smsg * Z2.zmod) => z),
  op   ps_aux    <- predT,
  op   kernel_cap <- 0,
  type T.com     <- unit,
  type T.aux     <- unit,
  type T.opening <- unit,
  type T.vc_pp   <- unit,
  type T.utag    <- unit,
  type T.body    <- unit,
  type T.astate  <- unit,
  type T.pstate  <- unit,
  type T.xstate  <- unit,
  op   T.n       <- 1,
  op   T.t       <- 1,
  op   T.nmax    <- 1,
  op   T.wmax    <- 1,
  op   T.M       <- 4,
  op   T.f       <- inv 2%r,
  op   T.phi     <- (fun r => 1%r - exp (r * ln (1%r - inv 2%r))),
  op   T.alpha   <- 0%r,
  op   T.beta_   <- 1%r,
  op   T.qgen    <- 1,
  op   T.qlot    <- 400,
  op   T.nN      <- 1,
  op   T.enc_top  <- (fun (x : Combined.T.topic) =>
                       if 1 <= x.`1.`2 <= 1 /\ 0 < x.`1.`3 <= 1 then TopOk else TopBad),
  op   T.enc_full <- (fun (m : Combined.T.msg) =>
                       if 1 <= m.`1.`1.`2 <= 1 /\ 0 < m.`1.`1.`3 <= 1 then FullOk else FullBad),
  op   T.enc_lot  <- (fun (x : smsg) (j : int) (z : Z2.zmod) =>
                       if j = 1 then Some (x, z) else None),
  op   T.app_msp  <- predT,
  op   T.enc_lex  = (fun (e1 e2 : Combined.T.share_enc) => lexl
         [e1.`1; e1.`2; Z2.ZModRing.asint e1.`3; e1.`4;
          Z2.ZModRing.asint e1.`6.`1; Combined.S.GP.ZModE.asint e1.`6.`2; Combined.S.GP.ZModE.asint e1.`6.`3;
          Z2.ZModRing.asint e1.`7.`1; Combined.S.GP.ZModE.asint e1.`7.`2; Combined.S.GP.ZModE.asint e1.`7.`3]
         [e2.`1; e2.`2; Z2.ZModRing.asint e2.`3; e2.`4;
          Z2.ZModRing.asint e2.`6.`1; Combined.S.GP.ZModE.asint e2.`6.`2; Combined.S.GP.ZModE.asint e2.`6.`3;
          Z2.ZModRing.asint e2.`7.`1; Combined.S.GP.ZModE.asint e2.`7.`2; Combined.S.GP.ZModE.asint e2.`7.`3]),
  op   T.VC.dsetup <- dunit tt,
  op   T.VC.commit = (fun (_ : unit) (y : Combined.T.entry list) =>
                         if 1 <= size y <= 1 /\ all Combined.T.registry_entry_ok y then Some (tt, tt) else None),
  op   T.VC.vopen  <- (fun (_ _ _ : unit) (_ : int) => Some tt),
  op   T.VC.verify <- (fun (_ _ : unit) (i : int) (_ : Combined.T.entry) (_ : unit) => 1 <= i <= 1),
  op   T.HinFin.enum <- undup (allpairs (fun (m : smsg) (z : Z2.zmod) => (m, z)) smsgs zs),
  op   T.hpar    <- (fun (h : smsg * Z2.zmod) => Some (tt, h)),
  op   T.lottery_keys <- dunit tt,
  op   T.abudget <- (fun _ => 0),
  op   T.pbudget <- (fun _ => 0),
  op   T.xbudget <- (fun _ => 0),
  op   T.AM.start <- (fun _ => dunit (tt, Combined.T.AM.Done None)),
  op   T.AM.step  <- (fun _ _ => dunit (tt, Combined.T.AM.Done None)),
  op   T.PM.start <- (fun _ => dunit (tt, Combined.T.PM.Done (Some (Combined.T.PParameters witness)))),
  op   T.PM.step  <- (fun _ _ => dunit (tt, Combined.T.PM.Done None)),
  op   T.XM.start <- (fun _ => dunit (tt, Combined.T.XM.Done (Some (Combined.T.XParameters (witness, witness))))),
  op   T.XM.step  <- (fun _ _ => dunit (tt, Combined.T.XM.Done None))
proof *.


realize S.G.elems_spec by apply Z2.ZModC.elems_spec.
realize S.G.mulcC      by apply Z2.ZModC.mulcC.
realize S.G.mul1c      by apply Z2.ZModC.mul1c.
realize S.G.mulcA      by apply Z2.ZModC.mulcA.
realize S.G.mulVc      by apply Z2.ZModC.mulVc.
realize S.G.monogenous by apply Z2.ZModC.monogenous.
realize S.prime_order.
proof.
have -> : Combined.S.G.order = 2 by rewrite /Combined.S.G.order size_map size_range.
by apply IntDiv.prime2.
qed.
realize S.dhk1_ll by apply dunit_ll.
realize S.dhk2_ll by apply dunit_ll.
realize S.enc_inj by done.
realize S.dh_ll   by apply dunit_ll.
realize S.dAux_ll by apply dunit_ll.
realize S.InputFin.enum_spec.
proof.
move=> x; rewrite count_uniq_mem 1:undup_uniq mem_undup mem_cat; apply b2i_true.
case: x => [k m | k tr]; case: k.
- by left; apply/mapP; exists m; rewrite smsgs_full.
right; apply/mapP; exists tr => /=; rewrite /trs -flatten_mapP.
case: tr => m a b c d e f; exists m; rewrite smsgs_full /=.
apply/mapP; exists [a; b; c; d; e; f] => /=.
by rewrite alltuplesP /= !zs_full.
qed.

realize T.M_ge1     by done.
realize T.ge1_t     by done.
realize T.t_le_n    by done.
realize T.ge1_nmax  by done.
realize T.ge1_wmax  by done.
realize T.ge1_qgen  by done.
realize T.alpha_bounds by done.
realize T.beta_bounds  by done.

realize T.HinFin.enum_spec.
proof.
move=> [m z]; rewrite count_uniq_mem 1:undup_uniq mem_undup allpairsP; apply b2i_true.
by exists (m, z); rewrite smsgs_full zs_full.
qed.

(* phi(r) = 1 - (1/2)^r maps [0,1] into [0,1/2]. *)
realize T.phi_range.
proof.
move=> r [h0 h1].
have hl : ln (1%r - inv 2%r) < 0%r.
- have -> : 1%r - inv 2%r = inv 2%r by smt().
  by rewrite lnV //; smt(ln_gt0).
have hm : r * ln (1%r - inv 2%r) <= 0%r by smt().
have : exp (r * ln (1%r - inv 2%r)) <= 1%r.
- by have := exp_mono (r * ln (1%r - inv 2%r)) 0%r; rewrite exp0 /#.
smt(exp_gt0).
qed.

realize T.VC.dsetup_ll   by apply dunit_ll.
realize T.VC.commit_size by move=> pp y; rewrite /Combined.T.VC.commit /=; case: (1 <= size y <= 1) => //= _.
realize T.VC.verify_pos  by done.

realize T.enc_top_inj.
proof.
move=> [[c a b] u] [[c' a' b'] u']; rewrite /Combined.T.topic_valid /=.
by case: c c' u u' => [] [] [] [] /=; smt().
qed.
realize T.enc_full_inj.
proof.
move=> [[[c a b] u] v] [[[c' a' b'] u'] v']; rewrite /Combined.T.topic_valid /=.
by case: c c' u u' v v' => [] [] [] [] [] [] /=; smt().
qed.
realize T.enc_top_full by move=> x m /=; smt().
realize T.enc_lot_idx  by move=> x j z /=; case: (j = 1).
realize T.enc_lot_distinct by move=> x j j' z /=; case: (j = 1); case: (j' = 1).
realize T.enc_lot_inj  by move=> x j z x' j' z' /=; case: (j = 1); case: (j' = 1).
realize T.app_msp_ms   by done.

realize T.enc_lex_total by move=> e1 e2; apply lexl_total.
realize T.enc_lex_anti.
proof.
move=> [a1 b1 c1 d1 u1 [g1 x1 y1] [h1 v1 w1]] [a2 b2 c2 d2 u2 [g2 x2 y2] [h2 v2 w2]].
rewrite /Combined.T.enc_lex => l12 l21; have /= := lexl_anti _ _ l12 l21.
move=> hk {l12 l21}; move: hk; case: u1 u2 => [] [] /=.
smt(Z2.ZModRing.asint_inj Combined.S.GP.ZModE.asint_inj).
qed.
realize T.enc_lex_trans by move=> e1 e2 e3; apply lexl_trans.


(* The premises of schnorr_end_to_end_vc_ddh_security in this model.   *)
lemma combined_phi_exp : Combined.T.phi_exp.
proof. by rewrite /Combined.T.phi_exp /=; smt(). qed.

lemma combined_threshold : 1%r <= inv 2%r * (1%r - inv 2%r) * 4%r.
proof. by smt(). qed.

(* An out-of-domain threshold is rejected even on a vector of valid length. *)
lemma combined_vc_rejects_invalid_threshold :
  Combined.T.VC.commit tt [(None, 5)] = None.
proof. by rewrite /Combined.T.VC.commit /Combined.T.registry_entry_ok. qed.

lemma combined_vc_correct : Combined.T.VC.perfectly_correct.
proof. by rewrite /Combined.T.VC.perfectly_correct /Combined.T.VC.commit => pp y i _ hy hi hok; exists tt tt tt => /= /#. qed.

lemma combined_counts : Combined.schnorr_count_parameters.
proof.
by rewrite /Combined.schnorr_count_parameters /Combined.aggregate_challenge_bound /Combined.lottery_challenge_bound
  /Combined.query_step_cost /Combined.budget_stride /Combined.T.run_astride /Combined.T.run_pstride /Combined.proof_query_cost.
qed.

lemma combined_qlot : 7 * Combined.budget_stride + max 0 1 <= 400.
proof. by rewrite /Combined.budget_stride /Combined.T.run_astride /Combined.T.run_pstride. qed.

lemma combined_setup_sim :
  equiv [Combined.T.MachinePS(Combined.T.RS(Combined.Schnorr,Combined.Hash,Combined.T.FO),Combined.T.FO).setup ~
         Combined.T.Extractor(Combined.T.PS.Traced(Combined.T.FO)).setup_plus :
    ={arg,Combined.T.FO.h,glob Combined.T.MachinePS,glob Combined.Schnorr,glob Combined.Hash} ==>
    res{1}=res{2}.`1 /\ ={Combined.T.FO.h,glob Combined.T.MachinePS,glob Combined.Schnorr,glob Combined.Hash}].
proof.
proc; inline *.
rcondf{1} 6; 1: by auto.
rcondf{2} 6; 1: by auto.
rcondt{1} 8; 1: by auto => /> ? /supp_dunit ->.
rcondt{2} 8; 1: by auto => /> ? /supp_dunit ->.
match PParameters {1} 8; 1: by auto => /> ? /supp_dunit -> /=; exists witness.
match XParameters {2} 8; 1: by auto => /> ? /supp_dunit -> /=; exists (witness, witness).
wp; rnd{2}; rnd{1}; auto => />.
split; 1: exact dunit_ll.
move=> _ ? /supp_dunit -> /=; split; 1: exact dunit_ll.
by move=> _ ? /supp_dunit ->.
qed.

(* [cor:public-ro-revisited] as mechanized: the final theorem applies   *)
(* to this model with every premise discharged.                         *)
lemma combined_end_to_end &m :
 Pr[Combined.T.STMS.UF(Combined.T.STMSc(Combined.Schnorr,Combined.Hash,Combined.T.MachinePS),Combined.T.FO,Combined.T.Adversary).main() @ &m : res]
 <= Pr[Combined.T.PS.Extract(Combined.T.RS(Combined.Schnorr,Combined.Hash),Combined.T.MachinePS,Combined.T.Extractor,Combined.T.FO,
      Combined.T.BPS(Combined.Schnorr,Combined.Hash,Combined.T.MachinePS,Combined.T.Adversary)).main() @ &m : res]
  + Pr[Combined.T.VC.Binding(Combined.T.BBind(Combined.Schnorr,Combined.Hash,Combined.T.MachinePS,Combined.T.FO,
      Combined.T.BAvk(Combined.Schnorr,Combined.Hash,Combined.T.MachinePS,Combined.T.Adversary))).main() @ &m : res]
  + Pr[Combined.T.VC.Binding(Combined.T.BVC(Combined.Schnorr,Combined.Hash,Combined.T.MachinePS,Combined.T.Extractor,Combined.T.Adversary)).main() @ &m : res]
  + Combined.schnorr_aggregate_error
     (`|Pr[Combined.S.DDH1(Combined.S.B(Combined.S.CA(Combined.S.AggWithAux(Combined.LiftAggregate(Combined.SchnorrAggregate))))).main() @ &m : res]
      -Pr[Combined.S.DDH0(Combined.S.B(Combined.S.CA(Combined.S.AggWithAux(Combined.LiftAggregate(Combined.SchnorrAggregate))))).main() @ &m : res]|)
  + sqrt(400%r * Pr[Combined.T.VC.Binding(Combined.RegistryBindingVC(Combined.T.CFix(Combined.T.ALI(Combined.Schnorr,Combined.Hash),Combined.T.BFix(Combined.T.BlotScheduler)))).main() @ &m : res])
  + (1604+1)%r/Combined.S.G.order%r
  + (1*400)%r * Combined.schnorr_prediction_error
     (`|Pr[Combined.S.DDH1(Combined.S.BP(Combined.S.PredWithAux(Combined.LiftPrediction(Combined.SchnorrPrediction)))).main() @ &m : res]
      -Pr[Combined.S.DDH0(Combined.S.BP(Combined.S.PredWithAux(Combined.LiftPrediction(Combined.SchnorrPrediction)))).main() @ &m : res]|)
  + 400%r * LotteryCount.bt 1 (1%r - exp (0%r * ln (1%r - inv 2%r))) 1.
proof.
apply (Combined.schnorr_end_to_end_vc_ddh_security _ _ _ _ _ _ _ _ _ _ _ _ _
  combined_phi_exp combined_setup_sim &m combined_threshold combined_vc_correct
  combined_counts combined_qlot _) => //; by move=> *; apply dunit_ll.
qed.
