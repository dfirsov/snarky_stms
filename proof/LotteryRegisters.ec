(* The saved registers of the lottery reduction depend on public data
   types and on the adversary interface, independently of the oracle law. *)
require import AllCore List FMap FSet.

type ('ms_pp, 'vc_pp, 'hk, 'sk, 'vk, 'ms_msg, 'hin, 'ustep, 'uout) registers = {
  bv_pms  : 'ms_pp;
  bv_pvc  : 'vc_pp;
  bv_hk   : 'hk;
  bv_ws   : int list;
  bv_nn   : int;
  bv_ww   : int;
  bv_sk   : (int, 'sk) fmap;
  bv_vk   : (int, 'vk) fmap;
  bv_hon  : int fset;
  bv_cor  : int fset;
  bv_rvld : ('ms_msg, int fset) fmap;
  bv_lt   : ('hin, int) fmap;
  bv_dc   : ('ms_msg, int) fmap;
  bv_kd   : int;
  bv_st   : 'ustep;
  bv_ph   : int;
  bv_fo   : 'uout;
  bv_ok1  : bool;
  bv_wn   : bool;
  bv_lw   : int;
  bv_yw   : 'vk option list * int list;
}.
