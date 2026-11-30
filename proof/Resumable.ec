(* Explicit-state, bounded oracle computations.
   A computation yields each external request; its local randomized step
   is a distribution, with no hidden mutable state or oracle access.
   Snapshots include the pending request and remaining step budget.
   No representation of arbitrary EasyCrypt modules is assumed. *)
require import AllCore Distr.

type input, query, answer, output, state.

type command = [ Ask of query | Done of output option ].

op asking (c : command) = with c = Ask _ => true with c = Done _ => false.
op question (c : command) = with c = Ask q => q with c = Done _ => witness.
op result (c : command) = with c = Ask _ => None with c = Done r => r.

op start : input -> (state * command) distr.
op step : state -> answer -> (state * command) distr.

type snapshot = state * command * int.

module type Oracle = {
  proc get(q : query) : answer
}.

module Machine = {
  var st : state
  var cmd : command
  var fuel : int

  proc init(x : input, budget : int) : command = {
    var p;
    p <$ start x;
    (st, cmd) <- p;
    fuel <- max 0 budget;
    return cmd;
  }

  proc next(a : answer) : command = {
    var p;
    if (asking cmd) {
      if (0 < fuel) {
        p <$ step st a;
        (st, cmd) <- p;
        fuel <- fuel - 1;
      } else {
        cmd <- Done None;
      }
    }
    return cmd;
  }

  proc getState() : snapshot = {
    return (st, cmd, fuel);
  }

  proc setState(s : snapshot) : unit = {
    (st, cmd, fuel) <- s;
  }
}.

module Run (O : Oracle) = {
  proc main(x : input, budget : int) : output option = {
    var c, a;
    c <@ Machine.init(x, budget);
    while (asking c /\ 0 < Machine.fuel) {
      a <@ O.get(question c);
      c <@ Machine.next(a);
    }
    return result c;
  }
}.

(* Continue from a snapshot, including snapshots whose fuel is already
   exhausted.  This is the entry point needed by a rewinding reduction. *)
module Resume (O : Oracle) = {
  proc main() : output option = {
    var c, a;
    c <- Machine.cmd;
    while (asking c /\ 0 < Machine.fuel) {
      a <@ O.get(question c);
      c <@ Machine.next(a);
    }
    return result c;
  }
}.

(* An ordinary procedure with local execution state. *)
module Direct (O : Oracle) = {
  proc main(x : input, budget : int) : output option = {
    var s, c, f, a, p;
    p <$ start x;
    (s, c) <- p;
    f <- max 0 budget;
    while (asking c /\ 0 < f) {
      a <@ O.get(question c);
      if (0 < f) {
        p <$ step s a;
        (s, c) <- p;
        f <- f - 1;
      } else {
        c <- Done None;
      }
    }
    return result c;
  }
}.

lemma save_exact (s : state) (c : command) (f : int) :
  phoare [Machine.getState : Machine.st = s /\ Machine.cmd = c /\ Machine.fuel = f
    ==> res = (s, c, f) /\ Machine.st = s /\ Machine.cmd = c /\ Machine.fuel = f] = 1%r.
proof. by proc; auto. qed.

lemma restore_exact (snap : snapshot) :
  phoare [Machine.setState : arg = snap
    ==> (Machine.st, Machine.cmd, Machine.fuel) = snap] = 1%r.
proof. by proc; auto => />; case: snap. qed.

section DirectTermination.
declare module O <: Oracle.
declare axiom start_ll x : is_lossless (start x).
declare axiom step_ll s a : is_lossless (step s a).
declare axiom oracle_ll : islossless O.get.

lemma direct_ll : islossless Direct(O).main.
proof.
proc.
while (0 <= f) (if asking c then f + 1 else 0).
- move=> z.
  seq 1 : (0 <= f /\ asking c /\ f + 1 = z) 1%r 1%r 0%r 0%r => //.
  + by call oracle_ll; auto => />; smt().
  + by if; auto => />; smt(step_ll).
  by hoare; call (_ : true); auto => />; smt().
by auto => />; smt(start_ll).
qed.
end section DirectTermination.

section Execution.
declare module O <: Oracle {-Machine}.

lemma direct_run : equiv [Direct(O).main ~ Run(O).main :
  ={arg, glob O} ==> ={res, glob O}].
proof.
proc; inline Machine.init.
while (={c, glob O} /\ s{1} = Machine.st{2} /\ f{1} = Machine.fuel{2}
       /\ c{2} = Machine.cmd{2}).
- inline Machine.next.
  rcondt{2} 3.
  + by move=> &m; wp; call (_ : true); auto.
  seq 1 2 : (={glob O} /\ a{1} = a0{2} /\ s{1} = Machine.st{2}
             /\ f{1} = Machine.fuel{2}).
  + by wp; call (_ : true); auto.
  by wp; if => //; auto.
by auto.
qed.

declare axiom start_ll x : is_lossless (start x).
declare axiom step_ll s a : is_lossless (step s a).
declare axiom oracle_ll : islossless O.get.

lemma next_progress (f : int) :
  hoare [Machine.next : 0 <= f /\ Machine.fuel = f /\ asking Machine.cmd
    ==> 0 <= Machine.fuel /\ (asking res => Machine.fuel < f)].
proof. by proc; sp; if; [if; auto => /> /# | auto]. qed.

lemma next_ll : islossless Machine.next.
proof. by proc; if; [if; auto => />; smt(step_ll) | auto]. qed.

lemma resume_ll : islossless Resume(O).main.
proof.
proc.
while (c = Machine.cmd)
      (if asking c then max 0 Machine.fuel + 1 else 0).
- move=> z.
  seq 1 : (c = Machine.cmd /\ asking c /\ max 0 Machine.fuel + 1 = z)
    1%r 1%r 0%r 0%r => //.
  + by call oracle_ll; auto => />; smt().
  + inline Machine.next; rcondt 2; 1: by auto.
    sp; if; auto => />; smt(step_ll).
  by hoare; call (_ : true); auto => />; smt().
by auto => />; smt().
qed.
end section Execution.

(* A ghost counter checks the budget on actual handler calls. *)
module Count (O : Oracle) : Oracle = {
  var calls : int
  proc get(q : query) : answer = {
    var a;
    calls <- calls + 1;
    a <@ O.get(q);
    return a;
  }
}.

section QueryBudget.
declare module O <: Oracle {-Count}.

local lemma counted_call c :
  hoare [Count(O).get : Count.calls = c ==> Count.calls = c + 1].
proof. by proc; call (_ : true); auto. qed.

lemma direct_query_bound b c :
  hoare [Direct(Count(O)).main : budget = b /\ Count.calls = c
    ==> Count.calls <= c + max 0 b].
proof.
proc.
while (0 <= f /\ Count.calls + f <= c + max 0 b).
- seq 1 : (0 < f /\ Count.calls + f <= c + max 0 b + 1).
  + by exlim Count.calls => c0; ecall (counted_call c0); auto => /> /#.
  by if; auto => /> /#.
by auto => />; smt().
qed.
end section QueryBudget.
