# EasyCrypt vs. paper theorem statements

Paper revision **`908a98e`**. The paper formulas below abbreviate scheme and security-parameter arguments. Every EasyCrypt code block reproduces a declaration from the current working tree. Section hypotheses and module restrictions also apply. In a probability expression, `@ &m : res` measures the probability that the game returns true from initial memory `&m`.

The verdict for each theorem covers both its mathematical conclusion and its scope. The paper quantifies over uniform efficient reductions across security parameters. The EasyCrypt game lemmas give concrete probability bounds under explicit module contracts. Polynomial running time and the representation of all PPT algorithms remain external.

## Reading the fidelity verdicts

The review covers 15 conclusions in paper revision `908a98e` against the EasyCrypt working tree based on checkpoint `417c5f0`. A matching inequality tells us what follows **once the formal premises hold**. A stronger premise can still exclude a paper-permitted scheme. A different game on the right-hand side also matters because increasing that term makes an upper bound easier to satisfy. The part-by-part notes distinguish exact equality, one-sided game transfers, narrower premises, and operational claims about the reductions.

| Result | Fidelity of the probability statement | Main qualification |
|---|---|---|
| Modular (i), (iv) | Same zero or binding bound | **VC entry-domain gap closed for (i)–(iv).** Correctness covers admissible entries. EasyCrypt still requires deterministic, oracle-free VC operations |
| Modular (ii) | Signed bound implies the paper bound | Deterministic, oracle-free VC operations and explicit component contracts |
| Modular (iii) | Same coefficients, with checked containment for the paper UF source game | Deterministic, oracle-free VC operations and explicit component interfaces. The paper UF success probability is bounded above by the formal one |
| Lottery from binding | Same four terms for STMS.AKey | EasyCrypt uses the STMS commitment and $M \ge 2$. The paper allows any deterministic commitment and $M \ge 1$ |
| Lottery from fixing | Same coefficients and a conditional bound for every paper selector | Same commitment and range specialization. The logged reduction must realize the joint law of declaration observations and valid openings |
| Schnorr (i), (ii), (viii) | Exact perfect properties on typed inputs, for arbitrary fixed oracle functions | Fixed group and typed inputs. Setup permits distinct key distributions |
| Schnorr (iii), (v), (vii) | Same fixed-group DDH losses | Uniform generated-group execution and the scope of the adversary budget contracts |
| Schnorr (iv), (vi) | Same two-term reduction or statistical loss | Typed fixed-group games. Part (vi) uses a uniform oracle-query contract |
| RO hash unpredictability | Same normalized advantage and coefficient for STMS | Key-independent STMS encoding and encodability test, stronger injectivity, finite oracle domain, and integer output range. The real-game query budget matches |

## 1. `thm:stms-modular-security`

Paper statement in [appendixD-stms-security-details.tex](papers/overleaf/appendix/appendixD-stms-security-details.tex), line 49.

**Match verdict. EasyCrypt implies all four paper bounds for the modeled components.** Parts (i), (iii), and (iv) have the same algebraic conclusions in their respective games. Part (ii) proves a tighter signed inequality. The component assumptions differ in generality, particularly for VC randomness and oracle access.

The paper fixes the MS, hash, VC, and proof system for the STMS relation, an augmented setup, and a straight-line extractor. Its standing hypotheses explicitly require perfect individual and aggregate MS correctness, **perfect VC correctness**, and perfect PS completeness. These apply to part (i) as well. [Paper component assumptions](papers/overleaf/2-preliminaries.tex), lines 143–149. The generation budget counts actual fresh key generations. The updated statement drops the general monotonicity requirement on $\varphi$.

### (i) Aggregate-key correctness

**Paper**

$$
\mathrm{Adv}^{\mathrm{Avk\text{-}Corr}}_A=0.
$$

**EasyCrypt**

~~~easycrypt
lemma stms_modular_security_i &m :
  VC.perfectly_correct =>
  Pr[STMS.AvkCorr(STMSc(MSc, H, P), RO, A).main() @ &m : res] = 0%r.
~~~

[STMSAvk.eca](proof/STMSAvk.eca), line 362.

**Fidelity of (i).** Both sides require perfect VC correctness on admissible entries. The STMS instance permits any typed key or empty position and thresholds in $[0,M]$. The lemma `registry_admissible` proves that valid stakes yield such entries. The position-binding game still takes arbitrary adversarial inputs. The concrete model with $M=4$ rejects the singleton vector with threshold 5 and satisfies perfect VC correctness. [Checked witness](proof/Consistency.ec) [Registry construction](proof/STMSConstruction.eca) · [VC correctness game and predicate](proof/VectorCommitment.eca)

### (ii) Aggregate-signature correctness

Both assume a common honest-signature projection and use

$$
\varphi(r)=1-(1-f)^r,\qquad
b_-=\varphi(\beta)-N_{\max}/M,\qquad
t/n<b_-,\qquad
\eta=\frac{(b_--t/n)^2}{2b_-},
$$

**Paper**

$$
\mathrm{Adv}^{\beta\text{-}\mathrm{Agg\text{-}Corr}}_A
\le
\mathrm{Adv}^{\mathrm{AVK\text{-}CR}}_{B_{\rm avk}}
+Q_{\rm gen}\mathrm{Adv}^{\mathrm{RandExt}}_{B_{\rm rand}}
+e^{-\eta n}.
$$

**EasyCrypt**

~~~easycrypt
lemma stms_modular_security_ii &m :
  VC.perfectly_correct =>
  (forall (B <: PS.Adv_Complete {-P, -FO}),
     hoare[PS.Complete(RS(MSc, H), P, FO, B).main : true ==> !res]) =>
  0%r < f < 1%r =>
  phi = (fun r => 1%r - exp (r * ln (1%r - f))) =>
  t%r / n%r < bminus =>
  Pr[STMS.AggCorr(STMSc(MSc, H, P), FO, A).main() @ &m : res]
  <=   Pr[STMS.AvkCR(STMSc(MSc, H, P), FO, BAvkC(MSc, H, P, A)).main() @ &m : res]
     + qgen%r * (2%r * Pr[RandExt(MSc, H, FO, Brand(MSc, H, P, A)).main() @ &m : res] - 1%r)
     + exp (- eta_ * n%r).
~~~

[STMSCorr.eca](proof/STMSCorr.eca), line 4435.

For the same reduction with success probability $p$, EasyCrypt uses $2p-1$ and the paper uses $2|p-\tfrac12|=|2p-1|$. Since $Q_{\rm gen}\ge0$ and $2p-1\le|2p-1|$, the displayed lemma implies the paper inequality. The companion lemma `stms_modular_security_ii_real_budget` transfers the generation budget from the real correctness game. [STMSCorrBudget.eca](proof/STMSCorrBudget.eca)

**Fidelity of (ii).** The proof uses pointwise contracts for honest key generation, signing, defined topic encodings, and aggregation of individually valid signatures. It represents MS message membership and projection as pure operators. Completeness uses honest PS setup. The paper runs augmented setup and requires the same joint public-parameter/oracle distribution, which explains why dropping the unused trapdoor preserves the public experiment. The signed term strengthens the numerical conclusion within this model. The real-experiment fresh-generation budget and the signing/exposure transfer are already checked. The paper also promises at most $2nQ_{\rm sign}$ reveals, $n$ challenges, $Q_{\rm gen}$ terminal reference signatures, and $nQ_{\rm gen}$ terminal hash evaluations. The displayed generic lemma does not export this whole set of cost bounds. [Component contracts](proof/STMSCorr.eca) · [Completeness game](proof/ProofSystem.eca) · [Correctness and budget transfers](proof/STMSPaperGames.eca)

### (iii) Aggregate-signature unforgeability

**Paper**

$$
\begin{aligned}
\mathrm{Adv}^{\alpha\text{-}\mathrm{UF\text{-}CMA}}_A
\le{}&
\mathrm{Adv}^{\mathrm{PS.Extract}}_{B_{\rm PS}}
+\mathrm{Adv}^{\mathrm{AVK\text{-}CR}}_{B_{\rm avk}}
+\mathrm{Adv}^{\mathrm{VC.Binding}}_{B_{\rm VC}}\\
&+2\mathrm{Adv}^{\mathrm{MS.Batch}}_{B_{\rm batch}}
+\mathrm{Adv}^{\mathrm{MS.Agg\text{-}UF}}_{B_{\rm MS}}
+\mathrm{Adv}^{\alpha\text{-}\mathrm{UnGrind}}_{B_{\rm lot}}.
\end{aligned}
$$

**EasyCrypt**

~~~easycrypt
lemma stms_modular_security_iii &m :
  VC.perfectly_correct =>
  Pr[STMS.UF(STMSc(MSc, H, P), FO, A).main() @ &m : res]
  <=   Pr[PS.Extract(RS(MSc, H), P, X, FO, BPS(MSc, H, P, A)).main() @ &m : res]
     + Pr[STMS.AvkCR(STMSc(MSc, H, P), FO, BAvk(MSc, H, P, A)).main() @ &m : res]
     + Pr[VC.Binding(BVC(MSc, H, P, X, A)).main() @ &m : res]
     + 2%r * Pr[MS.Batch(MSc, FO, BBatch(MSc, H, P, X, A)).main() @ &m : res]
     + Pr[MS.AggUF(MSc, FO, BMS(MSc, H, P, X, A)).main() @ &m : res]
     + Pr[UnGrind(MSc, H, FO, Blot(MSc, H, P, X, A)).main() @ &m : res].
~~~

[STMSUF.eca](proof/STMSUF.eca), line 2553.

The six terms agree, including the factor of two on batch soundness. The revised paper and EasyCrypt both give this reduction without requiring the common projection or the exponential form of $\varphi$ in part (iii).

**Fidelity of (iii).** For the construction, `paper_unforgeability` bounds the paper source event by the formal event against an adapter. It accounts for the aggregate-key-dependent message check and the paper signing exposure rule. VC perfect correctness here also ranges over admissible entries. The reduction also requires deterministic public operations for a fixed oracle, private component state, matching augmented setup, separation of the PS trace, and terminating extraction/verification. The generic lemma covers adversary modules under these contracts. The separate bounded-runner restriction of the final Schnorr composition does not apply to this lemma. The paper also gives per-reduction generation, signing/reveal and coefficient-query costs. Those are separate claims from the six-term inequality. Component-game containment on a source event alone cannot replace a formal right-hand term by a smaller paper term for the same adversary. [UF transfer](proof/STMSPaperGames.eca) · [Component game transfers](proof/MSPaperGames.eca) · [Reduction and section premises](proof/STMSUF.eca)

### (iv) Aggregate-key collision resistance

Both assume $\varphi(r)=1-(1-f)^r$ and $W_{\max}\le f(1-f)M$.

**Paper**

$$
\mathrm{Adv}^{\mathrm{AVK\text{-}CR}}_A
\le\mathrm{Adv}^{\mathrm{VC.Binding}}_{B_{\rm bind}}.
$$

**EasyCrypt**

~~~easycrypt
lemma stms_modular_security_iv &m :
  phi_exp => wmax%r <= f * (1%r - f) * M%r =>
  VC.perfectly_correct =>
  Pr[STMS.AvkCR(STMSc(MSc, H, P), RO, A).main() @ &m : res]
  <= Pr[VC.Binding(BBind(MSc, H, P, RO, A)).main() @ &m : res].
~~~

[STMSAvk.eca](proof/STMSAvk.eca), line 154.

**Fidelity of (iv).** The stake-separation condition and the coefficient one on binding agree. `BBind` runs the adversary once and `bind_wit` opens the first differing position in two registries. The paper describes two commitments, two openings, and a linear scan. These operations are visible in the construction, while the lemma measures success probability. In all four parts the paper requires a deterministic commitment *value* and permits randomized auxiliary opening information. An oracle-free pure `commit` returning both value and auxiliary data restricts the component class further. The current paper explicitly admits empty keys and thresholds $0,\ldots,M$ in registry entries. [Binding witness](proof/STMSAvk.eca) · [Paper registry domain](papers/overleaf/appendix/appendixD-stms-security-analysis.tex) · [VC syntax](papers/overleaf/appendix/appendixA-primitive-details.tex)

**Scope.** EasyCrypt uses a pure deterministic VC interface. Both sides require zero VC correctness failures. The paper quantifies over PPT adversaries submitting valid vectors with entries in $\mathcal Y$ and a valid position. EasyCrypt quantifies directly over every setup output in the support, every vector of admissible entries and length, and every valid position. [Paper VC correctness definition](papers/overleaf/appendix/appendixA-primitive-details.tex), lines 1374–1391. [EasyCrypt predicate](proof/VectorCommitment.eca), lines 78–81. Section contracts also specify component behavior, setup simulation, oracle access, termination, and budgets. The inequalities above do not by themselves state every reduction-cost claim in the paper.

## 2. `thm:lottery-ro-bounds`

Paper statement in [appendixF-lottery-games.tex](papers/overleaf/appendix/appendixF-lottery-games.tex), line 973.

**Match verdict. The binding bound matches for the STMS commitment.** The paper covers arbitrary deterministic commitments. EasyCrypt instantiates the commitment with the STMS aggregate-key construction and runs the adversary through `Drive(MSc, As)`.

Write

$$
L=Q_{\rm lot},\qquad N=\text{registry-size bound},\qquad
T=\Pr[\operatorname{Bin}(n,\varphi(\alpha))\ge t].
$$

**Paper**

$$
\mathrm{Adv}^{\alpha\text{-}\mathrm{UnGrind}}_A
\le
\sqrt{L\,\mathrm{Adv}^{\mathrm{Com.Binding}}_{B_{\rm com}}}
+\mathrm{Adv}^{\mathrm{Proj\text{-}Canon}}_{B_{\rm can}}
+NL\,\mathrm{Adv}^{\mathrm{Proj\text{-}Pred}}_{B_{\rm pred}}
+LT.
$$

**EasyCrypt**

~~~easycrypt
lemma lottery_ro_bounds &m :
  Pr[UnGrind(MSc, H, FO, Drive(MSc, As)).main() @ &m : res]
  <= RealExp.sqrt (qlot%r * Pr[ComBinding(CFix(ALI(MSc, H), BFix(As))).main() @ &m : res])
   + Pr[ProjCanon(MSc, BCan(MSc, H, As)).main() @ &m : res]
   + (nN * qlot)%r * Pr[MS.ProjPred(MSc, FO, BPP(MSc, H, As)).main() @ &m : res]
   + qlot%r * LotteryCount.bt n (phi alpha) t.
~~~

[LotteryBounds.eca](proof/LotteryBounds.eca), line 5265.

The paper and EasyCrypt count distinct raw lottery queries over the whole game, including finalization. Both use an independent uniform lottery RO, decoding, canonical projections, and the exponential stake function. In the declaration, `qlot` is $L$, `nN` is $N$, and `LotteryCount.bt` is the exact binomial upper tail. EasyCrypt makes state restoration and fixing-loop termination explicit for the binding reduction.

**Fidelity of the binding theorem.** The full lemma inherits $M\ge2$ from STMS, while the standalone paper lottery permits $M=1$. The formal `ug_qlot` bounds the union of raw queries from the runner and finalizer, and `ug_nN` bounds positions in that game. Thus the budgets themselves refer to the complete experiment. The permission to snapshot and restore `As`, together with termination of the fixing loop from any memory, makes the suffix replay precise. There is no general translation of every paper adversary to that interface. The binding term uses an explicit replay reduction, so the selector-prefix difference described in the fixing theorem below is internal here. The final inequality contains ordinary commitment binding. The paper additionally bounds time, storage, and component calls for one run and at most one suffix replay. The probability lemma does not certify all those costs. [Budgets and replay premises](proof/LotteryBounds.eca) · [Replay game](proof/LotteryRO.eca)

## 3. `thm:lottery-ro-fixing`

Paper statement in [appendixF-lottery-games.tex](papers/overleaf/appendix/appendixF-lottery-games.tex), line 546.

**Match verdict. The coefficients match for the STMS commitment. The transcript-selector statement is conditional.** The paper covers arbitrary deterministic commitments. EasyCrypt instantiates the commitment with the STMS aggregate-key construction and runs the adversary through `Drive(MSc, As)`.

Here $L$, $N$, and $T$ are the same query bound, registry-size bound, and binomial tail as in the preceding theorem. The paper chooses the reductions before quantifying over every selector $E$.

**Paper**

$$
\mathrm{Adv}^{\alpha\text{-}\mathrm{UnGrind}}_A
\le
\mathrm{Adv}^{E\text{-}\mathrm{Fix}}_{B_{\rm fix}}
+\mathrm{Adv}^{\mathrm{Proj\text{-}Canon}}_{B_{\rm can}}
+NL\,\mathrm{Adv}^{\mathrm{Proj\text{-}Pred}}_{B_{\rm pred}}
+LT.
$$

**EasyCrypt**

~~~easycrypt
lemma lottery_ro_fixing (e : fenv -> fpre -> fopen option) &m :
  Pr[UnGrind(MSc, H, FO, Drive(MSc, As)).main() @ &m : res]
  <= Pr[Fix(ALI(MSc, H), BFix(As)).main(e) @ &m : res]
   + Pr[ProjCanon(MSc, BCan(MSc, H, As)).main() @ &m : res]
   + (nN * qlot)%r * Pr[MS.ProjPred(MSc, FO, BPP(MSc, H, As)).main() @ &m : res]
   + qlot%r * LotteryCount.bt n (phi alpha) t.
~~~

[LotteryBounds.eca](proof/LotteryBounds.eca), line 5131.

The selector `e` enters the fixing game, while the same reduction `BFix(As)` works for every `e`. This lemma precedes the restoration and fixing-loop termination assumptions used by the binding reduction. It shares the lottery RO, decoding, canonical-projection, and whole-game budget conditions above.

**Transcript-selector corollary.** `lottery_ro_fixing_paper_prefix` has the same four terms. Its first term is the probability that the deterministic logged machine submits a valid opening unequal to the paper selector’s prediction. The machine, setup, canonicity reduction, and prediction reduction are fixed before quantifying over selectors. The game records every coin, integer sample, auxiliary-oracle call, and prior declaration in order. The selector receives the auxiliary oracle and private setup tape together with the prefix immediately before the chosen declaration. [Logged game and selector comparison](proof/LotteryFixSelector.eca) · [Lottery corollary](proof/LotteryBounds.eca) · [Paper Fix game](papers/overleaf/appendix/appendixF-lottery-games.tex)

~~~easycrypt
lemma lottery_ro_fixing_paper_prefix
  (cs : paper_setup) (machine : paper_machine) (prefixes : paper_prefix distr)
  (view : paper_prefix -> observation) (opening : observation -> fopen distr) &m :
  (forall (P : observation * fopen -> bool),
    Pr[Submission(ALI(MSc,H),BFix(As)).main() @ &m : res <> None /\ P (oget res)] =
    mu (dlet prefixes (fun p => dmap (opening (view p)) (fun y => (view p,y)))) P) =>
  (forall (P : paper_prefix * fopen -> bool),
    Pr[PaperSubmission.main(cs,machine) @ &m : res <> None /\ P (oget res)] =
    mu (dlet prefixes (fun p => dmap (opening (view p)) (fun y => (p,y)))) P) =>
  forall (paper : paper_prefix -> fopen option),
    Pr[UnGrind(MSc, H, FO, Drive(MSc, As)).main() @ &m : res]
    <= Pr[PaperSubmission.main(cs,machine) @ &m :
          res <> None /\ Some (oget res).`2 <> paper (oget res).`1]
     + Pr[ProjCanon(MSc, BCan(MSc, H, As)).main() @ &m : res]
     + (nN * qlot)%r * Pr[MS.ProjPred(MSc, FO, BPP(MSc, H, As)).main() @ &m : res]
     + qlot%r * LotteryCount.bt n (phi alpha) t.
~~~

**What still needs proving.** The corollary takes two joint-distribution premises. For the same distribution of paper prefixes, (1) projecting the prefix to the formal observation reproduces the valid submissions of `BFix` and (2) the conditional opening distribution in the logged experiment depends only on that observation. Given these premises, choosing a most likely opening for each formal observation gives a formal mismatch probability at most the paper selector’s, even when the paper selector abstains. A discarded coin matters only if it still predicts the opening. For example, if two equally likely prefixes with the same formal observation each force a different valid opening, a paper selector predicts perfectly and every formal selector misses at least half the time.

The remaining obligation is to exhibit the logged machine with the paper’s setup and verify both laws for the intended reduction. `BFix` currently samples fresh lottery answers internally in `HL`, uses `FSample 1` for intermediate steps, and calls probabilistic component procedures. Its `As_get` premise only says that taking a snapshot preserves state. This leaves the standalone fixing result conditional. The binding theorem already eliminates its selector term. [Formal fixing reduction](proof/LotteryBounds.eca) · [Selector proof](proof/LotteryFixSelector.eca)


## 4. `thm:schnorr-ms-security`

Paper statement in [appendixD-schnorr-ms-proofs.tex](papers/overleaf/appendix/appendixD-schnorr-ms-proofs.tex), line 23.

**Match verdict. All eight conclusions match for the fixed-group Schnorr games.** The paper states the DDH bounds for a generated group family. EasyCrypt proves the fixed-group bounds and the probability-level averaging step. Identifying the averaged probabilities with a single uniform generated-group execution remains external. [DDHGapAveraging.ec](proof/DDHGapAveraging.ec)

Let $q$ be the prime group order. Write $C=Q_{\rm chal}$ for adversarial challenge-oracle queries, $S=Q_{\rm sign}$ for signing calls, and $G=Q_{\rm gen}$ for fresh key generations. For each DDH reduction $B$, $d_B$ is its absolute distinguishing advantage.

$$
F(d)=\frac{C+1+S(C+S)}q
+G\left(d+\frac{C+2}q\right),
\qquad
J(d)=\frac{S(C+S)}q+G\left(d+\frac3q\right).
$$

The computational bounds use independent random oracles into $\mathbb G\setminus\{1\}$ and $\mathbb Z_q$. The paper allows unrestricted adversaries in (i), (ii), and (viii) and specifies PPT adversaries for (iii)–(vii). EasyCrypt uses `FOS` for the perfect properties and `SRO` for the computational games, with explicit budget and termination contracts where required.

**Scope shared by the eight parts.** The paper calls two separately specified hash key generators. EasyCrypt draws the first key from `dhk1` and the second independently from `dhk2`. Both distributions are lossless and may differ. The keys share a carrier type `hk`, and `Q1` and `Q2` distinguish the oracle inputs. The consistency witness `schnorr_distinct_hash_keys` proves that setup returns `(false, true)` with probability one for two distinct point-mass samplers. EasyCrypt also uses typed group elements, scalars, messages and signatures. A transfer from arbitrary malformed wire encodings or raw oracle-input strings to the typed games is outside the statements. The fixed-group scope applies throughout, while the signed DDH averaging issue concerns the DDH conclusions in (iii), (v), and (vii). [Paper setup and parsing](papers/overleaf/6-component-realizations.tex) · [Typed scheme and setup](proof/SchnorrMS.eca) · [Distinct-sampler witness](proof/Consistency.ec)

**Budget quantifiers.** In (iii), (v), (vi), and (vii), `A_qchal` bounds the counter for arbitrary admissible replacement oracles. The DDH proofs likewise use uniform signing/generation counters and termination when their oracles terminate. The paper fixes polynomial bounds on the adversary’s calls under its counting conventions. An algorithmic bound on all interactions supplies the required counter scope. If the stated numbers are known only for runs with the actual oracles, a transfer with those same numbers remains open for Schnorr. The paper does not explicitly quantify here over replacement oracles. The formal nonnegative challenge/sign budgets also allow zero where the paper states positive bounds. [Paper budget wording](papers/overleaf/appendix/appendixD-schnorr-ms-proofs.tex) · [Counter and section hypotheses](proof/SchnorrROM.eca)

### (i) Individual correctness

**Paper**

Honest projection is $\operatorname{enc}(H_1(m)^{sk})$ and $\mathrm{Adv}^{\rm Sig\text{-}Corr}=0$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_sig_proj pp0 sk0 m0 h0 :
  phoare [Schnorr(FOS).sig : arg = (pp0, sk0, m0) /\ FOS.h = h0
          ==> Some (enc res.`1) = Some (enc (ofR1 (h0 (Q1 pp0.`1 m0)) ^ sk0))
              /\ FOS.h = h0] = 1%r.
~~~

[SchnorrMS.eca](proof/SchnorrMS.eca), line 287.

~~~easycrypt
lemma schnorr_sig_corr &m : Pr[MS.SigCorr(Schnorr, FOS, A).main() @ &m : res] = 0%r.
~~~

[SchnorrMS.eca](proof/SchnorrMS.eca), line 299.

**Fidelity of (i).** The projection equation and zero failure hold even for an arbitrary fixed oracle function. On honestly generated keys and admissible messages this gives exactly the paper’s claim. No additional part-specific assumption or loss was found.

### (ii) Aggregate correctness

**Paper**

$\mathrm{Adv}^{\rm Agg\text{-}Corr}=0$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_agg_corr &m : Pr[MS.AggCorr(Schnorr, FOS, C).main() @ &m : res] = 0%r.
~~~

[SchnorrMS.eca](proof/SchnorrMS.eca), line 348.

**Fidelity of (ii).** The ordered-list verification checks each constituent, including repeated keys. Zero failure holds for arbitrary fixed oracle functions. No additional part-specific discrepancy was found.

### (iii) Individual unforgeability

**Paper**

$\mathrm{Adv}^{\rm Indv\text{-}UF}_A\le F(d_B)$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_indv_uf &m :
  Pr[MS.IndvUF(Schnorr, SRO, A).main() @ &m : res]
  <= (qchal + 1 + qsign * (qchal + qsign))%r / order%r
     + qgen%r * (`|Pr[DDH1(B(A)).main() @ &m : res] - Pr[DDH0(B(A)).main() @ &m : res]|
                 + (qchal + 2)%r / order%r).
~~~

[SchnorrROM.eca](proof/SchnorrROM.eca), line 2357.

**Fidelity of (iii).** The straight-line reduction guesses a fresh generation, runs the adversary once and performs at most one terminal verification. The new-$H_1$ sampler draws a nonzero scalar and uses the two-scalar distribution `dbc`, matching the three-sample description under exact sampling. The signed and absolute inequalities are both proved. The remaining qualifications are the typed fixed-group model, counter contracts, and uniform generated-group execution.

### (iv) Projection unforgeability

**Paper**

$\mathrm{Adv}^{\rm Proj\text{-}UF}_A\le \mathrm{Adv}^{\rm Indv\text{-}UF}_{B_{\rm pind}}+\mathrm{Adv}^{\rm Proj\text{-}Unique}_{B_{\rm uniq}}$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_proj_uf_red &m :
  Pr[MS.ProjUF(Schnorr, SRO, A).main() @ &m : res]
  <= Pr[MS.IndvUF(Schnorr, SRO, A).main() @ &m : res]
     + Pr[MS.ProjUnique(Schnorr, SRO, CU(A)).main() @ &m : res].
~~~

[SchnorrROM.eca](proof/SchnorrROM.eca), line 2672.

The individual reduction forwards the adversary $A$ and the uniqueness reduction is `CU(A)`.

**Fidelity of (iv).** The paper’s two reductions appear as forwarding and local simulation. The direct inequality has no DDH term and requires no query-budget premise of its own. If one substitutes the quantitative individual and uniqueness bounds, their budget and setup conditions enter. Paper-to-formal MS adapters give one-sided success bounds under finalizer termination. They should not be read as equality of all three games for the same adversary.

### (v) Aggregate unforgeability

**Paper**

$\mathrm{Adv}^{\rm Agg\text{-}UF}_A\le F(d_B)$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_agg_uf &m :
  Pr[MS.AggUF(Schnorr, SRO, A).main() @ &m : res]
  <= (qchal + 1 + qsign * (qchal + qsign))%r / order%r
     + qgen%r * (`|Pr[DDH1(B(CA(A))).main() @ &m : res] - Pr[DDH0(B(CA(A))).main() @ &m : res]|
                 + (qchal + 2)%r / order%r).
~~~

[SchnorrROM.eca](proof/SchnorrROM.eca), line 3319.

**Fidelity of (v).** The reduction selects a constituent before terminal oracle verification. It incurs no list-length multiplier and uses the same loss as individual UF. The generated-group and uniform-budget qualifications of (iii) apply. The paper Agg-UF game has a checked one-sided transfer under terminating aggregate-key generation and aggregate verification.

### (vi) Projection uniqueness

**Paper**

$\mathrm{Adv}^{\rm Proj\text{-}Unique}_A\le(C+2)/q$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_proj_unique &m :
  Pr[MS.ProjUnique(Schnorr, SRO, A).main() @ &m : res] <= (qchal + 2)%r / order%r.
~~~

[SchnorrROM.eca](proof/SchnorrROM.eca), line 339.

**Fidelity of (vi).** The extra two challenges account for the two terminal verifications. The bound is statistical and contains no DDH hypothesis. Its part-specific qualification is the scope of the adversarial challenge counter. Programmed signing entries and the terminal checks are accounted for separately.

### (vii) Projection unpredictability

**Paper**

$\mathrm{Adv}^{\rm Proj\text{-}Pred}_A\le J(d_B)$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_proj_pred &m :
  Pr[MS.ProjPred(Schnorr, SRO, A).main() @ &m : res]
  <= (qsign_pred * (qchal + qsign_pred))%r / order%r
     + qgen_pred%r * (`|Pr[DDH1(BP(A)).main() @ &m : res] - Pr[DDH0(BP(A)).main() @ &m : res]|
                 + 3%r / order%r).
~~~

[SchnorrROM.eca](proof/SchnorrROM.eca), line 4355.

Here `qgen_pred` and `qsign_pred` are the generation and signing budgets of the prediction game.

**Fidelity of (vii).** The DDH reduction retains the finalizer guards and compares the prediction to an encoded element. The prediction game has its own fresh-generation and signing counters. The same setup, budget-quantifier and uniform generated-group qualifications as (iii) apply. Its paper-game transfer assumes terminating signing in the finalizer.

### (viii) Batch soundness

**Paper**

$\mathrm{Adv}^{\rm Batch}_A=0$.

**EasyCrypt**

~~~easycrypt
lemma schnorr_batch &m : Pr[MS.Batch(Schnorr, FOS, B).main() @ &m : res] = 0%r.
~~~

[SchnorrMS.eca](proof/SchnorrMS.eca), line 320.

**Fidelity of (viii).** The concrete Schnorr aggregate verifier individually checks every constituent. A successful aggregate with an invalid constituent therefore has probability zero even for a fixed oracle function. This is the concrete Schnorr batch game. No coefficient-oracle bound or further part-specific assumption was found.

## 5. `thm:ro-hash-unpredictable-outputs`

Paper statement in [appendixA-primitive-details.tex](papers/overleaf/appendix/appendixA-primitive-details.tex), line 1106.

**Match verdict. The advantage, coefficient, and real-game budget match for the STMS encoding.** The revised paper allows the encodability test to depend on the verification key. EasyCrypt uses a key-independent test, so it covers a specialization of the theorem.

**Paper**

$$
\mathrm{Adv}^{\mathrm{RandExt}}_A
\le Q_{\rm lot}\,
\mathrm{Adv}^{\mathrm{Proj\text{-}Pred}}_B.
$$

The paper counts distinct lottery-RO queries in the complete game, excluding internal challenge evaluations. It assumes independent auxiliary oracles, common honest-signature projections, and the specified encoding and decoding properties.

**EasyCrypt**

~~~easycrypt
lemma ro_hash_unpredictable_outputs &m :
  `|2%r * Pr[RandExtA(MSc, H, FO, A).main() @ &m : res] - 1%r|
  <= qlot%r * Pr[MS.ProjPred(MSc, FO, BA(MSc, H, A)).main() @ &m : res].
~~~

[HashRandRO.eca](proof/HashRandRO.eca), line 2106.

The real-game budget version requires zero probability of exceeding the cap from the initial memory used in the conclusion.

~~~easycrypt
lemma ro_hash_unpredictable_outputs_real_budget &m :
  Pr[RandExtA(MSc,H,FO,LogA(A)).main() @ &m : qlot < card Log.qs] = 0%r =>
  `|2%r * Pr[RandExtA(MSc,H,FO,A).main() @ &m : res] - 1%r|
  <= qlot%r * Pr[MS.ProjPred(MSc,FO,BA(MSc,H,CapA(A))).main() @ &m : res].
~~~

`LogA(A)` passively counts distinct public lottery-oracle inputs while the source game is live. Direct queries and calls through public `Hash.Eval` share the same set. Internal challenge evaluations bypass it. The proof establishes that the capped reduction has the same source success probability under this budget. Repeated inputs still receive their original answers at the cap. A failed check fixes the score, so subsequent calls need no budget. [Real-game budget theorem](proof/HashRandBudget.eca)

The normalization agrees because $|2p-1|=2|p-\tfrac12|$. In particular, $Q_{\rm lot}=0$ forces zero RandExt advantage.

**Encodability.** The revised paper requires an oracle-free deterministic polynomial-time test on $(\mathsf{pp},\mathsf{vk},m)$. For an admissible message, acceptance means every honest signature has a defined lottery encoding at every index. Rejection means the encoding is undefined at every index. The corresponding EasyCrypt section assumption is

~~~easycrypt
declare axiom enc_pub h pms s v x j :
  kp_valid h pms s v => MS.msp pms x => 1 <= j <= n =>
  (projf h pms s x <> None /\ enc_lot x j (oget (projf h pms s x)) <> None)
  <=> encp pms x.
~~~

[HashRandRO.eca](proof/HashRandRO.eca), line 485.

For a valid key, admissible message $x$, and index $j$, the left side requires both a defined projection and a defined lottery encoding. The public test `encp pms x` depends only on the MS parameters and message. The paper also allows an arbitrary efficiently uniformly samplable finite output range, while EasyCrypt uses the STMS range $[0,M)$ and construction encoding.


**Fidelity of the hash theorem.** In addition to key independence and the integer range, `enc_lot_inj` requires joint injectivity in message, index and projection. The paper requires projection recovery and distinct defined encodings across indices for each fixed key, message and projection. The formal eager lottery-oracle model uses a finite input enumeration. The paper uses bounded inputs and lazy oracle simulation. The original lemma uses `A_qlot` for replacement oracles. The corollary above discharges that premise for the reduction using the actual RandExt budget for the source adversary. [Encoding axioms](proof/STMSConstruction.eca) · [Hash proof](proof/HashRandRO.eca) · [Budget transfer](proof/HashRandBudget.eca)

**Reduction costs.** Both versions generate one key, forward admissible nontarget reveals, and guess a logged lottery query. The reduction evaluates `encp` only when it first sets the target message. Later challenge indices and the finalizer read `BV.encodable`. The finalizer binds the selected decoding to `decoded` once, then reuses it for the guard and prediction. The one-call limits follow from this control flow. The probability proof relates the cached value to the target’s public predicate. [Paper cost claims](papers/overleaf/appendix/appendixA-primitive-details.tex) · [Hash reduction](proof/HashRandRO.eca)
