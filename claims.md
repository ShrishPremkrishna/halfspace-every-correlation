# From the paper to the Lean statements

This index goes through the paper in order. It names for each statement the Lean declarations that prove it and compares hypotheses and constants. Every theorem, proposition, lemma and corollary of ours is proved in Lean, in the form given here, from three theorems of other papers, which are the first rows below. Results of others that we only cite are not proved here, except where a row says so, and the outputs of the programs in `checks` are not either: Lean proves the inequalities for which they are used by lists of its own, unless a row says that the list is the same.

Names are relative to `Every`, except those of the files Challenge, Solution, Final and of the folder Vote, which are relative to `EveryCorrelation`, and `ErasureStatement`. The column File gives files of the folder [lean](lean/README.md) without `.lean`. `make check` looks up the names there. A definition such as `Band.Mask` states a proposition, and the theorem named beside it proves it.

| Comparison | Meaning |
|---|---|
| same | same hypotheses, objects, ranges and constants |
| same, more general | the Lean statement has weaker hypotheses or a stronger conclusion |
| same, joined | Lean has two steps of the paper as one statement |
| inside | a step within the proof of the declarations named, without a statement of its own |
| other route | Lean proves the purpose in another way. The difference is named |
| cited | a theorem of another paper |

Notation: κ is `k0`, G is `Erasure.G`, B is `B4 v`, for the sign `Band.BB a`, b is `One.ss a`, D is `Band.Dual.D6 v`, x is `Band.nx a`, v is `Band.dir a`, U is `lin v x`, V is `zq p v I x`, Π and Ψ are the products of cosines and `Erasure.OP.phi`, H_S is `Band.Dual.Hr v S`, J_z is `Band.Dual.Jz z`, γ_j is `Erasure.aj j`, h_z is `Band.Dual.hz z`, ψ is `Band.psi`, D_r is `Band.DD r v`, 𝗄(2y) is `Erasure.Wide.kk y`, g_0 is `Need.gam`.

## The theorems used from other papers

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (1.1), W₁ ≥ 2/π | `firstTwoLevels` | Challenge | cited, halfspace-two-over-pi. A hypothesis of `comparison_of`, put in by Final |
| (1.1), W₁ + W₃ ≥ 7/(3π) | `firstFourLevels` | Challenge | cited, the paper on degree three. A hypothesis of `comparison_of`, put in by Final |
| Corollary 1.2 of the paper on random erasures, 9/10 ≤ r < 1 | `ErasureStatement.halfspaces_ninetenths` | Wide/Join | cited. Its formal proof is contained in this package |

## Section 1

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Halfspace, noise stability | `half`, `stability` | Challenge | definition |
| Theorem 1.1 | `comparison`, `comparison_of`, `verified` | Challenge, Solution, Final | same |
| r = 0 and r = 1 | `Vote.ends` | Vote/Numbers | same, with equality at 1 |
| G(r) is the limit for majorities of odd order | `majorities`, `Vote.majorities_holds` | Challenge, Vote/Majority | cited in the paper, proved in Lean |
| G(r) is the infimum and is not attained | `infimum`, `infimum_of` | Challenge, Solution | same. Not attained by the strict inequality |
| Corollary 1.2, the inequality | `condorcet`, `Vote.condorcet_of` | Challenge, Vote/Kalai | same |
| .91226… | `Vote.guilbaud_num` | Vote/Numbers | same, between .91226 and .91227 |
| Corollary 1.2, limit and best constant | `condorcetLimit`, `condorcetSharp`, `Vote.condorcetLimit_holds`, `Vote.condorcetSharp_of` | Challenge, Vote/Majority | same |
| Section 1.2, the overview | | | a description of Sections 2 to 11. Its numbers are those of the statements below |
| (1.2), (1.8) | `Band.Dual.Hr`, `Band.Copy.Hr_draws` | Band/Dual/Interfaces, Below/Copy/Paper | same |
| (1.3), three relations | `Band.Dual.one_peres`, `Band.Dual.one_stab`, `Band.Dual.one_gram` | Band/Dual/Frame | same |
| (1.6), the sums of γ_j | `Band.Dual.Sig.aj_sum`, `Band.Dual.Sig.ec_sums`, `Band.Copy.aj_sum'`, `Band.Dual.Sig.c_sums` | Band/Dual/Signed/Series, Below/Copy/SecantSign, Band/Dual/Signed/Collide | same |
| (1.7), the absolute value and the tent | `abs_eq_int`, `Erasure.Wide.tent_eq` | Cube/Fourier1d, Wide/Signed/Eight | same |

## Section 2

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Reduction to a sign without ties | `Erasure.threshold_shift`, `Erasure.lift`, `Erasure.stab_lift_le` | Erasure/Halfspace | same |
| Lemma 2.1, Peres' identity | `Erasure.peres`, `Nine.vis_sum` | Erasure/Halfspace, Below/Nine/Best | same, for every p |
| Lemma 2.1, best prediction | `Nine.best_vis` | Below/Nine/Best | same, for each set I |
| Lemma 2.1, first two relations | `Band.Dual.one_peres`, `Band.Dual.one_stab` | Band/Dual/Frame | same |
| Lemma 2.1, third relation | `Band.Tri.triangle`, `Band.Dual.gram_full` | Band/Mask/Tensor, Band/Dual/Tern | same. The first for every odd function, the second in the coordinates of the paper for signs |
| Ψ > N for p ≤ 1/3 | `Band.Paper.gauss_lt`, `Band.Paper.phi_gt` | Band/Paper | same |
| (2.1), x' < κ | `Band.Paper.mean_lt` | Band/Paper | same |
| The norm of g₁ is at most κ | `Band.Q1_norm` | Band/Mask/SmallMax | same, for 1/20 ≤ p ≤ 1/4, where it is used |
| No failure at r = 1/2 | `One.strict_half`, `Tilt.tilt_bound`, `Band.at_half` | Below/One/Join, Below/Tilt/Final, Band/Join | other route: by Theorem 3.1, and again by Lemma 9.3 in the last one. The relations are those of (1.3) |
| Lemma 2.2(i) | `Band.prod_upper`, `Band.prod_near6`, `Band.prod_three` | Band/Near, Band/Fifteen/Third, Band/Fifteen/Factor3 | same up to μt = π/2. Beyond it inside the proofs that use it |
| Lemma 2.2(ii) | `Band.prod_086`, `Analytic.prod_far` | Band/Mid, Erasure/Analytic/AbsMean | same |
| Lemma 2.2(iii) | `Band.Tl_int` | Band/Seven/Tail4 | same, for the majorant of (ii) |
| Lemma 2.2(iv) | `Band.far_point`, `Band.farb_sum`, `Band.maj_int` | Band/Chi/Tail, Band/Chi/Sum | inside |
| Lemma 2.3 | `Band.abs3` | Band/Seven/Abs | same |
| Lemma 2.4(i) | `Band.Dual.Sig.xo_RA`, `Band.Dual.Sig.xs_RA`, `Band.Dual.Sig.RA_main` | Band/Dual/Signed/Gap | same |
| Lemma 2.4(ii) | `Band.gam_le`, `Band.gam_ge`, `Band.gam_far`, `Band.Dual.Sig.gam_sq`, `Band.Dual.Sig.dgam_up`, `Band.Dual.Sig.dgam_low` | Band/Mult, Band/Dual/Signed/Kernel | same |

## Sections 3 and 4

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Theorem 3.1 | `One.TiltBound`, `One.tiltBound`, `Tilt.tilt_bound` | Below/One/Interfaces, Below/Main, Below/Tilt/Final | same |
| Its three relations | `Tilt.Triple`, `Tilt.triple` | Below/Tilt/Interfaces, Below/Tilt/Gate | same |
| (3.1) | `Tilt.Gate`, `Tilt.gate` | Below/Tilt/Interfaces, Below/Tilt/Gate | same |
| Pairing with f, and with g | `Tilt.Pairing`, `Tilt.pairing`, `Tilt.ThirdGain`, `Tilt.third_gain`, `Tilt.Visible`, `Tilt.visible` | Below/Tilt/Interfaces, Below/Tilt/Coef, Below/Tilt/Main, Below/Tilt/Law | same |
| (3.2) | `Tilt.cos_one` | Below/Tilt/One | same |
| The dual norm | `Tilt.DualNorm`, `Tilt.dual_norm` | Below/Tilt/Interfaces, Below/Tilt/Coef | same |
| (3.3) | `Tilt.delta_of_gap` | Below/Tilt/Avg | inside. Lean checks it by a list of its own |
| Lemma 3.2 | `Band.Copy.SecantPick`, `Band.Copy.secantPick`, `One.six_small` | Below/Copy/Interfaces, Below/Copy/Final, Below/One/Rest | same. The maximum is stated as the existence of multipliers |
| Proposition 4.1, the bound | `One.UpperNine`, `Nine.upperNine` | Below/One/Interfaces, Below/Nine/Sparse | same |
| Proposition 4.1, positive and nondecreasing | `One.NineShape`, `Nine.nineShape` | Below/One/Interfaces, Below/Nine/Shape | same |
| Proposition 4.1, large b | `One.NineLarge`, `Nine.nineLarge`, `One.no_failure` | Below/One/Interfaces, Below/Nine/Shape, Below/One/Join | same. b < .13 inside the last one |
| The first moment y ≥ y₀ | `Nine.SparseLow`, `Nine.sparse_low`, `Nine.mE_low` | Below/Nine/Upper, Below/Nine/Sparse | same |
| The bound .02 for F₃ | `Nine.rem3` | Below/Nine/Rem | same |
| (4.2) and the tents | `Nine.cubic_low`, `Nine.one_coord`, `Nine.ten_le`, `Nine.three_ten` | Below/Nine/Upper, Below/Nine/Tent | inside: Lean has the lower bound that follows |

## Section 5

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The multiplier 𝗄 and the majorant | `Erasure.Wide.kk`, `Erasure.Wide.km`, `Erasure.Wide.kmult`, `Erasure.Wide.kk_quad`, `Band.Copy.EM_ge` | Wide/StarK, Wide/StarMajor, Wide/StarMult, Below/Copy/Paper | cited in the paper, proved in Lean |
| The identity with Vaaler's function | `Band.Paper.kk_vaaler` | Band/Paper | same |
| Lemma 5.1, the square | `Band.Copy.CopySquare`, `Band.Copy.copySquare` | Below/Copy/Interfaces, Below/Copy/Final | same, more general: every multiplier and every l |
| (5.1) | `Band.Copy.Damping`, `Band.Copy.damping`, `Band.Copy.DampingD`, `Band.Copy.dampingD` | Below/Copy/Interfaces, Below/Copy/Final | same |
| Lemma 5.2 | `Band.Copy.Projections`, `Band.Copy.projections`, `Band.Copy.LevelScal`, `Band.Copy.levelScal`, `Band.Copy.hermiteSum` | Below/Copy/Interfaces, Below/Copy/Final | same |
| Proposition 5.3 | `Band.Copy.LevelsFromCopy`, `Band.Copy.levelsFromCopy` | Below/Copy/Interfaces, Below/Copy/Final | same, more general |
| Lemma 5.4 | `One.NormalFar`, `One.normal_far`, `One.NormalNear`, `One.normal_near`, `One.Disagree`, `One.disagree` | Below/One/Interfaces, Below/One/Normal | same, more general: the hypotheses are on the mean of \|U\| |

## Section 6

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 6.1 | `Band.Small.MeanSmall`, `Band.Small.meanSmall`, `Band.Small.JlSmall`, `Band.Small.jlSmall`, `Band.Small.TailSmall`, `Band.Small.tailSmall` | Below/Small/Meet, Below/Small/Three | same |
| Lemma 6.2, the coefficients | `Band.Small.cS012`, `Band.Small.cS_le`, `Band.Small.br_a2`, `Band.Small.br_a`, `Band.Small.br_Y` | Below/Small/CoefS, Below/Small/Brak | same |
| Lemma 6.2, e_S and z_S | `Band.Small.ESquare`, `Band.Small.eSquare`, `Band.Small.zP_sq` | Below/Small/Meet, Below/Small/EvB, Below/Small/Level | same |
| Lemma 6.3 | `Band.Small.mom` | Below/Small/Mom | same |
| Lemma 6.4 | `Band.Small.scalar_part`, `Band.Small.setup` | Below/Small/ScalE, Below/Small/Top | same |
| Proposition 6.5 | `One.SmallTop`, `Band.Small.smallTop` | Below/One/Interfaces, Below/Small/Final | same |
| The price of one degree and its sum | `Band.Small.price`, `Band.Small.completion_cost` | Below/Small/Price, Below/Small/Series | same |

## Section 7

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 7.1 | `Band.Grid.ScalarPrice'`, `Band.Grid.scalar_price` | Below/Price/Final | same, more general: the hypothesis is on the mean of \|U\|. The coefficients that scalar.py prints are not in Lean |
| Lemma 7.2 | `Band.Grid.Damped`, `Band.Grid.damped` | Below/Grid/Interfaces, Below/Grid/Damped | same |
| Lemma 7.3 | `Band.Grid.Envelope`, `Band.Grid.envelope` | Below/Grid/Interfaces, Below/Grid/Env | same |
| Lemma 7.4 | `Band.Grid.Moments6`, `Band.Grid.moments6` | Below/Grid/Interfaces, Below/Grid/Six | same |
| (7.1), the certificate | `One.GridTop`, `Band.Grid.gridTop`, `Band.Grid.K.rows` | Below/One/Interfaces, Below/Grid/Top, Below/Grid/Data | same. The 83 rows are those of finite.jsonl, which `make check` compares |

## Section 8

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Theorem 8.1 with Table 2 | `Band.Paper.inverse`, `Band.Paper.table`, `Band.polarTab` | Band/Paper, Band/Polar/Cert/Tab | same. rn_r/6 is `JJ r` |
| (8.2) | `Need.form` | Band/Need/Form | same |
| (8.4), the integral in polar coordinates | `_root_.Band.sector`, `_root_.Band.radial_change` | Band/Polar/Change, Band/Polar/Radial | inside |
| Proposition 8.2, (8.5) | `_root_.Band.growth` | Band/Polar/Growth | same, with −q for F₋ |
| Proposition 8.2, (8.6) | `_root_.Band.positive` | Band/Polar/Positive | same |
| Proposition 8.2, (8.7) | `_root_.Band.paired` | Band/Polar/Paired | same |
| (8.11), the products | `_root_.Band.six` | Band/Polar/Products | same |
| Lemma 8.3 | `_root_.Band.polar_of`, `Need.order_zero`, `Need.has_first` | Band/Polar/Slope, Band/Need/Zero, Band/Need/Table | inside |
| The error, (8.13) to (8.15) | `_root_.Band.inner_le`, `_root_.Band.Cert.polar_cell` | Band/Polar/Inner, Band/Polar/Cert/Sum | inside, with 128 intervals of a |

## Section 9

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Proposition 9.1 with Table 2 | `Band.Paper.fourth`, `Band.cap2_of`, `Band.slope_all` | Band/Paper, Band/Parts | same |
| Lemma 9.2 | `Band.no_half`, `Band.smallMax` | Band/Mask/SmallMax | same |
| (9.2), (9.4) and Lemma 9.3 | `Band.Mask`, `Band.mask`, `Band.del_ge`, `Band.price`, `Band.nine` | Band/Interfaces, Band/Mask/Main, Band/Mask/Char, Band/Mask/Price | same, joined |
| (9.3) | `Band.log_test` | Band/Mask/LogTest | same |
| (9.5) | `Band.Price` | Band/Interfaces | same |
| Lemma 9.4 | `Band.Seven`, `Band.seven_of` | Band/Interfaces, Band/Seven/Main | same |
| (9.8), the moments | `Band.abs3`, `Band.abs5`, `Band.abs7` | Band/Seven/Abs, Band/Seven/Abs5, Band/Seven/Abs7 | same |
| B ≤ C₀ from (9.10) | `Band.Cap0`, `Band.cap0` | Band/Interfaces, Band/Seven/Join | same bound. Lean uses a list of its own with other weights b, e, c |
| Lemma 9.5 | `Band.ChiBound`, `Band.chi_of`, `Band.chiTab`, `Band.Joint`, `Band.joint_of` | Band/Interfaces, Band/Chi/Sum, Band/Chi/Final, Band/Basic | same, with Ξ as numbers on 81 intervals |
| Lemma 9.6 | `Band.Fifteen`, `Band.fifteen`, `Band.e3_bound` | Band/Interfaces, Band/Fifteen/Main, Band/Fifteen/E3Sum | same, joined: the bound of e₃ is inserted. Lean has ā > 0 and the bound .002 for the last term of (9.13) as hypotheses and checks them on every interval |
| B ≤ C₁, B ≤ C₂ | `Band.cap2` | Band/Fifteen/Cap2 | same bounds, with a list of its own |
| (9.14) | `Band.Square`, `Band.square` | Band/Join, Band/Last | same |

## Section 10

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 10.1 | `Band.Dual.abs_diff`, `Band.Dual.psi_mono` | Band/Dual/Tangent | same |
| Proposition 10.2 and Lemma 10.3, first form | `Band.Dual.low_two` | Band/Dual/Two | same, joined |
| Proposition 10.2 and Lemma 10.3, second form | `Band.Dual.high_two` | Band/Dual/Two | same, joined |
| ρ < 1 | `Band.Dual.Rho`, `Band.Dual.rho` | Band/Dual/Two | same, by the formula for 1 − ρ in Section 11.7 |
| Proposition 10.4 | `Band.Dual.cancel`, `Band.Dual.low_contra`, `Band.Dual.high_contra` | Band/Dual/Close | inside. The identity (10.5) is the first one |
| The three first-order terms | `Band.Dual.Sig.c_sums`, `Band.Dual.Sig.RA_main`, `Band.Dual.Sig.main_int` | Band/Dual/Signed/Collide, Band/Dual/Signed/Gap, Band/Dual/Signed/Bridge | same |

## Section 11

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (11.1) | `Band.Dual.Sig.QQ_ge`, `Band.Dual.Sig.QQ_up` | Band/Dual/Signed/Draws | same |
| Section 11.1, summed | `Band.Dual.Draws`, `Band.Dual.Sig.draws` | Band/Dual/Interfaces, Band/Dual/Signed/Collide | same |
| (11.2), (11.3) | `Band.Dual.Moment`, `Band.Dual.moment` | Band/Dual/Interfaces, Band/Dual/Norms/Moment | same |
| (11.4) | `Band.Dual.Nrm.Rec`, `Band.Dual.Nrm.recA`, `Band.Dual.Nrm.recT`, `Band.Dual.Nrm.recO` | Band/Dual/Norms/Rec | same |
| (11.5) | `Band.Dual.Coef`, `Band.Dual.coef` | Band/Dual/Interfaces, Band/Dual/Norms/Coef | same |
| Lemma 11.1 | `Band.Dual.Fac9`, `Band.Dual.Fac10`, `Band.Dual.Factors`, `Band.Dual.factors` | Band/Dual/Interfaces, Band/Dual/Norms/Factors2 | same |
| (11.7) | `Band.Dual.Pure`, `Band.Dual.Nrm.pure` | Band/Dual/Interfaces, Band/Dual/Norms/Pure | same, with the tail in elementary form |
| (11.8) | `Band.Dual.Mixed`, `Band.Dual.Nrm.mixed` | Band/Dual/Interfaces, Band/Dual/Norms/Mixed3 | same, with the tail in elementary form |
| (11.9) | `Band.Dual.Large`, `Band.Dual.large` | Band/Dual/Interfaces, Band/Dual/Large | same |
| (11.10) | `Band.Dual.Sig.AA_one`, `Band.Dual.Sig.AA_w` | Band/Dual/Signed/Contract | same |
| Lemma 11.2 | `Band.Dual.Sig.PtLow`, `Band.Dual.Sig.ptLow`, `Band.Dual.Sig.PtUp`, `Band.Dual.Sig.ptUp`, `Band.Dual.Sig.PtMark`, `Band.Dual.Sig.ptMark`, `Band.Dual.Sig.tail_pt` | Band/Dual/Signed/Parts, Band/Dual/Signed/PointC, Band/Dual/Signed/MarkFin, Band/Dual/Signed/TailAll | same |
| The pairings | `Band.Dual.Signed`, `Band.Dual.Sig.signed_closed` | Band/Dual/Interfaces, Band/Dual/Signed/Close | same |
| (11.12), (11.13) | `Band.Dual.Scalar`, `Band.Dual.Sig.scalar` | Band/Dual/Interfaces, Band/Dual/Signed/ScalarT | same |
| Section 11.7, the balance | `Band.Dual.Arithmetic`, `Band.Dual.arithmetic` | Band/Dual/Interfaces, Band/Dual/Cert/Tab | same. Lean proves that more than .001 is left in every row. The larger numbers of Table 3 are the output of dual.py |
| No failure for 1/2 < r ≤ 9/10 | `Band.bandBound` | Band/Main | same |
| Theorem 1.1 from the parts | `One.everyBound` | Below/Main | same |

## Section 12

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Kalai's formula in this case | `Vote.kalai` | Vote/Kalai | same |
| 7/8 and 3/4 + 1/(2π) from the first degree | `Vote.from_first` | Vote/Numbers | same, for every bound of the first degree |
| Five voters, 301/324 and 67/72 | `Vote.five` | Vote/Numbers | same |
| Without the correlation 0 excluded the statement is false | `atZero`, `not_atZero` | Challenge, Solution | not in the paper: a control |
