# Written on the Wall II, Conjecture 298: total domination, annihilation number and four-cycles

A Lean 4 proof of Conjecture 298 of DeLaViña's *Written on the Wall II* (Graffiti.pc, 2007, listed as open): every connected graph $G$ on $n > 2$ vertices satisfies

$$\gamma_t(G) \le a(G) + \chi_{C_4}(G),$$

where $\gamma_t$ is the total domination number, $a$ the annihilation number (the largest $k$ such that the $k$ smallest degrees sum to at most the number of edges) and $\chi_{C_4}(G)$ is $0$ if $G$ contains a 4-cycle (induced or not) and $1$ otherwise.

For graphs that contain a 4-cycle this is $\gamma_t \le a$, stronger than the total domination–annihilation conjecture $\gamma_t \le a + 1$, which it implies.

## Files

* `WOWII298/Challenge.lean` states the result. It imports only Mathlib. The definitions it needs (`IsTotalDominating`, `IsTotalNDominatingSet`, `totalDominationNumber`, `degreeMultiset`, `annihilationNumber`) are copied verbatim from `FormalConjecturesForMathlib` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), and the statement is copied from `FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean`.
* `WOWII298/Solution.lean` contains identical copies of those definitions and the proof (about 4,700 lines).
* `comparator.json` compares `WrittenOnTheWallII.GraphConjecture298.conjecture298` and permits only `propext`, `Quot.sound` and `Classical.choice`.
* Lean and Mathlib v4.36.0.

## Relation to the source

The WOWII wording bounds the total domination number by the annihilation number plus the indicator of being $C_4$-free. The Formal Conjectures statement, copied unchanged, writes the indicator as "no four distinct vertices $a, b, c, d$ with $ab, bc, cd, da$ edges", that is, no 4-cycle as a subgraph, induced or not. This matches the WOWII reading and the reading used by the AI Village Graffiti verification scripts. We know of no mismatch with the source.

## Prior work

* The Written on the Wall II register (checked 13 December 2026) lists Conjecture 298 as open, with no submitted proof. DeLaViña's survey of Graffiti.pc domination conjectures also describes it as open.
* The weaker conjecture $\gamma_t(G) \le a(G) + 1$ (credited to Desormeaux, Haynes and Henning; Conjecture 1 of Bujtás and Jakovac, *Ars Math. Contemp.* 16 (2019)) was known for minimum degree at least three, trees, cactus and block graphs, and was settled for minimum degree two by Jakovac ([arXiv:2609.10795](https://arxiv.org/abs/2609.10795), September 2026). Proofs of the full $+1$ conjecture have been proposed in 2026, including a written proof and Lean files discussed in [formal-conjectures issue 7242](https://github.com/google-deepmind/formal-conjectures/issues/7242) and the Lean repository [ZhaoYiwei2005/total-domination-annihilation-lean](https://github.com/ZhaoYiwei2005/total-domination-annihilation-lean). Those works address the $+1$ statement, not the four-cycle version proved here; we did not use or check them.
* We found no proof or Lean formalization of Conjecture 298 itself in the Formal Conjectures pull requests, in Palomar, or in GitHub repositories and code. Novelty beyond these searches is not established.

## Proof outline

This outline was written by the agent that produced the proof and describes the Lean proof in `Solution.lean`. Write $g = \gamma_t$, $m$ for the number of edges, $L$ for the number of leaves, $Y$ for the number of degree-two vertices and $r = \chi_{C_4}$.

An estimate for the annihilation number reduces the claim to $3g \le m + 2L + Y + 3r$ (`criterion`). For a selected set $A$ put $H = N(A)$; `safe(H)` is the set of vertices whose whole neighbourhood lies in $H$, `short` the set of degree-two vertices outside runs, and $E = \sum \max(\deg v - 3, 0)$. In a counterexample, whenever $H$ covers the leaves, $3(|H| + |H \cap \text{short}| + |\text{safe}(H)|) + 2E + 4L < 12|A| + |\text{short}|$ (`gain_gap`).

The proof then builds $A$: it selects leaf supports and certain neighbours of degree-two supports, saturates the choice until every vertex has at most one uncovered short neighbour, and assigns the remaining short demands to centres of degree three with two fresh neighbours (ports), charging exceptions to leaf supports, incidences with $H$ and excess degree. Hall's theorem on the ports selects directed arcs, and an exchange step (`swap_ports`) replaces centres by their alternatives while keeping the ports covered. At maximality the private ports give a lower bound on the gain that contradicts `gain_gap` (`no_counterexample`). The four-cycle enters only in the initial choice of two sets that dominate a growing region.

## How this was produced

The proof was found and written entirely by OpenAI Codex (model GPT-6.3 Astra) running non-interactively on the Formal Conjectures statement, as part of an experiment that runs an AI agent on open conjectures from Formal Conjectures. An AI assistant (Hermes, using Claude Opus 5.5) orchestrated the run, rebuilt and checked the result, packaged it for Palomar and wrote this README and `formalization.yaml`. The maintainer, boeingchoco, set up the experiment and decided to submit; no human has reviewed the mathematics. See `formalization.yaml` for details.

## Licence

Apache-2.0 (see `LICENSE`). The copied definitions and statement come from Formal Conjectures, which is also Apache-2.0.
