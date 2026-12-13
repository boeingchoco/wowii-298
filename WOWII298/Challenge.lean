module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjecture 298

For every connected simple graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le A(G) + \chi_{C_4}(G),$$
where

* $\gamma_t(G)$ is the total domination number of $G$ (the least size of a set $D$ such that
  every vertex has a neighbour in $D$);
* $A(G)$ is the annihilation number of $G$ (the largest number of vertex degrees whose sum is at
  most the number of edges);
* $\chi_{C_4}(G)$ is $0$ if $G$ contains a $4$-cycle (induced or not) and $1$ otherwise.

This is Conjecture 298 of E. DeLaViña's *Written on the Wall II* (conjectures of the program
Graffiti.pc, 2007, listed as open). The statement below is copied from
`WrittenOnTheWallII.GraphConjecture298.conjecture298` in `google-deepmind/formal-conjectures`.
The definitions `SimpleGraph.IsTotalDominating`, `SimpleGraph.IsTotalNDominatingSet`,
`SimpleGraph.totalDominationNumber`, `SimpleGraph.degreeMultiset` and
`SimpleGraph.annihilationNumber` are copied verbatim from that repository's
`FormalConjecturesForMathlib` library so that this file imports only Mathlib.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Calculate the limit: The number of edges (Sum of degrees / 2)
  letI limit := G.edgeFinset.card

  -- The set of all multisets of degrees that sum to less than or equal to `limit`
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII Conjecture 298: for a simple connected graph $G$ on $n > 2$ vertices,
$\gamma_t(G) \le A(G) + \chi_{C_4}(G)$.
-/
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture298
