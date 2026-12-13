module

public import Mathlib

@[expose] public section

/-! Proof of the statement in `Challenge.lean`. The definitions below are identical copies
of those in `Challenge.lean`. -/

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


/-!
# Total domination and the annihilation number

We prove an equivalent inequality in terms of the edge count and the counts
of vertices of degrees one and two. See `criterion` and `necessary` below.
The four-cycle condition enters only in the initial choice of two sets
that dominate a growing region of the graph.
-/

open SimpleGraph Finset

namespace Attempt298

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/- ## Extending two dominating sets -/

def hits (G : SimpleGraph V) (A : Finset V) (v : V) : Prop :=
  ∃ w ∈ A, G.Adj v w

def good (G : SimpleGraph V) (A B : Finset V) (v : V) : Prop :=
  hits G A v ∧ hits G B v

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  S.filter fun v => G.degree v = 1

def budget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (inside G S).card + (leaves G S).card

variable {S A B : Finset V} {x y : V}

lemma inside_pair : s(x, y) ∈ inside G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp [inside, Sym2.mem_iff, or_imp, forall_and]

lemma new_edge (hx : x ∈ S) (hy : y ∉ S) (h : G.Adj x y) :
    insert s(x,y) (inside G S) ⊆ inside G (insert y S) ∧ s(x,y) ∉ inside G S := by
  refine ⟨insert_subset (inside_pair.mpr ⟨h, mem_insert_of_mem hx, mem_insert_self ..⟩) ?_,
    fun hm => hy (inside_pair.mp hm).2.2⟩
  exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,
    fun v hv => mem_insert_of_mem ((mem_filter.mp he).2 v hv)⟩

lemma growth (hx : x ∈ S) (hy : y ∉ S) (h : G.Adj x y) :
    budget G S + 1 ≤ budget G (insert y S) ∧
    ((∀ z, G.Adj y z → z ∈ S) → budget G S + 2 ≤ budget G (insert y S)) := by
  obtain ⟨sub, hn⟩ := new_edge hx hy h
  have a := card_le_card sub
  rw [card_insert_of_notMem hn] at a
  have b : (leaves G S).card ≤ (leaves G (insert y S)).card :=
    card_le_card (filter_subset_filter _ (subset_insert ..))
  unfold budget
  refine ⟨by omega, fun stuck => ?_⟩
  by_cases he : ∃ z, G.Adj y z ∧ z ≠ x
  · obtain ⟨z, hz, ne⟩ := he
    obtain ⟨sub', hn'⟩ := new_edge (stuck z hz) hy hz.symm
    have c := card_le_card (insert_subset (sub' (mem_insert_self ..)) sub)
    rw [card_insert_of_notMem, card_insert_of_notMem hn] at c
    · omega
    · simp [hn', ne, hz.ne.symm]
  · have d : G.degree y = 1 := by
      rw [← card_neighborFinset_eq_degree, card_eq_one]
      exact ⟨x, by
        ext z
        simp only [mem_neighborFinset, mem_singleton]
        exact ⟨fun hz => Classical.byContradiction fun ne => he ⟨z, hz, ne⟩, by rintro rfl; exact h.symm⟩⟩
    have c : (leaves G (insert y S)).card = (leaves G S).card + 1 := by
      simp [leaves, filter_insert, d, hy]
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma hits.mono (h : hits G A x) (s : A ⊆ B) : hits G B x :=
  let ⟨w, hw, e⟩ := h
  ⟨w, s hw, e⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma good.mono {A' B' : Finset V} (h : good G A B x) (a : A ⊆ A') (b : B ⊆ B') :
    good G A' B' x := ⟨h.1.mono a, h.2.mono b⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma total_le (h : ∀ v, hits G A v) : G.totalDominationNumber ≤ A.card :=
  Nat.sInf_le (show A.card ∈ {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D} from
    ⟨A, h, rfl⟩)

/-- Except for at most one vertex, both sets dominate the explored region.
The exception has a neighbor still available outside the region. -/
def ready (G : SimpleGraph V) (S A B : Finset V) : Prop :=
  ∀ x ∈ S, ¬ good G A B x →
    (hits G A x ∨ hits G B x) ∧ (∃ y ∉ S, G.Adj x y) ∧
    ∀ z ∈ S, z ≠ x → good G A B z

omit [DecidableRel G.Adj] in
lemma boundary (hc : G.Connected) (hs : S.Nonempty) (hne : S ≠ univ)
    (hr : ready G S A B) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ (hits G A x ∨ hits G B x) ∧
      ∀ z ∈ S, z ≠ x → good G A B z := by
  by_cases h : ∀ z ∈ S, good G A B z
  · obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra! h'
      exact hne (eq_univ_of_forall h')
    obtain ⟨p⟩ := hc u v
    obtain ⟨d, _, ha, hb⟩ := p.exists_boundary_dart S hu hv
    exact ⟨_, ha, _, hb, d.adj, .inl (h _ ha).1, fun z hz _ => h z hz⟩
  push Not at h
  obtain ⟨x, hx, bad⟩ := h
  obtain ⟨one, ⟨y, hy, e⟩, rest⟩ := hr x hx bad
  exact ⟨x, hx, y, hy, e, one, rest⟩

lemma extend (hx : x ∈ S) (hy : y ∉ S) (e : G.Adj x y)
    (one : hits G A x ∨ hits G B x) (rest : ∀ z ∈ S, z ≠ x → good G A B z)
    (cov : S ⊆ A ∪ B) :
    ∃ A' B' : Finset V, insert y S ⊆ A' ∪ B' ∧ ready G (insert y S) A' B' ∧
      A'.card + B'.card + budget G S ≤ A.card + B.card + budget G (insert y S) := by
  obtain ⟨A₁, B₁, a, b, yy, gx, bound⟩ :
      ∃ C D : Finset V, A ⊆ C ∧ B ⊆ D ∧ y ∈ C ∪ D ∧ good G C D x ∧
        C.card + D.card ≤ A.card + B.card + 1 := by
    rcases one with h|h
    · refine ⟨A, insert y B, Subset.rfl, subset_insert .., by simp,
        ⟨h, y, mem_insert_self .., e⟩, ?_⟩
      have := card_insert_le y B
      omega
    · refine ⟨insert y A, B, subset_insert .., Subset.rfl, by simp,
        ⟨⟨y, mem_insert_self .., e⟩, h⟩, ?_⟩
      have := card_insert_le y A
      omega
  have cover := insert_subset yy (cov.trans (union_subset_union a b))
  have all : ∀ z ∈ S, good G A₁ B₁ z := by
    intro z hz
    by_cases eq : z = x
    · exact eq ▸ gx
    exact (rest z hz eq).mono a b
  obtain ⟨inc, last⟩ := growth hx hy e
  by_cases h : ∃ z ∉ insert y S, G.Adj y z
  · refine ⟨A₁, B₁, cover, ?_, by omega⟩
    intro z hz bad
    rcases mem_insert.mp hz with rfl|hz
    · refine ⟨?_, h, fun w hw ne => all w ((mem_insert.mp hw).resolve_left ne)⟩
      rcases mem_union.mp (cover (mem_insert_of_mem hx)) with l|r
      · exact .inl ⟨x, l, e.symm⟩
      · exact .inr ⟨x, r, e.symm⟩
    exact (bad (all z hz)).elim
  have extra := last fun z hz =>
    (mem_insert.mp (Classical.byContradiction fun hn => h ⟨z, hn, hz⟩)).resolve_left hz.ne.symm
  refine ⟨insert x A₁, insert x B₁,
    cover.trans (union_subset_union (subset_insert ..) (subset_insert ..)), ?_, ?_⟩
  · intro z hz bad
    apply False.elim
    apply bad
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨⟨x, mem_insert_self .., e.symm⟩, x, mem_insert_self .., e.symm⟩
    exact (all z hz).mono (subset_insert ..) (subset_insert ..)
  · rcases mem_union.mp (cover (mem_insert_of_mem hx)) with l|r
    · rw [insert_eq_of_mem l]
      have := card_insert_le x B₁
      omega
    · rw [insert_eq_of_mem r]
      have := card_insert_le x A₁
      omega

lemma complete {S A B : Finset V} (hc : G.Connected) (hs : S.Nonempty) (cov : S ⊆ A ∪ B)
    (hr : ready G S A B) :
    2 * G.totalDominationNumber + budget G S ≤ A.card + B.card + budget G univ := by
  by_cases h : S = univ
  · subst S
    have all : ∀ z, good G A B z := by
      intro z
      by_contra bad
      obtain ⟨y, hy, _⟩ := (hr z (mem_univ _) bad).2.1
      exact hy (mem_univ _)
    have := total_le fun z => (all z).1
    have := total_le fun z => (all z).2
    omega
  obtain ⟨x, hx, y, hy, e, one, rest⟩ := boundary hc hs h hr
  obtain ⟨C, D, cover, nextStep, cost⟩ := extend hx hy e one rest cov
  have ih := complete hc (insert_nonempty y S) cover nextStep
  omega
termination_by Fintype.card V - S.card
decreasing_by
  have := card_le_univ (insert y S)
  rw [card_insert_of_notMem hy] at this ⊢
  omega

lemma budget_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    budget G univ = G.edgeFinset.card + (leaves G univ).card := by
  simp [budget, inside]

def square (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

lemma square_bound (hc : G.Connected) (sq : square G) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e,f,g,h⟩ := sq
  let S : Finset V := {a,b,c,d}
  have full : ∀ z ∈ S, good G {a,b} {c,d} z := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨⟨b, by simp, e⟩, d, by simp, h.symm⟩
    · exact ⟨⟨a, by simp, e.symm⟩, c, by simp, f⟩
    · exact ⟨⟨b, by simp, f.symm⟩, d, by simp, g⟩
    · exact ⟨⟨a, by simp, h⟩, c, by simp, g.symm⟩
  have rd : ready G S {a,b} {c,d} := fun z hz bad => (bad (full z hz)).elim
  have res := complete hc (show S.Nonempty from insert_nonempty ..)
    (by intro z hz; simp [S] at hz ⊢; tauto) rd
  have sub : {s(a,b),s(b,c),s(c,d),s(d,a)} ⊆ inside G S := by
    simp [insert_subset_iff, inside_pair, S, e, f, g, h]
  have count := card_le_card sub
  have size : ({s(a,b),s(b,c),s(c,d),s(d,a)} : Finset (Sym2 V)).card = 4 := by
    simp [card_insert_of_notMem, ab, ac, ad, bc, bd, cd, Ne.symm ad,
      Ne.symm ab, Ne.symm ac]
  rw [size] at count
  rw [card_pair ab, card_pair cd, budget_univ] at res
  unfold budget at res
  omega

lemma edge_start (hc : G.Connected) (e : G.Adj x y) (out : ∃ z ∉ ({x,y} : Finset V), G.Adj y z) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card + 2 := by
  have gx : good G {x,y} {y} x := ⟨⟨y, by simp, e⟩, y, by simp, e⟩
  have rd : ready G {x,y} {x,y} {y} := by
    intro v hv bad
    rcases mem_insert.mp hv with rfl|hv
    · exact (bad gx).elim
    obtain rfl := mem_singleton.mp hv
    refine ⟨.inl ⟨x, by simp, e.symm⟩, out, fun z hz ne => ?_⟩
    rw [(mem_insert.mp hz).resolve_right (mt mem_singleton.mp ne)]
    exact gx
  have res := complete hc (insert_nonempty ..) subset_union_left rd
  rw [card_pair e.ne, card_singleton, budget_univ] at res
  have count := card_pos.mpr (show (inside G {x,y}).Nonempty from
    ⟨s(x,y), inside_pair.mpr ⟨e, by simp, by simp⟩⟩)
  unfold budget at res
  omega

lemma edge_bound (hc : G.Connected) (hn : 2 < Fintype.card V) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card + 2 := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨y, e⟩ := hc.preconnected.exists_adj_of_nontrivial x
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (univ : Finset V).card by
      rw [card_pair e.ne, card_univ]; exact hn)
  obtain ⟨p⟩ := hc x v
  obtain ⟨d, _, ha, hb⟩ := p.exists_boundary_dart (↑({x,y} : Finset V)) (by simp) hv
  have ed := d.adj
  change d.fst ∈ ({x,y} : Finset V) at ha
  change d.snd ∉ ({x,y} : Finset V) at hb
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with h|h
  · rw [h] at ed
    exact edge_start hc e.symm ⟨_, by rwa [pair_comm], ed⟩
  · rw [h] at ed
    exact edge_start hc e ⟨_, hb, ed⟩

/- ## Testing the degree at a given rank -/

/-- The accumulated shortfall from degree t. -/
def deficit (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :=
  ∑ v, (t - G.degree v)

omit [DecidableEq V] in
lemma annihilate (h : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card) :
    S.card ≤ G.annihilationNumber := by
  let D := S.val.map (fun v => G.degree v)
  have le : D ≤ G.degreeMultiset :=
    Multiset.map_le_map (val_le_iff.mpr (subset_univ S))
  have ok : D ∈ (Iic G.degreeMultiset).filter (fun s => Multiset.sum s ≤ G.edgeFinset.card) :=
    mem_filter.mpr ⟨mem_Iic.mpr le, h⟩
  have := le_sup (f := Multiset.card) ok
  simpa [D, annihilationNumber] using this

/-- It suffices to check the degree at the desired rank. -/
lemma threshold {k : ℕ} (hk : k ≤ Fintype.card V) (bad : G.annihilationNumber < k) :
    ∃ t, (univ.filter fun x => G.degree x < t).card < k ∧
      k ≤ (univ.filter fun x => G.degree x ≤ t).card ∧
      G.edgeFinset.card + deficit G t < k * t := by
  classical
  let P (t : ℕ) := k ≤ (univ.filter fun x => G.degree x ≤ t).card
  have hp : ∃ t, P t := by
    refine ⟨G.edgeFinset.card, ?_⟩
    simpa [P, G.degree_le_card_edgeFinset] using hk
  let t := Nat.find hp
  have up : P t := Nat.find_spec hp
  let L := univ.filter fun x => G.degree x < t
  let U := univ.filter fun x => G.degree x ≤ t
  have low : L.card < k := by
    by_cases ht : t = 0
    · simp [L, ht]; omega
    have n := Nat.find_min hp (m := t-1) (show t-1 < t by omega)
    have eq : L = univ.filter fun x => G.degree x ≤ t-1 := by
      ext x
      simp only [L, mem_filter, mem_univ, true_and]
      omega
    rw [eq]
    exact lt_of_not_ge n
  refine ⟨t, low, up, ?_⟩
  have sub : L ⊆ U := fun x hx => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hx).2.le⟩
  change k ≤ U.card at up
  obtain ⟨R, hr, cr⟩ := exists_subset_card_eq
    (show k - L.card ≤ (U \ L).card by rw [card_sdiff_of_subset sub]; omega)
  let S := L ∪ R
  have cs : S.card = k := by
    have dis : Disjoint L R := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hr hy)).2 hx
    unfold S
    rw [card_union_of_disjoint dis, cr]
    omega
  have su : S ⊆ U := union_subset sub (hr.trans sdiff_subset)
  have df : deficit G t = ∑ v ∈ S, (t - G.degree v) := by
    refine (sum_subset (subset_univ S) ?_).symm
    intro x _ hx
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun lt =>
      hx (mem_union_left _ (show x ∈ L from mem_filter.mpr ⟨mem_univ _, lt⟩)))
  have eq : (∑ v ∈ S, G.degree v) + deficit G t = k * t := by
    rw [df, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, t := sum_congr rfl fun v hv =>
        Nat.add_sub_of_le (mem_filter.mp (su hv)).2
      _ = _ := by rw [sum_const, smul_eq_mul, cs]
  by_contra! h
  have fail := annihilate (show ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card by omega)
  omega

lemma obstruction (hc : G.Connected) (hn : 2 < Fintype.card V) {k : ℕ}
    (hk : k ≤ G.totalDominationNumber)
    (cost : 2 * k ≤ G.edgeFinset.card + (leaves G univ).card)
    (bad : G.annihilationNumber < k) :
    ∃ t, 3 ≤ t ∧ (univ.filter fun x => G.degree x < t).card < k ∧
      k ≤ (univ.filter fun x => G.degree x ≤ t).card ∧
      G.edgeFinset.card + deficit G t < k * t := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  have kn : k ≤ Fintype.card V := by
    rw [← card_univ]
    refine hk.trans (total_le ?_)
    intro v
    obtain ⟨w, h⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, mem_univ _, h⟩
  obtain ⟨t, low, up, lt⟩ := threshold kn bad
  refine ⟨t, ?_, low, up, lt⟩
  have km : k ≤ G.edgeFinset.card := by
    have n := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at n
    have := card_le_univ (leaves G univ)
    omega
  have df : deficit G 2 = (leaves G univ).card := by
    unfold deficit leaves
    have aux : (∑ v : V, if G.degree v = 1 then 1 else 0) =
        (univ.filter fun v => G.degree v = 1).card := by simp
    rw [← aux]
    apply sum_congr rfl
    intro v _
    have := pos v
    split <;> omega
  by_contra! h
  interval_cases t <;> omega

lemma low_degrees (hc : G.Connected) (hn : 2 < Fintype.card V) {k : ℕ}
    (hk : k ≤ G.totalDominationNumber)
    (cost : 2 * k ≤ G.edgeFinset.card + (leaves G univ).card)
    (many : k ≤ (univ.filter fun x => G.degree x ≤ 2).card) :
    k ≤ G.annihilationNumber := by
  by_contra! bad
  obtain ⟨t, ht, low, _⟩ := obstruction hc hn hk cost bad
  apply low.not_ge
  refine many.trans (card_le_card ?_)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hv).2 ht⟩

/- ## Small transversals

Each vertex requires one neighbor to be selected. First truncate each
neighborhood to at most three elements. A point in three or more sets can
be selected immediately. Otherwise we pair intersecting sets. The strict
bound in the linear case pays for pairing two sets with no private points.
-/

section Cover
omit [Fintype V]

variable {R : V → Finset V} {T : Finset V}

/-- A transversal of the sets indexed by S. -/
def covers (R : V → Finset V) (S D : Finset V) :=
  ∀ x ∈ S, ∃ p ∈ D, p ∈ R x

def weight (R : V → Finset V) (S : Finset V) :=
  (S.biUnion R).card + ∑ x ∈ S, (4 - (R x).card)

/-- The points of a set which also occur elsewhere. -/
def shared (R : V → Finset V) (S : Finset V) (x : V) :=
  R x ∩ (S.erase x).biUnion R

def linear (R : V → Finset V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (R x ∩ R y).card ≤ 1

def twice (R : V → Finset V) (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k ∈ S, k ≠ i → k ≠ j →
    ∀ a ∈ R i, a ∈ R j → a ∉ R k

def light (R : V → Finset V) (S : Finset V) :=
  linear R S ∧ ∃ x ∈ S, 0 < (shared R S x).card ∧ (shared R S x).card < 3

variable {p z : V}

lemma mem_shared : p ∈ shared R S x ↔ p ∈ R x ∧ ∃ y ∈ S, y ≠ x ∧ p ∈ R y := by
  simp [shared, and_assoc, and_left_comm]

lemma step_weight (hx : x ∈ S) (small : (R x).card ≤ 3) :
    weight R S + (shared R S x).card = weight R (S.erase x) + 4 := by
  have u : S.biUnion R = R x ∪ (S.erase x).biUnion R := by
    conv => lhs; rw [← insert_erase hx, biUnion_insert]
  have eq := card_union_add_card_inter (R x) ((S.erase x).biUnion R)
  have sum := add_sum_erase S (fun i => 4 - (R i).card) hx
  unfold weight shared
  rw [u]
  omega

lemma pair_weight (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (small : ∀ i, (R i).card ≤ 3)
    (two : twice R S) :
    weight R S + (shared R S x).card + (shared R S y).card =
      weight R ((S.erase x).erase y) + 8 + (R x ∩ R y).card := by
  have u : shared R S y = shared R (S.erase x) y ∪ (R x ∩ R y) := by
    ext a
    simp only [mem_union, mem_shared, mem_erase, mem_inter]
    grind
  have dis : Disjoint (shared R (S.erase x) y) (R x ∩ R y) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨_, k, hk, ky, ak⟩ := mem_shared.mp ha
    exact two x hx y hy ne k (mem_erase.mp hk).2 (mem_erase.mp hk).1 ky a
      (mem_inter.mp hb).1 (mem_inter.mp hb).2 ak
  have eq := congrArg card u
  rw [card_union_of_disjoint dis] at eq
  have e := step_weight hx (small x)
  have f := step_weight (mem_erase.mpr ⟨ne.symm, hy⟩) (small y)
  omega

lemma next_light
    (mult : twice R S)
    (lin : linear R S) (small : ∀ i, (R i).card ≤ 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (zx : z ≠ x) (zy : z ≠ y)
    (pzx : p ∈ R z) (px : p ∈ R x) (big : 3 ≤ (shared R S z).card) :
    light R ((S.erase x).erase y) := by
  let T := (S.erase x).erase y
  have sub : T ⊆ S := (erase_subset ..).trans (erase_subset ..)
  refine ⟨fun i hi j hj => lin i (sub hi) j (sub hj), z,
    mem_erase.mpr ⟨zy, mem_erase.mpr ⟨zx, hz⟩⟩, ?_, ?_⟩
  · have inc : shared R S z ⊆ shared R T z ∪ (R z ∩ R x) ∪ (R z ∩ R y) := by
      intro a ha
      simp only [mem_shared, mem_union, mem_inter, T, mem_erase] at ha ⊢
      grind
    have a := card_le_card inc
    have b := card_union_le (shared R T z) (R z ∩ R x)
    have c := card_union_le (shared R T z ∪ (R z ∩ R x)) (R z ∩ R y)
    have d := lin z hz x hx zx
    have e := lin z hz y hy zy
    change 0 < (shared R T z).card
    omega
  · by_contra! h
    have eq : shared R T z = R z :=
      eq_of_subset_of_card_le inter_subset_left ((small z).trans h)
    obtain ⟨_, w, hw, wz, pw⟩ := mem_shared.mp (show p ∈ shared R T z by rw [eq]; exact pzx)
    have wx := (mem_erase.mp (mem_erase.mp hw).2).1
    exact mult z hz x hx zx w (sub hw) wz wx p pzx px pw

lemma pair_choice (small : ∀ i, (R i).card ≤ 3) (two : twice R S)
    (has : ∃ i ∈ S, 0 < (shared R S i).card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (R x ∩ R y).Nonempty ∧
      ∀ k : ℕ, 4 * k ≤ weight R ((S.erase x).erase y) →
        (light R ((S.erase x).erase y) → 4 * k < weight R ((S.erase x).erase y)) →
        4 * (k + 1) ≤ weight R S ∧ (light R S → 4 * (k + 1) < weight R S) := by
  have bd (x : V) : (shared R S x).card ≤ 3 :=
    (card_le_card inter_subset_left).trans (small x)
  by_cases lin : linear R S
  · let d (x : V) := (shared R S x).card
    obtain ⟨x, hx, minx⟩ := exists_min_image (S.filter fun i => 0 < d i) d
      (by obtain ⟨i, hi, h⟩ := has; exact ⟨i, mem_filter.mpr ⟨hi,h⟩⟩)
    obtain ⟨xs, xd⟩ := mem_filter.mp hx
    let adj := (S.erase x).filter fun j => 0 < (R x ∩ R j).card
    have an : adj.Nonempty := by
      obtain ⟨a, ha⟩ := card_pos.mp xd
      obtain ⟨ax, j, hj, ne, aj⟩ := mem_shared.mp ha
      exact ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,
        card_pos.mpr ⟨a, mem_inter.mpr ⟨ax,aj⟩⟩⟩⟩
    obtain ⟨y, hy, miny⟩ := exists_min_image adj d an
    obtain ⟨yy, cross⟩ := mem_filter.mp hy
    obtain ⟨yx, ys⟩ := mem_erase.mp yy
    refine ⟨x, xs, y, ys, yx.symm, card_pos.mp cross, fun k weak strict => ?_⟩
    have eq := pair_weight xs ys yx.symm small two
    have dx := bd x
    have dy := bd y
    have lt (h : light R S) : (shared R S x).card < 3 := by
      obtain ⟨_, i, hi, pos, lt⟩ := h
      exact lt_of_le_of_lt (minx i (mem_filter.mpr ⟨hi,pos⟩)) lt
    by_cases hard : 2 ≤ (shared R S x).card ∧ 3 ≤ (shared R S y).card
    · obtain ⟨a, ha, hn⟩ := exists_mem_notMem_of_card_lt_card
        ((lin x xs y ys yx.symm).trans_lt (show 1 < (shared R S x).card from hard.1))
      obtain ⟨ax, z, zs, zx, az⟩ := mem_shared.mp ha
      have zy : z ≠ y := by rintro rfl; exact hn (mem_inter.mpr ⟨ax,az⟩)
      have zm : z ∈ adj := mem_filter.mpr ⟨mem_erase.mpr ⟨zx, zs⟩,
        card_pos.mpr ⟨a, mem_inter.mpr ⟨ax,az⟩⟩⟩
      have s := strict (next_light two lin small xs ys zs zx zy az ax
        (hard.2.trans (miny z zm)))
      exact ⟨by omega, fun h => by have := lt h; omega⟩
    exact ⟨by omega, fun h => by have := lt h; omega⟩
  · have fail := lin
    unfold linear at fail
    push Not at fail
    obtain ⟨x, hx, y, hy, ne, big⟩ := fail
    refine ⟨x, hx, y, hy, ne, card_pos.mp (by omega), fun k weak _ => ⟨?_,
      fun h => (lin h.1).elim⟩⟩
    have eq := pair_weight hx hy ne small two
    have := bd x
    have := bd y
    omega

lemma covers.add (x : V) (h : covers R (S.erase x) A) (hp : p ∈ R x) :
    covers R S (insert p A) := by
  intro i hi
  by_cases eq : i = x
  · exact ⟨p, mem_insert_self .., eq.symm ▸ hp⟩
  obtain ⟨a, ha, e⟩ := h i (mem_erase.mpr ⟨eq,hi⟩)
  exact ⟨a, mem_insert_of_mem ha, e⟩

/-- A transversal estimate for sets of size at most three. -/
lemma transversal (R : V → Finset V) (nonempty : ∀ i, (R i).Nonempty)
    (small : ∀ i, (R i).card ≤ 3) (S : Finset V) :
    ∃ D, covers R S D ∧ 4 * D.card ≤ weight R S ∧
      (twice R S → light R S → 4 * D.card < weight R S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases sn : S.Nonempty
  · by_cases two : twice R S
    · by_cases has : ∃ i ∈ S, 0 < (shared R S i).card
      · obtain ⟨i, hi, j, hj, ne, ⟨p,hp⟩, choose⟩ := pair_choice small two has
        let T := (S.erase i).erase j
        have sub : T ⊂ S := (erase_subset ..).trans_ssubset (erase_ssubset hi)
        have tt : twice R T := fun a ha b hb ab c hc =>
          two a (sub.1 ha) b (sub.1 hb) ab c (sub.1 hc)
        obtain ⟨D, hd, cost, strict⟩ := ih T sub
        have hh := (covers.add j hd (mem_inter.mp hp).2).add i (mem_inter.mp hp).1
        rw [insert_idem] at hh
        obtain ⟨a,b⟩ := choose D.card cost (strict tt)
        have := card_insert_le p D
        exact ⟨_, hh, by omega, fun _ h => by have := b h; omega⟩
      obtain ⟨i, hi⟩ := sn
      obtain ⟨p,hp⟩ := nonempty i
      obtain ⟨D, hd, cost, _⟩ := ih _ (erase_ssubset hi)
      have h := step_weight hi (small i)
      have hn : ¬ 0 < (shared R S i).card := fun h => has ⟨i,hi,h⟩
      have := card_insert_le p D
      exact ⟨_, hd.add i hp, by omega, fun _ ⟨_,j,hj,pos,_⟩ => (has ⟨j,hj,pos⟩).elim⟩
    have fail := two
    unfold twice at fail
    push Not at fail
    obtain ⟨i, hi, j, hj, ij, k, hk, ki, kj, p, pi, pj, pk⟩ := fail
    let T := S.filter fun i => p ∉ R i
    have sub : T ⊂ S := ⟨filter_subset .., fun s => (mem_filter.mp (s hi)).2 pi⟩
    obtain ⟨D, hd, cost, _⟩ := ih _ sub
    have inc : insert p (T.biUnion R) ⊆ S.biUnion R :=
      insert_subset (mem_biUnion.mpr ⟨i,hi,pi⟩) (biUnion_subset_biUnion_of_subset_left R sub.1)
    have le := card_le_card inc
    have none : p ∉ T.biUnion R := by
      intro h
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp h
      exact (mem_filter.mp ha).2 pa
    rw [card_insert_of_notMem none] at le
    have sub' : {i,j,k} ⊆ S \ T := by
      simp [T, insert_subset_iff, hi, hj, hk, pi, pj, pk]
    have num := card_le_card sub'
    rw [card_insert_of_notMem (by simp [ij, ki.symm]), card_pair kj.symm] at num
    have sum : 3 ≤ ∑ a ∈ S \ T, (4 - (R a).card) := by
      calc
        _ ≤ (S \ T).card := num
        _ = ∑ _a ∈ S \ T, 1 := by simp
        _ ≤ _ := sum_le_sum fun a _ => by have := small a; omega
    have eq := sum_sdiff sub.1 (f := fun a => 4 - (R a).card)
    refine ⟨insert p D, ?_, ?_, fun h => (two h).elim⟩
    · intro a ha
      by_cases pa : p ∈ R a
      · exact ⟨p, mem_insert_self .., pa⟩
      obtain ⟨b,hb,e⟩ := hd a (mem_filter.mpr ⟨ha,pa⟩)
      exact ⟨b, mem_insert_of_mem hb, e⟩
    · have := card_insert_le p D
      unfold weight at cost ⊢
      omega
  · rw [not_nonempty_iff_eq_empty.mp sn]
    exact ⟨∅, by simp [covers], by simp, by simp [light]⟩

end Cover

/-- Start with A, which already dominates S. Points in B can be discarded
if all their neighbors lie in S. -/
lemma residual (pos : ∀ v, 0 < G.degree v)
    (ok : ∀ v ∈ S, hits G A v) (skip : ∀ w ∈ B, ∀ v, G.Adj w v → v ∈ S) :
    4 * G.totalDominationNumber + B.card + S.card + (∑ v ∈ S, (3 - G.degree v)) ≤
      2 * Fintype.card V + deficit G 3 + 4 * A.card := by
  have ex (v : V) : ∃ T ⊆ G.neighborFinset v, T.card = min 3 (G.degree v) :=
    exists_subset_card_eq (by rw [card_neighborFinset_eq_degree]; exact min_le_right ..)
  choose R sub size using ex
  have ne (v : V) : (R v).Nonempty := card_pos.mp (by rw [size]; have := pos v; omega)
  have small (v : V) : (R v).card ≤ 3 := by rw [size]; exact min_le_left ..
  obtain ⟨D, hd, bd, _⟩ := transversal R ne small Sᶜ
  have le : G.totalDominationNumber ≤ (A ∪ D).card := by
    apply total_le
    intro v
    by_cases hv : v ∈ S
    · exact (ok v hv).mono subset_union_left
    obtain ⟨w,hw,e⟩ := hd v (mem_compl.mpr hv)
    exact ⟨w, mem_union_right _ hw, (G.mem_neighborFinset _ _).mp (sub v e)⟩
  have eq : (∑ v ∈ Sᶜ, (4 - (R v).card)) =
      Sᶜ.card + ∑ v ∈ Sᶜ, (3 - G.degree v) := by
    calc
      _ = ∑ v ∈ Sᶜ, (1 + (3 - G.degree v)) := sum_congr rfl fun v _ => by rw [size]; omega
      _ = _ := by simp [sum_add_distrib]
  have sub' : Sᶜ.biUnion R ⊆ Bᶜ := by
    intro w hw
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    exact mem_compl.mpr fun h => mem_compl.mp hv
      (skip w h v ((G.mem_neighborFinset _ _).mp (sub v hw)).symm)
  have a := card_le_card sub'
  have b := card_add_card_compl S
  have c := card_add_card_compl B
  have d := card_union_le A D
  have f := sum_add_sum_compl S (fun v => 3 - G.degree v)
  unfold weight at bd
  unfold deficit
  omega

lemma four_bound (pos : ∀ v, 0 < G.degree v) :
    4 * G.totalDominationNumber ≤ 2 * Fintype.card V + deficit G 3 := by
  simpa using residual (A := ∅) (B := ∅) (S := ∅) pos (by simp) (by simp)

def nb (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  A.biUnion fun x => G.neighborFinset x

lemma mem_nb : x ∈ nb G A ↔ hits G A x := by
  simp [nb, hits, adj_comm]

omit [DecidableEq V] in
lemma leaf_unique {z : V} (hx : x ∈ leaves G univ) (e : G.Adj x y) (f : G.Adj x z) :
    y = z := by
  apply (card_le_one (s := G.neighborFinset x)).mp _ y ((G.mem_neighborFinset _ _).mpr e)
    z ((G.mem_neighborFinset _ _).mpr f)
  rw [card_neighborFinset_eq_degree, (mem_filter.mp hx).2]

lemma supports_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (nb G (leaves G univ)).card ≤ (leaves G univ).card := by
  unfold nb
  refine (card_biUnion_le).trans ?_
  simp_rw [card_neighborFinset_eq_degree]
  calc
    _ ≤ ∑ _v ∈ leaves G univ, 1 := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ = _ := by simp

omit [DecidableRel G.Adj] in
lemma closed (hc : G.Connected) (hs : S.Nonempty)
    (h : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) : S = univ := by
  obtain ⟨v,hv⟩ := hs
  apply eq_univ_of_forall
  intro w
  by_contra hw
  obtain ⟨p⟩ := hc v w
  obtain ⟨d, _, ha, hb⟩ := p.exists_boundary_dart S hv hw
  exact hb (h _ ha _ d.adj)

lemma support_neighbor (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (hx : x ∈ nb G (leaves G univ)) :
    ∃ y ∉ leaves G univ, G.Adj x y := by
  by_contra! fail
  obtain ⟨u, _, e⟩ := mem_nb.mp hx
  have eq : insert x (G.neighborFinset x) = univ := by
    refine closed hc (insert_nonempty ..) ?_
    intro v hv w vw
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr vw)
    have xv := (G.mem_neighborFinset _ _).mp hv
    rw [leaf_unique (Classical.byContradiction fun hn => fail v hn xv) vw xv.symm]
    exact mem_insert_self ..
  apply h.not_ge
  rw [← card_pair e.ne]
  apply total_le
  intro v
  have hv : v ∈ insert x (G.neighborFinset x) := eq.symm ▸ mem_univ _
  rcases mem_insert.mp hv with rfl|hv
  · exact ⟨u, by simp, e⟩
  exact ⟨x, by simp, ((G.mem_neighborFinset _ _).mp hv).symm⟩

/-- Save at least two units per three leaves in the transversal bound. -/
lemma leaf_bound (hc : G.Connected) (pos : ∀ v, 0 < G.degree v)
    (h : 2 < G.totalDominationNumber) :
    12 * G.totalDominationNumber + 2 * (leaves G univ).card ≤
      6 * Fintype.card V + 3 * deficit G 3 := by
  let L := leaves G univ
  let P := nb G L
  let X := (P ∪ nb G P) \ L
  have lp : L ⊆ nb G P := by
    intro v hv
    obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj v).mp (pos v)
    exact mem_nb.mpr ⟨w, mem_nb.mpr ⟨v,hv,e.symm⟩, e⟩
  have sp : P.card ≤ L.card := supports_card G
  have px : P ⊆ X := by
    intro v hv
    obtain ⟨w,hw,e⟩ := support_neighbor hc h hv
    obtain ⟨u,hu,f⟩ := mem_nb.mp hv
    refine mem_sdiff.mpr ⟨mem_union_left _ hv, fun hl => hw ?_⟩
    rwa [leaf_unique hl e f]
  have count (C : Finset V) (sub : L ⊆ C) :
      2 * L.card ≤ ∑ v ∈ C, (3 - G.degree v) := by
    calc
      _ = ∑ _v ∈ L, 2 := by simp [mul_comm]
      _ = ∑ v ∈ L, (3 - G.degree v) := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
      _ ≤ _ := sum_le_sum_of_subset sub
  have first := residual (S := nb G P) (A := P) (B := P) pos
    (fun _ hv => mem_nb.mp hv) (fun w hw v e => mem_nb.mpr ⟨w,hw,e.symm⟩)
  have c₁ := count _ lp
  have su : X ∪ L ⊆ P ∪ nb G P :=
    union_subset sdiff_subset (lp.trans subset_union_right)
  have dis : Disjoint X L := sdiff_disjoint
  have sz := (card_le_card su).trans (card_union_le ..)
  rw [card_union_of_disjoint dis] at sz
  have ok : ∀ v ∈ X ∪ L, hits G X v := by
    intro v hv
    rcases mem_union.mp (su hv) with pv|nv
    · obtain ⟨w,hw,e⟩ := support_neighbor hc h pv
      exact ⟨w, mem_sdiff.mpr ⟨mem_union_right _ (mem_nb.mpr ⟨v,pv,e.symm⟩),hw⟩,e⟩
    exact (mem_nb.mp nv).mono px
  have sup : X ∪ L ⊆ nb G X := fun v hv => mem_nb.mpr (ok v hv)
  have skip : ∀ w ∈ X ∪ L, ∀ v, G.Adj w v → v ∈ nb G X := by
    intro w hw v e
    rcases mem_union.mp hw with hw|hw
    · exact mem_nb.mpr ⟨w,hw,e.symm⟩
    exact sup (mem_union_left _ (px (mem_nb.mpr ⟨w,hw,e.symm⟩)))
  have second := residual (A := X) pos (fun _ hv => mem_nb.mp hv) skip
  have c₂ := count _ (subset_union_right.trans sup)
  have sz' := card_le_card sup
  rw [card_union_of_disjoint dis] at second sz'
  change 12 * G.totalDominationNumber + 2 * L.card ≤ _
  omega

/- ## Eliminating all degree thresholds above three -/

def excess (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∑ v, (G.degree v - 3)

def twos (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun v => G.degree v = 2

omit [DecidableEq V] in
lemma accounting (pos : ∀ v, 0 < G.degree v) :
    deficit G 3 = 2 * (leaves G univ).card + (twos G).card ∧
    2 * G.edgeFinset.card + deficit G 3 = 3 * Fintype.card V + excess G := by
  constructor
  · calc
      _ = ∑ v, ((if G.degree v = 1 then 2 else 0) +
          (if G.degree v = 2 then 1 else 0)) := by
            apply sum_congr rfl
            intro v _
            have := pos v
            split_ifs <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp [leaves, twos, mul_comm]
  · rw [← G.sum_degrees_eq_twice_card_edges]
    unfold deficit excess
    rw [← sum_add_distrib]
    calc
      _ = ∑ v, (3 + (G.degree v - 3)) := sum_congr rfl fun v _ => by omega
      _ = _ := by simp [sum_add_distrib, mul_comm]

omit [DecidableEq V] in
lemma large_threshold (pos : ∀ v, 0 < G.degree v) {t : ℕ} (ht : 4 ≤ t) :
    t * (6 * Fintype.card V + 3 * deficit G 3) ≤
      12 * (G.edgeFinset.card + deficit G t) + t * (2 * (leaves G univ).card) := by
  have bd : ∀ v, t * (6 + 3 * (3 - G.degree v)) ≤
      6 * G.degree v + 12 * (t - G.degree v) + t * (if G.degree v = 1 then 2 else 0) := by
    intro v
    have := pos v
    by_cases h : G.degree v = 1
    · rw [if_pos h, h]; omega
    rw [if_neg h]
    by_cases he : G.degree v = 2
    · rw [he]; omega
    rw [Nat.sub_eq_zero_of_le (show 3 ≤ G.degree v by omega)]
    omega
  have b := sum_le_sum (s := univ) fun v _ => bd v
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← sum_filter, G.sum_degrees_eq_twice_card_edges] at b
  unfold deficit leaves
  convert b using 1 <;> first | rfl | ring

omit [DecidableEq V] in
lemma above_half {t k : ℕ}
    (lt : G.edgeFinset.card + deficit G t < k * t) :
    Fintype.card V < 2 * k := by
  have b : Fintype.card V * t ≤ 2 * G.edgeFinset.card + 2 * deficit G t := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    unfold deficit
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _v : V, t := by simp
      _ ≤ _ := sum_le_sum fun v _ => by omega
  exact lt_of_mul_lt_mul_right (by rw [mul_assoc]; omega : Fintype.card V * t < 2 * k * t)
    (Nat.zero_le _)

lemma rank_three (hc : G.Connected) (hn : 2 < Fintype.card V) {k : ℕ}
    (hk : k ≤ G.totalDominationNumber)
    (cost : 2 * k ≤ G.edgeFinset.card + (leaves G univ).card)
    (bad : G.annihilationNumber < k) :
    (univ.filter fun x => G.degree x < 3).card < k ∧
    k ≤ (univ.filter fun x => G.degree x ≤ 3).card ∧
    G.edgeFinset.card + deficit G 3 < 3 * k ∧
    2 * excess G + 4 + 12 * (G.totalDominationNumber - k) ≤ (twos G).card := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  obtain ⟨t, ht, low, up, lt⟩ := obstruction hc hn hk cost bad
  have half := above_half lt
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le up)
  have dv : t ≤ G.degree v := le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have dn := G.degree_lt_card_verts v
  have lb := leaf_bound hc pos (by omega)
  have eq : t = 3 := by
    by_contra ne
    have a := large_threshold pos (show 4 ≤ t by omega)
    have b := Nat.mul_le_mul_left t lb
    have c := Nat.mul_le_mul_left (12 * t) hk
    nlinarith only [a,b,c,lt]
  subst t
  obtain ⟨d,e⟩ := accounting pos
  exact ⟨low, up, by omega, by omega⟩

/- ## Packing disjoint neighborhoods

Choose centers greedily by score. Each choice removes all competing
centers with an overlapping neighborhood. Bound their total score by
counting incidences at the neighbors of the chosen center. Use the
transversal bound on the remaining undominated vertices.
-/

def near (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ twos G).card

def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ leaves G univ).card

def score (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  if 3 ≤ G.degree x then min 3 (near G x + leafCount G x)
  else if G.degree x = 2 ∧ 2 ≤ near G x + 2 * leafCount G x
  then min 3 (near G x + 2 * leafCount G x) else 0

def ends (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun x => G.degree x = 2 ∧ near G x = 1

lemma incidences (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (∑ x ∈ S, (G.neighborFinset x ∩ T).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ S).card := by
  have eq (U : Finset V) (x : V) :
      (G.neighborFinset x ∩ U).card = ∑ v ∈ U, if G.Adj v x then 1 else 0 := by
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [adj_comm, and_comm]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by simp [adj_comm]

lemma local_count (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    near G x + leafCount G x ≤ G.degree x ∧
    near G x + 2 * leafCount G x ≤ ∑ v ∈ G.neighborFinset x, (3 - G.degree v) := by
  have eq (v : V) : (if G.degree v = 2 then 1 else 0) + (if G.degree v = 1 then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have bd (v : V) : (if G.degree v = 2 then 1 else 0) + 2 * (if G.degree v = 1 then 1 else 0)
      ≤ 3 - G.degree v := by split_ifs <;> omega
  have a := sum_le_sum (s := G.neighborFinset x) fun v _ => eq v
  have b := sum_le_sum (s := G.neighborFinset x) fun v _ => bd v
  have inter (p : V → Prop) [DecidablePred p] :
      G.neighborFinset x ∩ univ.filter p = (G.neighborFinset x).filter p := by ext; simp
  simp only [sum_add_distrib, ← mul_sum] at b
  simpa [sum_add_distrib, near, twos, leaves, leafCount, inter] using And.intro a b

lemma score_sum (hc : G.Connected) (pos : ∀ v, 0 < G.degree v)
    (h : 2 < G.totalDominationNumber) :
    2 * (twos G).card + (leaves G univ).card ≤
      (∑ x, score G x) + excess G + (ends G).card := by
  have point (x : V) : near G x + leafCount G x +
      (if G.degree x = 2 then leafCount G x else 0) ≤
      score G x + (G.degree x - 3) + (if G.degree x = 2 ∧ near G x = 1 then 1 else 0) +
      (if G.degree x = 1 then near G x else 0) := by
    have le := (local_count G x).1
    have p := pos x
    have lt : leafCount G x < G.degree x := by
      by_cases hx : x ∈ nb G (leaves G univ)
      · obtain ⟨y,hy,e⟩ := support_neighbor hc h hx
        rw [← card_neighborFinset_eq_degree]
        refine card_lt_card ⟨inter_subset_left, fun s => hy ?_⟩
        exact (mem_inter.mp (s ((G.mem_neighborFinset _ _).mpr e))).2
      have empty : G.neighborFinset x ∩ leaves G univ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hx (mem_nb.mpr ⟨v,(mem_inter.mp hv).2,
          (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩)
      simpa [leafCount, empty] using p
    unfold score
    split_ifs <;> omega
  have ns : ∑ x, near G x = 2 * (twos G).card := by
    unfold near
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ twos G, 2 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp [mul_comm]
  have ls : ∑ x, leafCount G x = (leaves G univ).card := by
    unfold leafCount
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ leaves G univ, 1 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp
  have cross : ∑ v ∈ twos G, leafCount G v = ∑ v ∈ leaves G univ, near G v :=
    incidences ..
  have b := sum_le_sum (s := univ) fun v _ => point v
  simp only [sum_add_distrib, ← sum_filter, ns, ls, sum_const, smul_eq_mul, mul_one] at b
  unfold excess ends twos leaves at *
  omega

lemma conflict_size (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (insert x (nb G (G.neighborFinset x))).card +
      (∑ v ∈ G.neighborFinset x, (3 - G.degree v)) ≤
      1 + 2 * G.degree x + ∑ v ∈ G.neighborFinset x, (G.degree v - 3) := by
  let N := G.neighborFinset x
  let R := fun v => (G.neighborFinset v).erase x
  have sub : insert x (nb G N) ⊆ insert x (N.biUnion R) := by
    intro w hw
    by_cases eq : w = x
    · simp [eq]
    obtain ⟨v,hv,e⟩ := mem_nb.mp ((mem_insert.mp hw).resolve_left eq)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hv,mem_erase.mpr
      ⟨eq, (G.mem_neighborFinset _ _).mpr e.symm⟩⟩)
  have b := (card_le_card sub).trans (card_insert_le ..)
  have c : (N.biUnion R).card ≤ ∑ v ∈ N, (R v).card := card_biUnion_le
  have d : (∑ v ∈ N, (R v).card) + (∑ v ∈ N, (3 - G.degree v)) =
      2 * G.degree x + ∑ v ∈ N, (G.degree v - 3) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ N, (2 + (G.degree v - 3)) := by
        apply sum_congr rfl
        intro v hv
        have e := (G.mem_neighborFinset _ _).mp hv
        have pos := (G.degree_pos_iff_exists_adj v).mpr ⟨x,e.symm⟩
        unfold R
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.symm),
          card_neighborFinset_eq_degree]
        omega
      _ = _ := by simp [N, sum_add_distrib, mul_comm]
  unfold N at *
  omega

lemma conflict_cost (h : 0 < score G x) :
    (insert x (nb G (G.neighborFinset x))).card * score G x + 18 ≤
      6 * G.degree x + 6 * (∑ v ∈ G.neighborFinset x, (3 - G.degree v)) +
        3 * (∑ v ∈ G.neighborFinset x, (G.degree v - 3)) := by
  have a := conflict_size G x
  obtain ⟨b,c⟩ := local_count G x
  have bound : score G x ≤ 3 := by unfold score; split_ifs <;> omega
  interval_cases e : score G x <;> unfold score at e <;> split_ifs at e <;> omega

lemma packing (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ A : Finset V, A ⊆ S ∧
      (∑ v ∈ S, score G v) + 18 * A.card ≤
        6 * (nb G A).card + 6 * (∑ v ∈ nb G A, (3 - G.degree v)) +
          3 * (∑ v ∈ nb G A, (G.degree v - 3)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases sn : S.Nonempty
  · obtain ⟨x,hx,mx⟩ := exists_max_image S (score G) sn
    by_cases pos : 0 < score G x
    · let N := G.neighborFinset x
      let C := insert x (nb G N)
      let T := S \ C
      have xc : x ∈ C := mem_insert_self ..
      have sub : T ⊂ S :=
        ⟨sdiff_subset, fun s => (mem_sdiff.mp (s hx)).2 xc⟩
      obtain ⟨A, ha, bound⟩ := ih T sub
      have dis : Disjoint N (nb G A) := by
        refine Finset.disjoint_left.mpr ?_
        intro v hv hn
        obtain ⟨w,hw,e⟩ := mem_nb.mp hn
        exact (mem_sdiff.mp (ha hw)).2 (mem_insert_of_mem (mem_nb.mpr ⟨v,hv,e.symm⟩))
      have loss : (∑ v ∈ S \ T, score G v) ≤ C.card * score G x := by
        have s : S \ T ⊆ C := by
          intro v hv
          by_contra hn
          exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,hn⟩)
        calc
          _ ≤ ∑ _v ∈ S \ T, score G x := sum_le_sum fun v hv =>
            mx v (mem_sdiff.mp hv).1
          _ = _ := sum_const _
          _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card s)
      have total := sum_sdiff sub.1 (f := score G)
      have cost := conflict_cost pos
      have eq : nb G (insert x A) = N ∪ nb G A := biUnion_insert
      refine ⟨insert x A, insert_subset hx (ha.trans sub.1), ?_⟩
      rw [eq, card_union_of_disjoint dis, sum_union dis, sum_union dis]
      have ca := card_insert_le x A
      unfold C N at *
      rw [card_neighborFinset_eq_degree]
      omega
    · have zero : (∑ v ∈ S, score G v) = 0 :=
        sum_eq_zero fun v hv => by have := mx v hv; omega
      exact ⟨∅, empty_subset _, by rw [zero]; simp⟩
  · exact ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp sn]⟩

lemma packed_bound (pos : ∀ v, 0 < G.degree v) :
    24 * G.totalDominationNumber + (∑ x, score G x) ≤
      12 * Fintype.card V + 6 * deficit G 3 + 3 * excess G := by
  obtain ⟨A,_,h⟩ := packing G univ
  have r := residual (S := nb G A) (A := A) (B := A) pos
    (fun _ hv => mem_nb.mp hv) (fun w hw v e => mem_nb.mpr ⟨w,hw,e.symm⟩)
  have b : (∑ v ∈ nb G A, (G.degree v - 3)) ≤ excess G :=
    sum_le_sum_of_subset (subset_univ _)
  omega

lemma ends_bound (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v) {k : ℕ} (hk : k ≤ G.totalDominationNumber)
    (gap : G.edgeFinset.card + deficit G 3 < 3 * k) :
    8 + 24 * (G.totalDominationNumber - k) ≤ (ends G).card + 3 * (leaves G univ).card := by
  have p := packed_bound pos
  have s := score_sum hc pos h
  obtain ⟨d,e⟩ := accounting pos
  omega

lemma even_ends (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (ends G).card := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ G.degree x = 2 ∧ G.degree y = 2
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have eq : ends G = univ.filter fun v => Odd (H.degree v) := by
    ext v
    simp only [ends, mem_filter, mem_univ, true_and]
    by_cases hv : G.degree v = 2
    · have e : H.neighborFinset v = G.neighborFinset v ∩ twos G := by
        ext w
        simp [H, twos, hv]
      have d : H.degree v = near G v := by
        rw [← card_neighborFinset_eq_degree, e]; rfl
      rw [d, Nat.odd_iff]
      have := (local_count G v).1
      omega
    · have e : H.neighborFinset v = ∅ := by ext; simp [H,hv]
      simp [hv, ← H.card_neighborFinset_eq_degree, e]
  rw [eq]
  exact H.even_card_odd_degree_vertices

lemma count_low (pos : ∀ v, 0 < G.degree v) :
    (univ.filter fun v => G.degree v < 3).card =
      (leaves G univ).card + (twos G).card := by
  have eq : (univ.filter fun v => G.degree v < 3) = leaves G univ ∪ twos G := by
    ext v
    simp only [leaves, twos, mem_union, mem_filter, mem_univ, true_and]
    have := pos v
    omega
  rw [eq, card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy => by
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    omega

/- ## Restrictions on counterexamples and the equivalent inequality -/

/-- Numerical and local restrictions on a counterexample.
The parameter r is the allowance for graphs with no four-cycle. -/
structure Necessary (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop where
  low : (leaves G univ).card + (twos G).card + r < G.totalDominationNumber
  rank : G.totalDominationNumber ≤ (univ.filter fun x => G.degree x ≤ 3).card + r
  gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber
  many : 2 * excess G + 4 + 12 * r ≤ (twos G).card
  chains : 8 + 24 * r ≤ (ends G).card + 3 * (leaves G univ).card
  order : (r = 0 → 12 ≤ Fintype.card V) ∧ (r = 1 → 36 ≤ Fintype.card V)
  leafless : (leaves G univ).card = 0 →
    (r = 0 → 14 ≤ Fintype.card V) ∧ (r = 1 → 52 ≤ Fintype.card V)
  localBound : ∀ A : Finset V,
    4 * G.totalDominationNumber + (nb G A).card + (∑ v ∈ nb G A, (3 - G.degree v)) ≤
      2 * Fintype.card V + deficit G 3 + 3 * A.card

lemma necessary (hc : G.Connected) (hn : 2 < Fintype.card V) {r : ℕ}
    (cost : 2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card + 2 * r)
    (bad : G.annihilationNumber + r < G.totalDominationNumber) : Necessary G r := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  let k := G.totalDominationNumber - r
  have hk : k ≤ G.totalDominationNumber := Nat.sub_le ..
  obtain ⟨low,up,lt,many⟩ := rank_three hc hn hk (by unfold k; omega) (by unfold k; omega)
  rw [count_low pos] at low
  have h : 2 < G.totalDominationNumber := by omega
  have chains := ends_bound hc h pos hk lt
  have e : (ends G).card ≤ (twos G).card := by
    apply card_le_card
    exact fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
  have eq : G.totalDominationNumber - k = r := by unfold k; omega
  rw [eq] at chains many
  have b := leaf_bound hc pos h
  obtain ⟨d,_⟩ := accounting pos
  obtain ⟨a,ha⟩ := even_ends G
  refine ⟨by omega, by omega, by omega, many, chains, ?_, ?_, ?_⟩
  · constructor
    · intro hr
      by_cases hl : (leaves G univ).card = 0
      · omega
      by_cases hl' : (leaves G univ).card = 1
      · have : 6 ≤ (ends G).card := by omega
        omega
      by_cases hy : (twos G).card = 4
      · have : excess G = 0 := by omega
        by_contra! ns
        have : Fintype.card V = 11 := by omega
        omega
      omega
    · intro hr; omega
  · intro hl
    constructor <;> intro hr <;> omega
  · intro A
    have := residual (S := nb G A) (A := A) (B := A) pos
      (fun _ hv => mem_nb.mp hv) (fun w hw v e => mem_nb.mpr ⟨w,hw,e.symm⟩)
    omega

/-- These sufficient conditions cover both choices of the four-cycle allowance. -/
lemma sufficient (hc : G.Connected) (hn : 2 < Fintype.card V) {r : ℕ}
    (cost : 2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card + 2 * r)
    (caseBound :
      (twos G).card < 2 * excess G + 4 + 12 * r ∨
      (ends G).card + 3 * (leaves G univ).card < 8 + 24 * r ∨
      G.totalDominationNumber ≤ (leaves G univ).card + (twos G).card + r ∨
      (r = 0 ∧ Fintype.card V < 12) ∨ (r = 1 ∧ Fintype.card V < 36)) :
    G.totalDominationNumber ≤ G.annihilationNumber + r := by
  by_contra! bad
  have h := necessary hc hn cost bad
  rcases caseBound with a|b|c|⟨d,e⟩|⟨d,e⟩
  · exact a.not_ge h.many
  · exact b.not_ge h.chains
  · exact h.low.not_ge c
  · exact e.not_ge (h.order.1 d)
  · exact e.not_ge (h.order.2 d)

omit [DecidableEq V] in
lemma degree_budget (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * G.annihilationNumber ≤ G.edgeFinset.card + deficit G 3 := by
  let F := (Iic G.degreeMultiset).filter (fun D => Multiset.sum D ≤ G.edgeFinset.card)
  have bound (D : Multiset ℕ) : 3 * D.card ≤ D.sum + (D.map (fun d => 3 - d)).sum := by
    induction D using Multiset.induction_on with
    | empty => simp
    | cons a D ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons]
      omega
  have point (D : Multiset ℕ) (h : D ∈ F) : 3 * D.card ≤ G.edgeFinset.card + deficit G 3 := by
    obtain ⟨hD,hs⟩ := mem_filter.mp h
    obtain ⟨T,ht⟩ := Multiset.le_iff_exists_add.mp (mem_Iic.mp hD)
    have eq : deficit G 3 = (G.degreeMultiset.map (fun d => 3 - d)).sum := by
      unfold degreeMultiset
      rw [Multiset.map_map]
      rfl
    rw [eq, ht, Multiset.map_add, Multiset.sum_add]
    have := bound D
    omega
  change 3 * F.sup Multiset.card ≤ _
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  exact Finset.sup_le_iff.mpr fun D h => (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    ((Nat.mul_comm D.card 3).le.trans (point D h))

/-- Once the edge bound holds, the only remaining degree threshold is three. -/
lemma reduction (hc : G.Connected) (hn : 2 < Fintype.card V) {r : ℕ}
    (cost : 2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G univ).card + 2 * r) :
    G.totalDominationNumber ≤ G.annihilationNumber + r ↔
      3 * G.totalDominationNumber ≤ G.edgeFinset.card + 2 * (leaves G univ).card +
        (twos G).card + 3 * r := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  have eq := (accounting pos).1
  constructor
  · intro h
    have := degree_budget G
    omega
  · intro h
    by_contra! bad
    have := (necessary hc hn cost bad).gap
    omega

lemma allowance (hc : G.Connected) (hn : 2 < Fintype.card V) [Decidable (square G)] :
    2 * G.totalDominationNumber ≤
      G.edgeFinset.card + (leaves G univ).card + 2 * (if square G then 0 else 1) := by
  split
  · simpa using square_bound hc (by assumption)
  · exact edge_bound hc hn

lemma criterion (hc : G.Connected) (hn : 2 < Fintype.card V) [Decidable (square G)] :
    G.totalDominationNumber ≤ G.annihilationNumber + (if square G then 0 else 1) ↔
      3 * G.totalDominationNumber ≤ G.edgeFinset.card + 2 * (leaves G univ).card +
        (twos G).card + 3 * (if square G then 0 else 1) :=
  reduction hc hn (allowance hc hn)


/- ## A partial dominating set followed by a disjoint packing -/

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  S.card + ∑ v ∈ S, (3 - G.degree v)

def safe (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  univ.filter fun w => G.neighborFinset w ⊆ S

lemma mem_safe : x ∈ safe G S ↔ ∀ v, G.Adj x v → v ∈ S := by
  simp only [safe, mem_filter, mem_univ, true_and, subset_iff, mem_neighborFinset]

lemma nb_mono (h : A ⊆ B) : nb G A ⊆ nb G B :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma nb_union : nb G (A ∪ B) = nb G A ∪ nb G B := by
  ext x
  simp only [mem_nb, hits, mem_union]
  grind

lemma self_safe (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    A ⊆ safe G (nb G A) :=
  fun w hw => mem_safe.mpr fun _ e => mem_nb.mpr ⟨w,hw,e.symm⟩

lemma safe_mono (h : A ⊆ B) : safe G A ⊆ safe G B :=
  fun _ hw => mem_safe.mpr fun _ e => h (mem_safe.mp hw _ e)

lemma safe_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    safe G S = (nb G Sᶜ)ᶜ := by
  ext x
  simp [mem_safe, mem_nb, hits]
  grind

lemma nb_safe (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    nb G (safe G S) ⊆ S := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_nb.mp hx
  exact mem_safe.mp hy x e.symm

lemma mass_union (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint A B) :
    mass G (A ∪ B) = mass G A + mass G B := by
  unfold mass
  rw [card_union_of_disjoint h, sum_union h]
  omega

omit [DecidableEq V] in
lemma mass_mono (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ B) :
    mass G A ≤ mass G B := Nat.add_le_add (card_le_card h) (sum_le_sum_of_subset h)

lemma mass_diff (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    mass G (A ∪ B) = mass G A + mass G (B \ A) := by
  rw [← mass_union G (show Disjoint A (B \ A) from sdiff_disjoint.symm)]
  congr 1
  ext v
  simp

lemma safe_bound (pos : ∀ v, 0 < G.degree v) (A : Finset V) :
    4 * G.totalDominationNumber + mass G (nb G A) + (safe G (nb G A)).card ≤
      2 * Fintype.card V + deficit G 3 + 4 * A.card := by
  have := residual pos (A := A) (S := nb G A) (B := safe G (nb G A))
    (fun _ hv => mem_nb.mp hv) (fun _ hw => mem_safe.mp hw)
  unfold mass
  omega

lemma safe_disjoint (pos : ∀ v, 0 < G.degree v) (d : Disjoint A B) :
    Disjoint (safe G A) (safe G B) := by
  apply Finset.disjoint_left.mpr
  intro v ha hb
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj v).mp (pos v)
  exact Finset.disjoint_left.mp d (mem_safe.mp ha w e) (mem_safe.mp hb w e)

lemma safe_join (pos : ∀ v, 0 < G.degree v) (d : Disjoint A B) :
    (safe G A).card + (safe G B).card ≤ (safe G (A ∪ B)).card := by
  rw [← card_union_of_disjoint (safe_disjoint pos d)]
  exact card_le_card (union_subset (safe_mono subset_union_left) (safe_mono subset_union_right))

/-- Only centers touching an already dominated vertex need to be removed. -/
lemma pack_after (pos : ∀ v, 0 < G.degree v) (A : Finset V) :
    24 * G.totalDominationNumber + 6 * (mass G (nb G A) + (safe G (nb G A)).card) +
        (∑ v ∈ (nb G (nb G A))ᶜ, score G v) + 3 * (∑ v ∈ nb G A, (G.degree v - 3)) ≤
      12 * Fintype.card V + 6 * deficit G 3 + 24 * A.card + 3 * excess G := by
  obtain ⟨D,sub,h⟩ := packing G (nb G (nb G A))ᶜ
  have dis : Disjoint (nb G A) (nb G D) := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    obtain ⟨w,hw,e⟩ := mem_nb.mp hd
    exact mem_compl.mp (sub hw) (mem_nb.mpr ⟨x,hx,e.symm⟩)
  have b := safe_bound pos (A ∪ D)
  rw [nb_union, mass_union G dis] at b
  have q := safe_join pos dis
  have c := card_le_card (self_safe G D)
  have a := card_union_le A D
  have f : (∑ v ∈ nb G A, (G.degree v - 3)) + (∑ v ∈ nb G D, (G.degree v - 3)) ≤
      excess G := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset (subset_univ _)
  unfold mass at *
  omega

/- ## Maximal initial choices

Restrict the choices to neighbors of vertices of degree at most two.
Maximize the saving in the transversal estimate and break ties by
maximizing the number of vertices already dominated.
-/

def cheap (G : SimpleGraph V) [DecidableRel G.Adj] :=
  nb G (univ.filter fun v => G.degree v ≤ 2)

def best (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  A ⊆ cheap G ∧ ∀ B : Finset V, B ⊆ cheap G →
    mass G (nb G B) + (safe G (nb G B)).card + 4 * A.card ≤
      mass G (nb G A) + (safe G (nb G A)).card + 4 * B.card ∧
    ((nb G A).card < (nb G B).card →
      mass G (nb G B) + (safe G (nb G B)).card + 4 * A.card <
        mass G (nb G A) + (safe G (nb G A)).card + 4 * B.card)

lemma exists_best (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ A, best G A := by
  classical
  let f (A : Finset V) : ℤ :=
    mass G (nb G A) + ((safe G (nb G A)).card : ℤ) - 4 * A.card
  let U := (cheap G).powerset
  obtain ⟨C,hc,mc⟩ := exists_max_image U f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let T := U.filter fun D => f D = f C
  obtain ⟨A,ha,hmax⟩ := exists_max_image T (fun D => (nb G D).card)
    ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩
  refine ⟨A,mem_powerset.mp (mem_filter.mp ha).1, fun B hb => ?_⟩
  have le := mc B (mem_powerset.mpr hb)
  have eq := (mem_filter.mp ha).2
  have aux (lt : (nb G A).card < (nb G B).card) : f B ≠ f C :=
    fun e => lt.not_ge (hmax B (mem_filter.mpr ⟨mem_powerset.mpr hb,e⟩))
  unfold f at *
  constructor
  · omega
  · intro lt
    have := aux lt
    omega

def rest (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :=
  G.neighborFinset x \ nb G A

lemma nb_insert (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :
    nb G (insert x A) = nb G A ∪ G.neighborFinset x := by
  unfold nb
  rw [biUnion_insert, union_comm]

lemma mem_rest : y ∈ rest G A x ↔ G.Adj x y ∧ y ∉ nb G A := by
  simp [rest]

lemma rest_out (h : y ∈ rest G A x) : x ∉ safe G (nb G A) := by
  obtain ⟨e,ny⟩ := mem_rest.mp h
  exact fun hx => ny (mem_safe.mp hx y e)

/-- Adding one point can remove at most two units of remaining demand.
If it would also free another point, it removes at most one. -/
lemma best.step (h : best G A) (hx : x ∈ cheap G) (hy : y ∈ rest G A x) :
    mass G (rest G A x) ≤ 2 ∧
    (∀ z, z ≠ x → (rest G A z).Nonempty → rest G A z ⊆ rest G A x →
      mass G (rest G A x) ≤ 1) := by
  let S := nb G A
  let T := nb G (insert x A)
  have st : S ⊂ T := by
    unfold S T
    rw [nb_insert]
    exact ⟨subset_union_left, fun sub => (mem_rest.mp hy).2
      (sub (mem_union_right _ ((G.mem_neighborFinset _ _).mpr (mem_rest.mp hy).1)))⟩
  have add := (h.2 (insert x A) (insert_subset hx h.1)).2 (card_lt_card st)
  have eq : mass G T = mass G S + mass G (rest G A x) := by
    unfold T S
    rw [nb_insert, mass_diff]; rfl
  have ca := card_insert_le x A
  have xi : x ∈ safe G T := self_safe G _ (mem_insert_self ..)
  have xn : x ∉ safe G S := rest_out hy
  have sub : insert x (safe G S) ⊆ safe G T := insert_subset xi (safe_mono st.1)
  have b := card_le_card sub
  rw [card_insert_of_notMem xn] at b
  change mass G T + (safe G T).card + _ < mass G S + (safe G S).card + _ at add
  refine ⟨by omega, fun z ne nz le => ?_⟩
  have zi : z ∈ safe G T := by
    apply mem_safe.mpr
    intro v e
    by_cases hv : v ∈ nb G A
    · exact st.1 hv
    exact mem_safe.mp xi v (mem_rest.mp (le (mem_rest.mpr ⟨e,hv⟩))).1
  obtain ⟨v,hv⟩ := nz
  have zn : z ∉ insert x (safe G S) :=
    fun hm => rest_out hv ((mem_insert.mp hm).resolve_left ne)
  have c := card_le_card (insert_subset zi sub)
  rw [card_insert_of_notMem zn, card_insert_of_notMem xn] at c
  omega

lemma best.two (h : best G A) (hx : x ∈ cheap G) : (rest G A x).card ≤ 2 := by
  by_cases hn : (rest G A x).Nonempty
  · obtain ⟨y,hy⟩ := hn
    exact le_trans (Nat.le_add_right ..) (h.step hx hy).1
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma best.low (h : best G A) (pos : ∀ v, 0 < G.degree v)
    (d : G.degree y ≤ 2) : y ∈ nb G A := by
  by_contra ny
  have aux (x : V) (e : G.Adj y x) :
      x ∈ cheap G ∧ rest G A x = {y} ∧ G.degree y = 2 := by
    have hx : x ∈ cheap G := mem_nb.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,d⟩,e.symm⟩
    have hy := mem_rest.mpr (show G.Adj x y ∧ y ∉ nb G A from ⟨e.symm,ny⟩)
    have w := (h.step hx hy).1
    have l : 3 - G.degree y ≤ ∑ v ∈ rest G A x, (3 - G.degree v) :=
      single_le_sum (f := fun v => 3 - G.degree v) (fun _ _ => Nat.zero_le _) hy
    have c := card_pos.mpr (show (rest G A x).Nonempty from ⟨y,hy⟩)
    unfold mass at w
    exact ⟨hx, (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by rw [card_singleton]; omega)).symm,
      by omega⟩
  obtain ⟨x,e⟩ := (G.degree_pos_iff_exists_adj y).mp (pos y)
  obtain ⟨hx,rx,dy⟩ := aux x e
  obtain ⟨z,hz,zx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (G.neighborFinset y).card by
      rw [card_singleton, card_neighborFinset_eq_degree, dy]; decide)
  obtain ⟨_,rz,_⟩ := aux z ((G.mem_neighborFinset _ _).mp hz)
  have b := (h.step hx (show y ∈ rest G A x by simp [rx])).2 z (by simpa using zx)
    (by simp [rz]) (by simp [rx,rz])
  simp [mass, rx, dy] at b

/-- The optimum over cheap centers can be attained by a choice covering
every vertex of degree at most two. The other demands have weight one. -/
lemma low_first (pos : ∀ v, 0 < G.degree v) :
    ∃ A ⊆ cheap G, (∀ v, G.degree v ≤ 2 → v ∈ nb G A) ∧
      (∀ x ∈ cheap G, (rest G A x).card ≤ 2) ∧
      4 * G.totalDominationNumber + (nb G A).card + (safe G (nb G A)).card ≤
        2 * Fintype.card V + 4 * A.card ∧
      (∀ B ⊆ cheap G, mass G (nb G B) + (safe G (nb G B)).card + 4 * A.card ≤
        mass G (nb G A) + (safe G (nb G A)).card + 4 * B.card) := by
  obtain ⟨A,h⟩ := exists_best G
  refine ⟨A,h.1,fun _ => h.low pos,fun _ hx => h.two hx,?_,fun B hb => (h.2 B hb).1⟩
  have eq : mass G (nb G A) = (nb G A).card + deficit G 3 := by
    unfold mass deficit
    congr 1
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    exact Nat.sub_eq_zero_of_le (by have := mt (h.low (y := v) pos) hv; omega)
  have b := safe_bound pos A
  rw [eq] at b
  omega

/- ## Charging vertices of degree one and two to useful centers

An end of a degree-two path with no leaf neighbor cannot save a unit
on its own. Transfer its charge to its unique high-degree neighbor.
-/

def loose (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (ends G).filter fun x => leafCount G x = 0

def adjacentEnds (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ loose G).card

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  if 3 ≤ G.degree x then near G x + adjacentEnds G x + 4 * leafCount G x
  else if G.degree x = 2 ∧ (near G x = 2 ∨ 0 < leafCount G x)
    then near G x + 5 * leafCount G x else 0

lemma adj_ends_le (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    adjacentEnds G x ≤ near G x := by
  refine card_le_card (inter_subset_inter_left ?_)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hv).1).2.1⟩

lemma high_at_end (pos : ∀ v, 0 < G.degree v) (hx : x ∈ loose G) :
    ∃ v, G.Adj x v ∧ 3 ≤ G.degree v := by
  obtain ⟨he,noLeaf⟩ := mem_filter.mp hx
  obtain ⟨dx,nx⟩ := (mem_filter.mp he).2
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset x ∩ twos G).card < (G.neighborFinset x).card by
      rw [card_neighborFinset_eq_degree]; change near G x < _; omega)
  have ne2 : G.degree v ≠ 2 :=
    fun e => out (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have ne1 : G.degree v ≠ 1 := by
    intro eq
    have c : 0 < leafCount G x := card_pos.mpr
      ⟨v,mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,eq⟩⟩⟩
    omega
  have := pos v
  exact ⟨v,(G.mem_neighborFinset _ _).mp hv,by omega⟩

lemma bill_total (hc : G.Connected) (hn : 2 < Fintype.card V) (pos : ∀ v, 0 < G.degree v) :
    2 * deficit G 3 ≤ ∑ v, bill G v := by
  have noPair (x v : V) (e : G.Adj x v) (dx : G.degree x = 1) (dv : G.degree v = 1) :
      False := by
    have eq : ({x,v} : Finset V) = univ := by
      refine closed hc (insert_nonempty ..) ?_
      intro y hy z ez
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl|rfl
      · rw [leaf_unique (mem_filter.mpr ⟨mem_univ _,dx⟩) ez e]; simp
      · rw [leaf_unique (mem_filter.mpr ⟨mem_univ _,dv⟩) ez e.symm]; simp
    have := congrArg card eq
    rw [card_pair e.ne, card_univ] at this
    omega
  let H := univ.filter fun x => 3 ≤ G.degree x
  have charge : (loose G).card ≤ ∑ v ∈ H, adjacentEnds G v := by
    unfold adjacentEnds
    rw [incidences]
    calc
      _ = ∑ _v ∈ loose G, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨w,e,d⟩ := high_at_end pos hv
        exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,
          mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩
  have point (x : V) : near G x + 4 * leafCount G x +
      (if G.degree x = 2 then leafCount G x else 0) +
      (if 3 ≤ G.degree x then adjacentEnds G x else 0) ≤
      bill G x + (if G.degree x = 1 then near G x else 0) +
        (if x ∈ loose G then 1 else 0) := by
    have le := (local_count G x).1
    have p := pos x
    have nl : G.degree x = 1 → leafCount G x = 0 := by
      intro d
      by_contra h
      obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact noPair x v ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1) d
        (mem_filter.mp (mem_inter.mp hv).2).2
    simp only [bill, loose, ends, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have ns : ∑ x, near G x = 2 * (twos G).card := by
    unfold near
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ twos G, 2 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp [mul_comm]
  have ls : ∑ x, leafCount G x = (leaves G univ).card := by
    unfold leafCount
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ leaves G univ, 1 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp
  have cross : ∑ v ∈ twos G, leafCount G v = ∑ v ∈ leaves G univ, near G v :=
    incidences ..
  have b := sum_le_sum (s := univ) fun v _ => point v
  have count : (∑ x, if x ∈ loose G then 1 else 0) = (loose G).card := by simp
  simp only [sum_add_distrib, ← mul_sum, ns, ls, count] at b
  simp only [← sum_filter] at b
  have d := (accounting pos).1
  unfold H twos leaves at *
  omega

/- A support of degree two next to a high-degree vertex is a special
case. Choosing that high-degree vertex makes the leaf dispensable. -/

def stems (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun x => G.degree x = 2 ∧ near G x = 0 ∧ leafCount G x = 1

def tips (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun x => G.degree x = 2 ∧ near G x = 1 ∧ leafCount G x = 1

def fingers (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ tips G).card

def arms (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ stems G).card

def load (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (bill G x - (if x ∈ stems G then 3 else 0) - (if x ∈ tips G then 2 else 0)) +
    (if 3 ≤ G.degree x then 3 * arms G x else 0) +
    (if G.degree x = 2 then 2 * fingers G x else 0)

lemma stem_high (pos : ∀ v, 0 < G.degree v) (hx : x ∈ stems G) :
    ∃ v, G.Adj x v ∧ 3 ≤ G.degree v := by
  obtain ⟨dx,nx,lx⟩ := (mem_filter.mp hx).2
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset x ∩ leaves G univ).card < (G.neighborFinset x).card by
      rw [card_neighborFinset_eq_degree]; change leafCount G x < _; omega)
  have ne1 : G.degree v ≠ 1 :=
    fun e => out (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have ne2 : G.degree v ≠ 2 := by
    intro eq
    have c : 0 < near G x := card_pos.mpr
      ⟨v,mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,eq⟩⟩⟩
    omega
  have := pos v
  exact ⟨v,(G.mem_neighborFinset _ _).mp hv,by omega⟩

lemma load_total (hc : G.Connected) (hn : 2 < Fintype.card V) (pos : ∀ v, 0 < G.degree v) :
    2 * deficit G 3 ≤ ∑ v, load G v := by
  let H := univ.filter fun x => 3 ≤ G.degree x
  have charge : (stems G).card ≤ ∑ v ∈ H, arms G v := by
    unfold arms
    rw [incidences]
    calc
      _ = ∑ _v ∈ stems G, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨w,e,d⟩ := stem_high pos hv
        exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,
          mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩
  have ch : (tips G).card ≤ ∑ v ∈ twos G, fingers G v := by
    unfold fingers
    rw [incidences]
    calc
      _ = ∑ _v ∈ tips G, 1 := by simp
      _ ≤ _ := sum_le_sum fun v hv => (mem_filter.mp hv).2.2.1.ge
  have aux (x : V) : bill G x + (if 3 ≤ G.degree x then 3 * arms G x else 0) +
      (if G.degree x = 2 then 2 * fingers G x else 0) ≤
      load G x + 3 * (if x ∈ stems G then 1 else 0) + 2 * (if x ∈ tips G then 1 else 0) := by
    unfold load
    split_ifs <;> omega
  have b := sum_le_sum (s := univ) fun v _ => aux v
  have c : (∑ x, if x ∈ stems G then 1 else 0) = (stems G).card := by simp
  have e : (∑ x, if x ∈ tips G then 1 else 0) = (tips G).card := by simp
  simp only [sum_add_distrib, ← mul_sum, c, e] at b
  simp only [← sum_filter, ← mul_sum] at b
  have := bill_total hc hn pos
  unfold H twos at *
  omega

lemma support_free (hx : 2 ≤ G.degree x) (T : Finset V)
    (sub : T ⊆ G.neighborFinset x) (leaf : ∀ v ∈ T, leafCount G v = 1) :
    T.card + 1 ≤ (safe G (G.neighborFinset x)).card := by
  have get (v : V) (hv : v ∈ T) : ∃ w, G.Adj v w ∧ w ∈ leaves G univ := by
    have d := leaf v hv
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < leafCount G v by omega)
    exact ⟨w,(G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1,(mem_inter.mp hw).2⟩
  have supply : T ⊆ nb G ((safe G (G.neighborFinset x)).erase x ∩ leaves G univ) := by
    intro v hv
    obtain ⟨w,e,hl⟩ := get v hv
    have ne : w ≠ x := by
      have := (mem_filter.mp hl).2
      rintro rfl
      omega
    have ok : w ∈ safe G (G.neighborFinset x) := by
      apply mem_safe.mpr
      intro z f
      rw [leaf_unique hl f e.symm]
      exact sub hv
    exact mem_nb.mpr ⟨w, mem_inter.mpr ⟨mem_erase.mpr ⟨ne,ok⟩,hl⟩, e⟩
  let W := (safe G (G.neighborFinset x)).erase x ∩ leaves G univ
  have b : (nb G W).card ≤ W.card := by
    unfold nb
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _v ∈ W, 1 := sum_le_sum fun v hv => by
        rw [card_neighborFinset_eq_degree, (mem_filter.mp (mem_inter.mp hv).2).2]
      _ = _ := by simp
  have c : T.card ≤ ((safe G (G.neighborFinset x)).erase x).card :=
    (card_le_card supply).trans (b.trans (card_le_card inter_subset_left))
  have xi : x ∈ safe G (G.neighborFinset x) :=
    mem_safe.mpr fun _ e => (G.mem_neighborFinset _ _).mpr e
  have := card_pos.mpr (show (safe G (G.neighborFinset x)).Nonempty from ⟨x,xi⟩)
  rw [card_erase_of_mem xi] at c
  omega

lemma load_local (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (hx : 0 < load G x) :
    3 * load G x + 24 ≤ 6 * (mass G (G.neighborFinset x) +
      (safe G (G.neighborFinset x)).card) := by
  obtain ⟨cnt,d⟩ := local_count G x
  have b : 0 < (safe G (G.neighborFinset x)).card := card_pos.mpr
    ⟨x, mem_safe.mpr fun _ e => (G.mem_neighborFinset _ _).mpr e⟩
  have c : arms G x + adjacentEnds G x ≤ near G x := by
    have dis : Disjoint (G.neighborFinset x ∩ stems G) (G.neighborFinset x ∩ loose G) := by
      apply Finset.disjoint_left.mpr
      intro v hs hl
      have := (mem_filter.mp (mem_inter.mp hs).2).2.2.2
      have := (mem_filter.mp (mem_inter.mp hl).2).2
      omega
    unfold arms adjacentEnds
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    refine union_subset (inter_subset_inter_left ?_) (inter_subset_inter_left ?_)
    · exact fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
    · exact fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hv).1).2.1⟩
  unfold mass
  rw [card_neighborFinset_eq_degree]
  by_cases high : 3 ≤ G.degree x
  · have q : arms G x + 1 ≤ (safe G (G.neighborFinset x)).card :=
      support_free (by omega) _ inter_subset_left fun _ hv =>
        (mem_filter.mp (mem_inter.mp hv).2).2.2.2
    simp only [load, bill, if_pos high, if_neg (show G.degree x ≠ 2 by omega)]
    omega
  have sl : 0 < leafCount G x → leafCount G x < G.degree x := by
    intro hl
    obtain ⟨w,hw⟩ := card_pos.mp hl
    have mx : x ∈ nb G (leaves G univ) := mem_nb.mpr
      ⟨w,(mem_inter.mp hw).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1⟩
    obtain ⟨v,hv,e⟩ := support_neighbor hc h mx
    rw [← card_neighborFinset_eq_degree]
    exact card_lt_card ⟨inter_subset_left,fun s => hv
      (mem_inter.mp (s ((G.mem_neighborFinset _ _).mpr e))).2⟩
  by_cases dx : G.degree x = 2
  · have q : fingers G x + 1 ≤ (safe G (G.neighborFinset x)).card :=
      support_free dx.ge _ inter_subset_left fun _ hv =>
        (mem_filter.mp (mem_inter.mp hv).2).2.2.2
    have k : 0 < fingers G x → 0 < near G x := by
      intro hp
      obtain ⟨v,hv⟩ := card_pos.mp hp
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hv).2).2.1⟩⟩⟩
    simp only [load,bill,stems,tips,mem_filter,mem_univ,true_and,dx,
      true_and,if_true] at hx ⊢
    split_ifs at * <;> omega
  · simp [load,bill,high,dx] at hx

/- ## A necessary condition for every subset of centers

Choose the smallest set of centers retaining a given deficit. A block of
centers can be combined with any choice whose neighborhood is disjoint.
-/

def clash (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  nb G (nb G A)

def shortfall (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (b : ℕ) :=
  ∀ A ⊆ S, 6 * (mass G (nb G A) + (safe G (nb G A)).card) + b ≤
    (∑ x ∈ S, load G x) + 24 * A.card

lemma initial (hc : G.Connected) (hn : 2 < Fintype.card V)
    (pos : ∀ v, 0 < G.degree v) {r : ℕ}
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    shortfall G (univ.filter fun x => 0 < load G x) (4 * excess G + 8 + 24 * r) := by
  intro A _
  have eq : (∑ x ∈ univ.filter (fun x => 0 < load G x), load G x) = ∑ x, load G x :=
    sum_subset (filter_subset ..) fun x hx hn =>
      Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨hx,hp⟩)
  have u := load_total hc hn pos
  have v := safe_bound pos A
  have w := (accounting pos).2
  omega

lemma clash_self (pos : ∀ v, 0 < G.degree v) : A ⊆ clash G A := by
  intro x hx
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj x).mp (pos x)
  exact mem_nb.mpr ⟨v,mem_nb.mpr ⟨x,hx,e.symm⟩,e⟩

lemma disjoint_of_avoid (h : B ⊆ S \ clash G A) :
    Disjoint (nb G A) (nb G B) := by
  apply Finset.disjoint_left.mpr
  intro v ha hb
  obtain ⟨w,hw,e⟩ := mem_nb.mp hb
  exact (mem_sdiff.mp (h hw)).2 (mem_nb.mpr ⟨v,ha,e.symm⟩)

lemma shortfall.remove {b : ℕ} (h : shortfall G S b) (pos : ∀ v, 0 < G.degree v)
    (ha : A ⊆ S)
    (ok : (∑ x ∈ S ∩ clash G A, load G x) + 24 * A.card ≤
      6 * (mass G (nb G A) + (safe G (nb G A)).card)) :
    shortfall G (S \ clash G A) b := by
  intro B hb
  have dis := disjoint_of_avoid hb
  have l := h (A ∪ B) (union_subset ha (hb.trans sdiff_subset))
  rw [nb_union, mass_union G dis] at l
  have c := card_union_le A B
  have v := safe_join pos dis
  have eq := sum_inter_add_sum_sdiff S (clash G A) (load G)
  omega

structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : ℕ) : Prop where
  nonempty : S.Nonempty
  active : ∀ x ∈ S, 0 < load G x
  gap : shortfall G S (4 * excess G + 8 + 24 * r)
  blocks : ∀ A ⊆ S, A.Nonempty →
    6 * (mass G (nb G A) + (safe G (nb G A)).card) <
      (∑ x ∈ S ∩ clash G A, load G x) + 24 * A.card

lemma find_core (hc : G.Connected) (hn : 2 < Fintype.card V) {r : ℕ}
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    ∃ S, Core G S r := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  let U := univ.filter fun x => 0 < load G x
  let T := U.powerset.filter fun S => shortfall G S (4 * excess G + 8 + 24 * r)
  have ut : U ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,initial hc hn pos gap⟩
  obtain ⟨S,hs,ms⟩ := exists_min_image T card ⟨U,ut⟩
  obtain ⟨su,h⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp su
  refine ⟨S,?_,fun x hx => (mem_filter.mp (sub hx)).2,h,?_⟩
  · by_contra! he
    have q := h ∅ (empty_subset _)
    rw [he, sum_empty, card_empty] at q
    omega
  · intro A ha hn'
    by_contra! ok
    have h' := h.remove pos ha ok
    have a := ms _ (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans sub),h'⟩)
    obtain ⟨x,hx⟩ := hn'
    exact a.not_gt (card_lt_card ⟨sdiff_subset, fun s =>
      (mem_sdiff.mp (s (ha hx))).2 (clash_self pos hx)⟩)

variable {r : ℕ}

lemma nb_single (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    nb G {x} = G.neighborFinset x := by simp [nb]

lemma clash_pair {v : V} : v ∈ clash G {x} ↔ ∃ w, G.Adj v w ∧ G.Adj x w := by
  rw [clash, nb_single, mem_nb]
  simp [hits, and_comm]

lemma clash_symm {v : V} : v ∈ clash G {x} ↔ x ∈ clash G {v} := by
  simp only [clash_pair, and_comm]

lemma Core.weighted (hc : G.Connected) (h : 2 < G.totalDominationNumber) (c : Core G S r)
    (hx : x ∈ S) : 3 * load G x < ∑ v ∈ S ∩ clash G {x}, load G v := by
  have l := c.blocks {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [nb_single,card_singleton] at l
  have := load_local hc h (c.active x hx)
  omega

lemma Core.peak (hc : G.Connected) (h : 2 < G.totalDominationNumber) (c : Core G S r) :
    ∃ x ∈ S, (∀ y ∈ S, load G y ≤ load G x) ∧ 4 ≤ (S ∩ clash G {x}).card := by
  obtain ⟨x,hx,mx⟩ := exists_max_image S (load G) c.nonempty
  refine ⟨x,hx,mx,?_⟩
  by_contra! lt
  apply (c.weighted hc h hx).not_ge
  calc
    _ ≤ ∑ _v ∈ S ∩ clash G {x}, load G x :=
      sum_le_sum fun v hv => mx v (mem_inter.mp hv).1
    _ = (S ∩ clash G {x}).card * load G x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma Core.average (hc : G.Connected) (h : 2 < G.totalDominationNumber) (c : Core G S r) :
    S.card + 3 * (∑ x ∈ S, load G x) ≤
      ∑ x ∈ S, (S ∩ clash G {x}).card * load G x := by
  have l := sum_le_sum fun x hx =>
    (show 1 + 3 * load G x ≤ ∑ v ∈ S ∩ clash G {x}, load G v by
      have := c.weighted hc h hx
      omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum] at l
  refine l.trans_eq ?_
  have eq (x : V) :
      (∑ v ∈ S ∩ clash G {x}, load G v) =
      ∑ v ∈ S, if x ∈ clash G {v} then load G v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp [clash_symm (G := G) (v := v) (x := x)]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 2

def separate (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ clash G {x}

lemma separated_saving (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v)
    (act : ∀ x ∈ A, 0 < load G x) (sep : separate G A) :
    3 * (∑ v ∈ A, load G v) + 24 * A.card ≤
      6 * (mass G (nb G A) + (safe G (nb G A)).card) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have s : A ⊆ insert x A := subset_insert ..
    have a := ih (fun y hy => act y (s hy)) (fun y hy z hz => sep y (s hy) z (s hz))
    have b := load_local hc h (act x (mem_insert_self ..))
    have dis : Disjoint (nb G A) (G.neighborFinset x) := by
      apply Finset.disjoint_left.mpr
      intro w hw wx
      obtain ⟨y,hy,wy⟩ := mem_nb.mp hw
      exact sep x (mem_insert_self ..) y (s hy) (by rintro rfl; contradiction)
        (clash_pair.mpr ⟨w,wy.symm,(G.mem_neighborFinset _ _).mp wx⟩)
    have d := safe_join pos dis
    rw [nb_insert, mass_union G dis, sum_insert hx, card_insert_of_notMem hx]
    omega

lemma Core.independent (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v) (c : Core G S r) (ha : A ⊆ S) (sep : separate G A) :
    3 * (∑ v ∈ A, load G v) + (4 * excess G + 8 + 24 * r) ≤ ∑ v ∈ S, load G v := by
  have := separated_saving hc h pos (fun v hv => c.active v (ha hv)) sep
  have := c.gap A ha
  omega

lemma Core.three (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v) (c : Core G S r)
    (color : V → Fin 3) (T : Finset V)
    (proper : ∀ x ∈ S, x ∉ T → ∀ y ∈ S, y ∉ T → x ≠ y → y ∈ clash G {x} →
      color x ≠ color y) :
    4 * excess G + 8 + 24 * r ≤ ∑ x ∈ S ∩ T, load G x := by
  let F (i : Fin 3) := (S \ T).filter fun x => color x = i
  have step (i : Fin 3) :
      3 * (∑ v ∈ F i, load G v) + (4 * excess G + 8 + 24 * r) ≤ ∑ v ∈ S, load G v := by
    apply c.independent hc h pos ((filter_subset ..).trans sdiff_subset)
    intro x hx y hy ne meet
    obtain ⟨xs,xt⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    obtain ⟨ys,yt⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    exact proper x xs xt y ys yt ne meet
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have j := sum_le_sum (s := univ) fun i _ => step i
  have eq : (∑ i, ∑ v ∈ F i, load G v) = ∑ v ∈ S \ T, load G v := by
    unfold F
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [sum_add_distrib, ← mul_sum, eq, sum_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at j
  have q := sum_inter_add_sum_sdiff S T (load G)
  omega

/- ## Disjoint pairs of degree-two neighbors -/

def middle (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (twos G).filter fun x => G.neighborFinset x ⊆ twos G

def runs (G : SimpleGraph V) [DecidableRel G.Adj] :=
  middle G ∪ nb G (middle G)

lemma mid_degree (hx : x ∈ middle G) : G.degree x = 2 :=
  (mem_filter.mp (mem_filter.mp hx).1).2

lemma mid_neighbors (hx : x ∈ middle G) (e : G.Adj x y) : y ∈ twos G :=
  (mem_filter.mp hx).2 ((G.mem_neighborFinset _ _).mpr e)

lemma runs_sub (G : SimpleGraph V) [DecidableRel G.Adj] : runs G ⊆ twos G := by
  refine union_subset (filter_subset ..) ?_
  intro v hv
  obtain ⟨w,hw,e⟩ := mem_nb.mp hv
  exact mid_neighbors hw e.symm

def mates (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter fun y => x ≠ y ∧ ∃ w ∈ middle G, G.Adj w x ∧ G.Adj w y

lemma mem_mates : y ∈ mates G S x ↔ y ∈ S ∧ x ≠ y ∧ ∃ w ∈ middle G,
    G.Adj w x ∧ G.Adj w y := by simp [mates]

lemma mates_symm (hx : x ∈ S) (hy : y ∈ mates G S x) : x ∈ mates G S y := by
  obtain ⟨_,ne,w,hw,e,f⟩ := mem_mates.mp hy
  exact mem_mates.mpr ⟨hx,ne.symm,w,hw,f,e⟩

lemma pair_neighbors {w : V} (hm : w ∈ middle G)
    (e : G.Adj w x) (f : G.Adj w y) (ne : x ≠ y) :
    G.neighborFinset w = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,e,f]
  rw [card_neighborFinset_eq_degree,mid_degree hm,card_pair ne]

lemma mates_card (hx : x ∈ twos G) (S : Finset V) :
    (mates G S x).card ≤ 2 := by
  classical
  have get (y : V) (hy : y ∈ mates G S x) :
      ∃ w, w ∈ G.neighborFinset x ∧ G.neighborFinset w = {x,y} := by
    obtain ⟨_,ne,w,hw,e,f⟩ := mem_mates.mp hy
    exact ⟨w,(G.mem_neighborFinset _ _).mpr e.symm,pair_neighbors hw e f ne⟩
  choose! f hsub heq using get
  rw [← (mem_filter.mp hx).2, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (fun v hv => hsub v hv) ?_
  intro y hy z hz eq
  have h : y ∈ G.neighborFinset (f z) := by rw [← eq, heq y hy]; simp
  rw [heq z hz] at h
  exact mem_singleton.mp ((mem_insert.mp h).resolve_left (mem_mates.mp hy).2.1.symm)

def paired (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  S.filter fun v => (mates G S v).Nonempty

lemma paired_sub : paired G S ⊆ nb G (middle G) := by
  intro x hx
  obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
  obtain ⟨_,_,w,hw,e,_⟩ := mem_mates.mp hy
  exact mem_nb.mpr ⟨w,hw,e.symm⟩

lemma paired_all (G : SimpleGraph V) [DecidableRel G.Adj] :
    paired G (twos G) = nb G (middle G) := by
  apply Subset.antisymm paired_sub
  intro x hx
  obtain ⟨v,hv,e⟩ := mem_nb.mp hx
  obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (G.neighborFinset v).card by
      rw [card_singleton,card_neighborFinset_eq_degree,mid_degree hv]; decide)
  have f := (G.mem_neighborFinset _ _).mp hy
  refine mem_filter.mpr ⟨mid_neighbors hv e.symm,y,mem_mates.mpr
    ⟨mid_neighbors hv f,?_,v,hv,e.symm,f⟩⟩
  exact (show y ≠ x by simpa using ne).symm

def lone (G : SimpleGraph V) [DecidableRel G.Adj] :=
  middle G \ nb G (middle G)

lemma lone_pair (hw : x ∈ lone G) (e : G.Adj x y) {v : V}
    (hv : v ∈ middle G) (f : G.Adj v y) : v = x := by
  obtain ⟨hx,out⟩ := mem_sdiff.mp hw
  by_contra ne
  have hy := mid_neighbors hx e
  have eq : G.neighborFinset y = {v,x} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,f.symm,e.symm]) ?_
    rw [card_neighborFinset_eq_degree,(mem_filter.mp hy).2,card_pair ne]
  have hm : y ∈ middle G := mem_filter.mpr ⟨hy,by
    rw [eq]
    simp [insert_subset_iff,(mem_filter.mp hv).1,(mem_filter.mp hx).1]⟩
  exact out (mem_nb.mpr ⟨y,hm,e⟩)

lemma lone_clear (hl : x ∈ lone G) :
    paired G S ⊆ G.neighborFinset x ∪ paired G (S \ G.neighborFinset x) := by
  intro v hv
  by_cases vc : v ∈ G.neighborFinset x
  · exact mem_union_left _ vc
  obtain ⟨vs,w,hw⟩ := mem_filter.mp hv
  obtain ⟨ws,ne,z,hz,e,f⟩ := mem_mates.mp hw
  have off : w ∉ G.neighborFinset x := by
    intro m
    have := lone_pair hl ((G.mem_neighborFinset _ _).mp m) hz f
    subst z
    exact vc ((G.mem_neighborFinset _ _).mpr e)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vs,vc⟩,w,mem_mates.mpr
    ⟨mem_sdiff.mpr ⟨ws,off⟩,ne,z,hz,e,f⟩⟩)

lemma clear_pair (hS : S ⊆ twos G) (hx : x ∈ S) (hy : y ∈ mates G S x)
    (minx : ∀ z ∈ paired G S, (mates G S x).card ≤ (mates G S z).card) :
    (paired G S).card ≤ (paired G (S \ {x,y})).card + 3 := by
  let T := S \ {x,y}
  let L := (paired G S \ {x,y}) \ paired G T
  have xy := (mem_mates.mp hy).2.1
  have ys := (mem_mates.mp hy).1
  have prop (z : V) (hz : z ∈ L) :
      z ∈ paired G S ∧ z ≠ x ∧ z ≠ y ∧ mates G S z ⊆ {x,y} := by
    simp only [L,mem_sdiff,mem_insert,mem_singleton,not_or] at hz
    obtain ⟨⟨h,ne⟩,out⟩ := hz
    refine ⟨h,ne.1,ne.2,fun w hw => ?_⟩
    by_contra n
    apply out
    obtain ⟨ws,p⟩ := mem_mates.mp hw
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp h).1,by simp [ne.1,ne.2]⟩,
      w,mem_mates.mpr ⟨mem_sdiff.mpr ⟨ws,n⟩,p⟩⟩
  have oney : (mates G S y \ {x}).card ≤ 1 := by
    rw [sdiff_singleton_eq_erase,card_erase_of_mem (mates_symm hx hy)]
    have := mates_card (hS ys) S
    omega
  have l : L.card ≤ 1 := by
    by_cases hit : ∀ z ∈ L, y ∈ mates G S z
    · refine (card_le_card ?_).trans oney
      intro z hz
      obtain ⟨h,ne,_⟩ := prop z hz
      exact mem_sdiff.mpr ⟨mates_symm (mem_filter.mp h).1 (hit z hz),by simpa using ne⟩
    push Not at hit
    obtain ⟨z,hz,n⟩ := hit
    obtain ⟨h,_,_,sub⟩ := prop z hz
    have u : mates G S z ⊆ {x} := by
      intro v hv
      rcases mem_insert.mp (sub hv) with rfl|eq
      · simp
      obtain rfl := mem_singleton.mp eq
      contradiction
    have le := (minx z h).trans (card_le_card u)
    rw [card_singleton] at le
    refine (card_le_card ?_).trans oney
    intro v hv
    obtain ⟨q,nx,ny,s⟩ := prop v hv
    obtain ⟨w,hw⟩ := (mem_filter.mp q).2
    have vw := mates_symm (mem_filter.mp q).1 hw
    rcases mem_insert.mp (s hw) with rfl|e
    · exact (ny (card_le_one.mp le _ vw _ hy)).elim
    obtain rfl := mem_singleton.mp e
    exact mem_sdiff.mpr ⟨vw,by simpa using nx⟩
  have a := card_le_card_sdiff_add_card (s := paired G S) (t := {x,y})
  rw [card_pair xy] at a
  have b := card_le_card_sdiff_add_card (s := paired G S \ {x,y}) (t := paired G T)
  unfold L T at *
  omega

lemma match_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : S ⊆ twos G) :
    ∃ A : Finset V, nb G A ⊆ S ∧ A ⊆ middle G ∧ (paired G S).card + 9 * A.card ≤ 6 * (nb G A).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases sn : (paired G S).Nonempty
  · obtain ⟨x,hx,mx⟩ := exists_min_image _ (fun x => (mates G S x).card) sn
    obtain ⟨xs,y,hy⟩ := mem_filter.mp hx
    obtain ⟨ys,xy,w,hw,ex,ey⟩ := mem_mates.mp hy
    have low := clear_pair hS xs hy mx
    have sub : S \ {x,y} ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h xs)).2 (mem_insert_self ..)⟩
    obtain ⟨A,ha,hm,b⟩ := ih _ sub (sub.1.trans hS)
    have dis : Disjoint (nb G A) {x,y} := Finset.disjoint_left.mpr
      fun _ h => (mem_sdiff.mp (ha h)).2
    refine ⟨insert w A, ?_,insert_subset hw hm, ?_⟩
    · rw [nb_insert,pair_neighbors hw ex ey xy]
      exact union_subset (ha.trans sub.1) (by simp [insert_subset_iff,xs,ys])
    rw [nb_insert,pair_neighbors hw ex ey xy,card_union_of_disjoint dis,card_pair xy]
    have := card_insert_le w A
    omega
  · exact ⟨∅,by simp [nb],empty_subset _, by simp [not_nonempty_iff_eq_empty.mp sn]⟩

lemma match_lone (G : SimpleGraph V) [DecidableRel G.Adj] (S L : Finset V)
    (hS : S ⊆ twos G) (hL : L ⊆ lone G) (incl : nb G L ⊆ S) :
    ∃ A : Finset V, nb G A ⊆ S ∧ A ⊆ middle G ∧
      (paired G S).card + L.card + 9 * A.card ≤ 6 * (nb G A).card := by
  induction L using Finset.induction_on generalizing S with
  | empty => simpa using match_pairs G S hS
  | @insert x L hx ih =>
    have xl := hL (mem_insert_self ..)
    have xm := (mem_sdiff.mp xl).1
    have d : (G.neighborFinset x).card = 2 := by
      rw [card_neighborFinset_eq_degree,mid_degree xm]
    rw [nb_insert] at incl
    have sub : nb G L ⊆ S \ G.neighborFinset x := by
      intro v hv
      refine mem_sdiff.mpr ⟨incl (mem_union_left _ hv),fun m => ?_⟩
      obtain ⟨z,hz,e⟩ := mem_nb.mp hv
      have eq := lone_pair xl ((G.mem_neighborFinset _ _).mp m)
        (mem_sdiff.mp (hL (mem_insert_of_mem hz))).1 e.symm
      exact hx (eq ▸ hz)
    obtain ⟨A,ha,hm,b⟩ := ih _ (sdiff_subset.trans hS) ((subset_insert ..).trans hL) sub
    have c := (card_le_card (lone_clear (S := S) xl)).trans (card_union_le ..)
    have dis : Disjoint (nb G A) (G.neighborFinset x) :=
      Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (ha h)).2
    refine ⟨insert x A,?_,insert_subset xm hm,?_⟩
    · rw [nb_insert]
      exact union_subset (ha.trans sdiff_subset) (subset_union_right.trans incl)
    rw [nb_insert,card_union_of_disjoint dis,card_insert_of_notMem hx]
    have := card_insert_le x A
    omega

lemma run_packing (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, nb G A ⊆ runs G ∧ A ⊆ middle G ∧ (runs G).card + 9 * A.card ≤ 6 * (nb G A).card := by
  have sub : nb G (lone G) ⊆ runs G :=
    (nb_mono (show lone G ⊆ middle G from sdiff_subset)).trans subset_union_right
  obtain ⟨A,ha,hm,b⟩ := match_lone G _ _ (runs_sub G) Subset.rfl sub
  have eq : paired G (runs G) = nb G (middle G) := by
    refine Subset.antisymm paired_sub ?_
    intro x hx
    obtain ⟨w,hw,e⟩ := mem_nb.mp hx
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (G.neighborFinset w).card by
        rw [card_singleton,card_neighborFinset_eq_degree,mid_degree hw]; decide)
    have f := (G.mem_neighborFinset _ _).mp hy
    refine mem_filter.mpr ⟨mem_union_right _ hx,y,mem_mates.mpr
      ⟨mem_union_right _ (mem_nb.mpr ⟨w,hw,f.symm⟩),?_,w,hw,e.symm,f⟩⟩
    exact (show y ≠ x by simpa using ne).symm
  rw [eq,add_comm _ (lone G).card] at b
  unfold lone at b
  rw [card_sdiff_add_card] at b
  exact ⟨A,ha,hm,b⟩

lemma run_mass (h : S ⊆ runs G) : mass G S = 2 * S.card := by
  have eq : (∑ v ∈ S, (3 - G.degree v)) = ∑ _v ∈ S, 1 := by
    refine sum_congr rfl fun v hv => ?_
    rw [(mem_filter.mp (runs_sub G (h hv))).2]
  unfold mass
  rw [eq]
  simp
  omega

/-- Pick centers for the long runs first. They never interfere with
a choice whose neighbors all lie outside those runs. -/
lemma run_bound (pos : ∀ v, 0 < G.degree v) (B : Finset V)
    (off : Disjoint (runs G) (nb G B)) :
    12 * G.totalDominationNumber + (runs G).card +
      3 * (mass G (nb G B) + (safe G (nb G B)).card) ≤
    6 * Fintype.card V + 3 * deficit G 3 + 12 * B.card := by
  obtain ⟨A,ha,_,b⟩ := run_packing G
  have dis := off.mono_left ha
  have e := safe_bound pos (A ∪ B)
  rw [nb_union, mass_union G dis, run_mass ha] at e
  have := safe_join pos dis
  have := card_le_card (self_safe G A)
  have := card_union_le A B
  omega

def short (G : SimpleGraph V) [DecidableRel G.Adj] := twos G \ runs G

lemma short_gap (pos : ∀ v, 0 < G.degree v)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber)
    (B : Finset V) (off : Disjoint (runs G) (nb G B)) :
    4 + 12 * r + 2 * excess G + 3 * (mass G (nb G B) + (safe G (nb G B)).card) ≤
      (short G).card + 2 * (leaves G univ).card + 12 * B.card := by
  have a := run_bound pos B off
  obtain ⟨b,c⟩ := accounting pos
  have e : (short G).card + (runs G).card = (twos G).card :=
    card_sdiff_add_card_eq_card (runs_sub G)
  omega

lemma short_count (pos : ∀ v, 0 < G.degree v)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    4 + 12 * r + 2 * excess G ≤ (short G).card + 2 * (leaves G univ).card := by
  have := short_gap pos gap ∅ (by simp [nb])
  rw [card_empty] at this
  omega

lemma short_structure (hx : x ∈ short G) (e : G.Adj x y) (dy : G.degree y = 2) :
    y ∈ short G ∧ ∀ z, G.Adj x z → G.degree z = 2 → z = y := by
  obtain ⟨hx,out⟩ := mem_sdiff.mp hx
  have ym : y ∉ middle G :=
    fun h => out (mem_union_right _ (mem_nb.mpr ⟨y,h,e⟩))
  have xm : x ∉ middle G := fun h => out (mem_union_left _ h)
  have uniq {v w : V} (hv : v ∈ twos G) (hm : v ∉ middle G)
      (f : G.Adj v w) (dw : G.degree w = 2) :
      ∀ z, G.Adj v z → G.degree z = 2 → z = w := by
    intro z g dz
    by_contra ne
    have eq : G.neighborFinset v = {z,w} := by
      symm
      refine eq_of_subset_of_card_le (by simp [insert_subset_iff,f,g]) ?_
      rw [card_neighborFinset_eq_degree,(mem_filter.mp hv).2,card_pair ne]
    exact hm (mem_filter.mpr ⟨hv,by rw [eq]; simp [insert_subset_iff,twos,dz,dw]⟩)
  have hy : y ∈ twos G := mem_filter.mpr ⟨mem_univ _,dy⟩
  refine ⟨mem_sdiff.mpr ⟨hy,fun h => ?_⟩,uniq hx xm e dy⟩
  obtain ⟨z,hz,f⟩ := mem_nb.mp ((mem_union.mp h).resolve_left ym)
  exact xm ((uniq hy ym e.symm (mem_filter.mp hx).2 z f (mid_degree hz)) ▸ hz)



/- ## Combining the two packings

Discard any middle whose pair touches a demand already met by B.
Even if some pairs overlap, the lost saving is at most the number
of previously met demands in the runs.
-/

lemma trim_runs (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ∃ A : Finset V, nb G A ⊆ runs G ∧ Disjoint (nb G A) (nb G B) ∧
      (runs G).card + 9 * A.card ≤
        6 * (nb G A).card + 3 * (nb G B ∩ runs G).card := by
  obtain ⟨P,ps,pm,le⟩ := run_packing G
  let A := P \ clash G B
  let T := P \ A
  let U := nb G B ∩ runs G
  have ap : A ⊆ P := sdiff_subset
  have sub : nb G P ⊆ nb G A ∪ (nb G T \ U) ∪ U := by
    intro v hv
    obtain ⟨w,hw,e⟩ := mem_nb.mp hv
    by_cases vu : v ∈ U
    · exact mem_union_right _ vu
    apply mem_union_left
    by_cases wa : w ∈ A
    · exact mem_union_left _ (mem_nb.mpr ⟨w,wa,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_nb.mpr ⟨w,mem_sdiff.mpr ⟨hw,wa⟩,e⟩,vu⟩)
  have sub' : nb G T \ U ⊆ T.biUnion (fun x => G.neighborFinset x \ U) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    obtain ⟨x,hx,e⟩ := mem_nb.mp a
    exact mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,b⟩⟩
  have bd : (nb G T \ U).card ≤ T.card := by
    calc
      _ ≤ _ := (card_le_card sub').trans card_biUnion_le
      _ ≤ ∑ _x ∈ T, 1 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨p,n⟩ := mem_sdiff.mp hx
        have m : x ∈ clash G B := by
          by_contra out
          exact n (mem_sdiff.mpr ⟨p,out⟩)
        obtain ⟨v,hv,e⟩ := mem_nb.mp m
        have d := card_sdiff_add_card_inter (G.neighborFinset x) U
        have l : 0 < (G.neighborFinset x ∩ U).card := card_pos.mpr
          ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,
            mem_inter.mpr ⟨hv,ps (mem_nb.mpr ⟨x,p,e.symm⟩)⟩⟩⟩
        rw [card_neighborFinset_eq_degree,mid_degree (pm p)] at d
        omega
      _ = _ := by simp
  have one := (card_le_card sub).trans (card_union_le ..)
  have two := card_union_le (nb G A) (nb G T \ U)
  have three : T.card + A.card = P.card := card_sdiff_add_card_eq_card ap
  have four : (nb G P).card ≤ (nb G A).card + 2 * T.card := by
    have eq : P = A ∪ T := by unfold T; ext; grind
    rw [eq,nb_union]
    refine (card_union_le ..).trans (Nat.add_le_add (le_refl _) ?_)
    unfold nb
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ T, 2 := sum_le_sum fun x hx => by
        rw [card_neighborFinset_eq_degree,mid_degree (pm (mem_sdiff.mp hx).1)]
      _ = _ := by simp [mul_comm]
  refine ⟨A,(nb_mono ap).trans ps,disjoint_of_avoid (show A ⊆ P \ clash G B from
    Subset.rfl) |>.symm,?_⟩
  unfold U at *
  omega

lemma combined (pos : ∀ v, 0 < G.degree v) (B : Finset V) :
    12 * G.totalDominationNumber + (runs G).card + 3 * mass G (nb G B) ≤
      6 * Fintype.card V + 3 * deficit G 3 + 9 * B.card +
        3 * (nb G B ∩ runs G).card := by
  obtain ⟨A,ha,dis,b⟩ := trim_runs G B
  have e := safe_bound pos (A ∪ B)
  rw [nb_union, mass_union G dis, run_mass ha] at e
  have := safe_join pos dis
  have := card_le_card (self_safe G A)
  have := card_le_card (self_safe G B)
  have := card_union_le A B
  omega


/- ## First cover the short components, then retain the untouched pairs -/

def partners (G : SimpleGraph V) [DecidableRel G.Adj] :=
  short G ∩ ends G

def closeShort (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x ∩ short G).card

lemma split_near (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    near G x = closeShort G x + (G.neighborFinset x ∩ runs G).card := by
  have sub : G.neighborFinset x ∩ runs G ⊆ G.neighborFinset x ∩ twos G :=
    inter_subset_inter_left (runs_sub G)
  have eq : G.neighborFinset x ∩ short G =
      (G.neighborFinset x ∩ twos G) \ (G.neighborFinset x ∩ runs G) := by
    ext
    simp only [short,mem_inter,mem_sdiff]
    tauto
  unfold near closeShort
  rw [eq,card_sdiff_add_card_eq_card sub]

lemma short_incidence (hx : G.degree x = 2) (hk : 0 < closeShort G x) :
    x ∈ partners G ∧ closeShort G x = 1 := by
  obtain ⟨y,hy⟩ := card_pos.mp hk
  obtain ⟨e,yh⟩ := mem_inter.mp hy
  have f := (G.mem_neighborFinset _ _).mp e
  have dy := (mem_filter.mp (mem_sdiff.mp yh).1).2
  have xh := (short_structure yh f.symm hx).1
  have only := (short_structure xh f dy).2
  have one : near G x = 1 := by
    apply card_eq_one.mpr
    refine ⟨y,Subset.antisymm ?_ (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨e,(mem_sdiff.mp yh).1⟩))⟩
    exact fun z hz => mem_singleton.mpr (only z
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1) (mem_filter.mp (mem_inter.mp hz).2).2)
  have := split_near G x
  exact ⟨mem_inter.mpr ⟨xh,mem_filter.mpr ⟨mem_univ _,hx,one⟩⟩,by omega⟩

def credit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  if 3 ≤ G.degree x then min 3 (closeShort G x + 2 * leafCount G x)
  else if G.degree x = 2 ∧ 0 < leafCount G x then min 3 (closeShort G x + 2 * leafCount G x)
  else 0

lemma credit_total (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v) :
    2 * (short G).card + (leaves G univ).card ≤
      (∑ x, credit G x) + excess G + (partners G).card := by
  have point (x : V) : closeShort G x + leafCount G x +
      (if x ∈ short G then leafCount G x else 0) ≤
      credit G x + (G.degree x - 3) + (if x ∈ partners G then 1 else 0) +
      (if G.degree x = 1 then closeShort G x else 0) := by
    have le := (local_count G x).1
    have eq := split_near G x
    have p := pos x
    have two : x ∈ short G → G.degree x = 2 :=
      fun m => (mem_filter.mp (mem_sdiff.mp m).1).2
    have one := short_incidence (G := G) (x := x)
    have lt : leafCount G x < G.degree x := by
      by_cases hx : x ∈ nb G (leaves G univ)
      · obtain ⟨y,hy,e⟩ := support_neighbor hc h hx
        rw [← card_neighborFinset_eq_degree]
        refine card_lt_card ⟨inter_subset_left, fun s => hy ?_⟩
        exact (mem_inter.mp (s ((G.mem_neighborFinset _ _).mpr e))).2
      have empty : G.neighborFinset x ∩ leaves G univ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hx (mem_nb.mpr ⟨v,(mem_inter.mp hv).2,
          (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩)
      simpa [leafCount, empty] using p
    unfold credit
    by_cases high : 3 ≤ G.degree x
    · have out : x ∉ short G := fun m => by have := two m; omega
      rw [if_neg out,if_pos high]
      omega
    by_cases d : G.degree x = 2 ∧ 0 < closeShort G x
    · obtain ⟨mem,q⟩ := one d.1 d.2
      split_ifs <;> omega
    split_ifs <;> omega
  have ns : ∑ x, closeShort G x = 2 * (short G).card := by
    unfold closeShort
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ short G, 2 := sum_congr rfl fun _ hv =>
        (mem_filter.mp (mem_sdiff.mp hv).1).2
      _ = _ := by simp [mul_comm]
  have ls : ∑ x, leafCount G x = (leaves G univ).card := by
    unfold leafCount
    rw [incidences]
    simp only [inter_univ, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _v ∈ leaves G univ, 1 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp
  have cross : ∑ v ∈ short G, leafCount G v = ∑ v ∈ leaves G univ, closeShort G v :=
    incidences ..
  have b := sum_le_sum (s := univ) fun v _ => point v
  simp only [sum_add_distrib, ns, ls, ← sum_filter, sum_const, smul_eq_mul, mul_one] at b
  simp only [filter_mem_eq_inter, univ_inter] at b
  unfold excess leaves at *
  omega

lemma credit_cost (h : 0 < credit G x) :
    (insert x (nb G (G.neighborFinset x))).card * credit G x + 18 +
      6 * (G.neighborFinset x ∩ runs G).card ≤
      6 * G.degree x + 6 * (∑ v ∈ G.neighborFinset x, (3 - G.degree v)) +
        3 * (∑ v ∈ G.neighborFinset x, (G.degree v - 3)) := by
  have a := conflict_size G x
  obtain ⟨b,c⟩ := local_count G x
  have d := split_near G x
  have bound : credit G x ≤ 3 := by unfold credit; split_ifs <;> omega
  interval_cases e : credit G x <;> unfold credit at e <;> split_ifs at e <;> omega

lemma short_packing (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ A : Finset V, A ⊆ S ∧
      (∑ v ∈ S, credit G v) + 18 * A.card + 6 * (nb G A ∩ runs G).card ≤
        6 * (nb G A).card + 6 * (∑ v ∈ nb G A, (3 - G.degree v)) +
          3 * (∑ v ∈ nb G A, (G.degree v - 3)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases sn : S.Nonempty
  · obtain ⟨x,hx,mx⟩ := exists_max_image S (credit G) sn
    by_cases pos : 0 < credit G x
    · let N := G.neighborFinset x
      let C := insert x (nb G N)
      let T := S \ C
      have xc : x ∈ C := mem_insert_self ..
      have sub : T ⊂ S :=
        ⟨sdiff_subset, fun s => (mem_sdiff.mp (s hx)).2 xc⟩
      obtain ⟨A, ha, bound⟩ := ih T sub
      have dis : Disjoint N (nb G A) := by
        refine Finset.disjoint_left.mpr ?_
        intro v hv hn
        obtain ⟨w,hw,e⟩ := mem_nb.mp hn
        exact (mem_sdiff.mp (ha hw)).2 (mem_insert_of_mem (mem_nb.mpr ⟨v,hv,e.symm⟩))
      have loss : (∑ v ∈ S \ T, credit G v) ≤ C.card * credit G x := by
        have s : S \ T ⊆ C := by
          intro v hv
          by_contra hn
          exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,hn⟩)
        calc
          _ ≤ ∑ _v ∈ S \ T, credit G x := sum_le_sum fun v hv =>
            mx v (mem_sdiff.mp hv).1
          _ = _ := sum_const _
          _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card s)
      have total := sum_sdiff sub.1 (f := credit G)
      have cost := credit_cost pos
      have eq : nb G (insert x A) = N ∪ nb G A := biUnion_insert
      refine ⟨insert x A, insert_subset hx (ha.trans sub.1), ?_⟩
      rw [eq, card_union_of_disjoint dis, sum_union dis, sum_union dis]
      have split : ((N ∪ nb G A) ∩ runs G).card ≤ (N ∩ runs G).card + (nb G A ∩ runs G).card := by
        rw [union_inter_distrib_right]
        exact card_union_le ..
      have ca := card_insert_le x A
      unfold C N at *
      rw [card_neighborFinset_eq_degree]
      omega
    · have zero : (∑ v ∈ S, credit G v) = 0 :=
        sum_eq_zero fun v hv => by have := mx v hv; omega
      exact ⟨∅, empty_subset _, by rw [zero]; simp [nb]⟩
  · exact ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp sn,nb]⟩


/-- A counterexample needs many vertices on isolated edges of the
degree-two subgraph, or many leaves. -/
lemma partner_bound (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    8 + 24 * r ≤ (partners G).card + 3 * (leaves G univ).card := by
  obtain ⟨B,_,p⟩ := short_packing G univ
  have t := combined pos B
  unfold mass at t
  have u := credit_total hc h pos
  have e : (∑ v ∈ nb G B, (G.degree v - 3)) ≤ excess G :=
    sum_le_sum_of_subset (subset_univ _)
  obtain ⟨d,a⟩ := accounting pos
  have q : (short G).card + (runs G).card = (twos G).card :=
    card_sdiff_add_card_eq_card (runs_sub G)
  omega


/- ## Splitting the choices on paths of length three -/

section Switches

variable {I F : Finset V} {a b z : V → V}

def forward (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → V) (I : Finset V) (x : V) :=
  I.filter fun i => G.Adj x (z i)

omit [Fintype V] in
/-- A digraph with outdegree at most one and no loops has an independent
set containing at least a third of its vertices. -/
lemma sparse_choices (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → V) (I : Finset V)
    (few : ∀ x ∈ I, (forward G z I x).card ≤ 1)
    (loop : ∀ x ∈ I, ¬ G.Adj x (z x)) :
    ∃ F ⊆ I, I.card ≤ 3 * F.card ∧ ∀ x ∈ F, ∀ y ∈ F, ¬ G.Adj x (z y) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
  by_cases ne : I.Nonempty
  · let back := fun i => I.filter fun x => G.Adj x (z i)
    have eq : ∑ i ∈ I, (back i).card = ∑ x ∈ I, (forward G z I x).card := by
      have c (i : V) : (back i).card = ∑ x ∈ I, if G.Adj x (z i) then 1 else 0 := by
        rw [← sum_filter]; simp [back]
      simp_rw [c]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_filter]; simp [forward]
    obtain ⟨x,hx,bx⟩ : ∃ x ∈ I, (back x).card ≤ 1 := by
      by_contra! h
      have l := sum_lt_sum_of_nonempty ne h
      have u := sum_le_sum few
      omega
    let K := insert x (back x ∪ forward G z I x)
    let T := I \ K
    have sub : T ⊂ I :=
      ⟨sdiff_subset,fun s => (mem_sdiff.mp (s hx)).2 (mem_insert_self ..)⟩
    have f (y : V) (hy : y ∈ T) : (forward G z T y).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ sub.1)).trans (few _ (sub.1 hy))
    obtain ⟨F,fs,n,h⟩ := ih T sub f (fun y hy => loop y (sub.1 hy))
    have xn : x ∉ F := fun m => (mem_sdiff.mp (fs m)).2 (mem_insert_self ..)
    refine ⟨insert x F, insert_subset hx (fs.trans sub.1), ?_, ?_⟩
    · have u : K.card ≤ 3 := by
        have := card_insert_le x (back x ∪ forward G z I x)
        have := card_union_le (back x) (forward G z I x)
        have := few x hx
        unfold K
        omega
      have v : I.card ≤ T.card + K.card := card_le_card_sdiff_add_card
      rw [card_insert_of_notMem xn]
      omega
    intro i hi j hj
    rcases mem_insert.mp hi with ei|ii <;> rcases mem_insert.mp hj with ej|jj
    all_goals try subst i
    all_goals try subst j
    · exact loop _ hx
    · exact fun e => (mem_sdiff.mp (fs jj)).2 (mem_insert_of_mem (mem_union_right _
        (mem_filter.mpr ⟨sub.1 (fs jj),e⟩)))
    · exact fun e => (mem_sdiff.mp (fs ii)).2 (mem_insert_of_mem (mem_union_left _
        (mem_filter.mpr ⟨sub.1 (fs ii),e⟩)))
    exact h _ ii _ jj
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp⟩

/-- A collection of paths i, a(i), b(i), z(i). The internal vertices
have degree two. The far ends z(i) are distinct. -/
structure Switches (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)
    (a b z : V → V) : Prop where
  left : ∀ i ∈ I, 3 ≤ G.degree i
  right : ∀ i ∈ I, 3 ≤ G.degree (z i)
  first : ∀ i ∈ I, G.neighborFinset (a i) = {i,b i}
  last : ∀ i ∈ I, G.neighborFinset (b i) = {a i,z i}
  da : ∀ i ∈ I, G.degree (a i) = 2
  db : ∀ i ∈ I, G.degree (b i) = 2
  only : ∀ i ∈ I, ∀ v, G.Adj i v → v ≠ a i → 3 ≤ G.degree v
  inj : Set.InjOn z I
  noLoop : ∀ i ∈ I, ¬ G.Adj i (z i)
  common : ∀ i ∈ I, ∀ v, v ≠ z i →
    (G.neighborFinset v ∩ G.neighborFinset (z i)).card ≤ 1

variable (s : Switches G I a b z)
include s

lemma Switches.ax (hi : x ∈ I) : G.Adj x (a x) := by
  symm
  rw [← G.mem_neighborFinset, s.first x hi]
  simp

lemma Switches.bz (hi : x ∈ I) : G.Adj (b x) (z x) := by
  rw [← G.mem_neighborFinset, s.last x hi]
  simp

lemma Switches.a_inj : Set.InjOn a I := by
  intro x hx y hy eq
  have e := (G.mem_neighborFinset _ _).mpr (s.ax hx).symm
  rw [eq,s.first y hy] at e
  have := s.left x hx
  have := s.db y hy
  exact (mem_insert.mp e).resolve_right (by simp; grind)

lemma Switches.b_inj : Set.InjOn b I := by
  intro x hx y hy eq
  have e := (G.mem_neighborFinset _ _).mpr (s.bz hx)
  rw [eq,s.last y hy] at e
  have := s.right x hx
  have := s.da y hy
  apply s.inj hx hy
  simp only [mem_insert,mem_singleton] at e
  grind


lemma Switches.fresh (hi : x ∈ I) (sub : A ⊆ I) (hn : x ∉ A) : a x ∉ nb G A := by
  intro h
  obtain ⟨j,hj,e⟩ := mem_nb.mp h
  rw [← G.mem_neighborFinset,s.first x hi] at e
  obtain rfl|eq := mem_insert.mp e
  · contradiction
  have := s.left j (sub hj)
  have := s.db x hi
  rw [mem_singleton] at eq
  grind

lemma Switches.growth (ht : S ⊆ I) (out : ∀ i ∈ S, z i ∉ nb G A)
    (hi : x ∈ S) (hn : a x ∉ nb G A) :
    mass G (nb G A) + (forward G z S x).card + 2 ≤ mass G (nb G (insert x A)) := by
  have xi := ht hi
  rw [nb_insert,mass_diff]
  let R := G.neighborFinset x \ nb G A
  have ar : a x ∈ R :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (s.ax xi),hn⟩
  have sub' : insert (a x) ((forward G z S x).image z) ⊆ R := by
    apply insert_subset ar
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨is,e⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,out i is⟩
  have na : a x ∉ (forward G z S x).image z := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have := s.right i (ht (mem_filter.mp hi).1)
    rw [e,s.da x xi] at this
    omega
  have c := card_le_card sub'
  rw [card_insert_of_notMem na, card_image_of_injOn
    (s.inj.mono (show (forward G z S x : Set V) ⊆ I from
      fun _ h => ht (mem_filter.mp h).1))] at c
  have l : 3 - G.degree (a x) ≤ ∑ v ∈ R, (3 - G.degree v) :=
    single_le_sum (f := fun v => 3 - G.degree v) (fun _ _ => Nat.zero_le _) ar
  rw [s.da x xi] at l
  change _ ≤ mass G (nb G A) + mass G R
  unfold mass at *
  omega

lemma Switches.grow (sub : A ⊆ I) (ht : S ⊆ I) (out : ∀ i ∈ S, z i ∉ nb G A)
    (hi : x ∈ S) (hn : x ∉ A) :
    mass G (nb G A) + (forward G z S x).card + 2 ≤ mass G (nb G (insert x A)) :=
  s.growth ht out hi (s.fresh (ht hi) sub hn)

lemma Switches.split_choices :
    ∃ A ⊆ I, ∃ F ⊆ I, Disjoint A F ∧ (∀ i ∈ F, z i ∉ nb G (A ∪ F)) ∧
      I.card + 9 * A.card ≤ 3 * mass G (nb G A) + 3 * F.card := by
  classical
  let P (A : Finset V) := A ⊆ I ∧ ∃ S ⊆ I, Disjoint A S ∧
    (∀ i ∈ S, z i ∉ nb G A) ∧ I.card + 9 * A.card ≤ 3 * mass G (nb G A) + S.card
  have p : P ∅ := by
    refine ⟨empty_subset _,I,Subset.rfl,by simp,by simp [nb],by simp⟩
  obtain ⟨A,ha,mx⟩ := exists_max_image (univ.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  obtain ⟨ai,S,si,dis,out,le⟩ := (mem_filter.mp ha).2
  have few (x : V) (hx : x ∈ S) : (forward G z S x).card ≤ 1 := by
    by_contra! many
    have xn := Finset.disjoint_right.mp dis hx
    let T := S \ insert x (forward G z S x)
    have ts : T ⊆ S := sdiff_subset
    have add := s.grow ai si out hx xn
    have val : P (insert x A) := by
      refine ⟨insert_subset (si hx) ai,T,ts.trans si,?_,?_,?_⟩
      · refine Finset.disjoint_right.mpr fun i hi hm => ?_
        rcases mem_insert.mp hm with rfl|m
        · exact (mem_sdiff.mp hi).2 (mem_insert_self ..)
        exact Finset.disjoint_right.mp dis (ts hi) m
      · intro i hi
        rw [nb_insert]
        intro h
        have g := (G.mem_neighborFinset _ _).mp ((mem_union.mp h).resolve_left (out i (ts hi)))
        exact (mem_sdiff.mp hi).2 (mem_insert_of_mem (mem_filter.mpr ⟨ts hi,g⟩))
      · have u : S.card ≤ T.card + (insert x (forward G z S x)).card :=
          card_le_card_sdiff_add_card
        have := card_insert_le x (forward G z S x)
        rw [card_insert_of_notMem xn]
        omega
    have v := mx _ (mem_filter.mpr ⟨mem_univ _,val⟩)
    rw [card_insert_of_notMem xn] at v
    omega
  obtain ⟨F,fs,sz,sep⟩ := sparse_choices G z S few (fun i hi => s.noLoop i (si hi))
  refine ⟨A,ai,F,fs.trans si,dis.mono_right fs,?_,by omega⟩
  intro i hi
  rw [nb_union]
  intro e
  obtain ⟨j,hj,q⟩ := mem_nb.mp ((mem_union.mp e).resolve_left (out i (fs hi)))
  exact sep j hj i hi q.symm

omit s in
def options (G : SimpleGraph V) [DecidableRel G.Adj] (b z : V → V) (F : Finset V) (v : V) :=
  (G.neighborFinset v \ F) ∪ ((F ∩ G.neighborFinset v).biUnion fun i =>
    (G.neighborFinset (z i)).erase (b i))

omit s in
lemma mem_options : x ∈ options G b z F y ↔
    (G.Adj y x ∧ x ∉ F) ∨
    (∃ i ∈ F, G.Adj y i ∧ x ≠ b i ∧ G.Adj (z i) x) := by
  simp only [options, mem_union,mem_sdiff,mem_neighborFinset,mem_biUnion,mem_inter,mem_erase]
  grind

lemma Switches.options_size (fs : F ⊆ I) (v : V) (out : v ∉ F.image z) :
    min 3 (G.degree v) ≤ (options G b z F v).card := by
  by_cases touch : ∃ i ∈ F, G.Adj v i
  · obtain ⟨i,hi,e⟩ := touch
    have vi : v ≠ z i := fun eq => out (mem_image.mpr ⟨i,hi,eq.symm⟩)
    let M := options G b z F v
    have big (j : V) (hj : j ∈ F) :
        2 ≤ ((G.neighborFinset (z j)).erase (b j)).card := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (s.bz (fs hj)).symm),
        card_neighborFinset_eq_degree]
      have := s.right j (fs hj)
      omega
    have sub (j : V) (hj : j ∈ F) (ej : G.Adj v j) :
        (G.neighborFinset (z j)).erase (b j) ⊆ M := by
      intro w hw
      obtain ⟨ne,ew⟩ := mem_erase.mp hw
      exact mem_options.mpr (.inr ⟨j,hj,ej,ne,(G.mem_neighborFinset _ _).mp ew⟩)
    by_contra! small
    change M.card < _ at small
    have le : M.card ≤ 2 := by omega
    have inZ (j : V) (hj : j ∈ F) (ej : G.Adj v j) : M ⊆ G.neighborFinset (z j) :=
      (eq_of_subset_of_card_le (sub j hj ej) (le.trans (big j hj))).symm.subset.trans
        (erase_subset ..)
    have mi := inZ i hi e
    have uniq (j : V) (hj : j ∈ F) (ej : G.Adj v j) : j = i := by
      by_contra ne
      have zne : z j ≠ z i := fun he => ne (s.inj (fs hj) (fs hi) he)
      have l := (card_le_card (subset_inter (inZ j hj ej) mi)).trans
        (s.common i (fs hi) (z j) zne)
      have q := (big i hi).trans (card_le_card (sub i hi e))
      omega
    have vv : (G.neighborFinset v).erase i ⊆
        G.neighborFinset v ∩ G.neighborFinset (z i) := by
      intro w hw
      obtain ⟨ne,ew⟩ := mem_erase.mp hw
      have ev := (G.mem_neighborFinset _ _).mp ew
      exact mem_inter.mpr ⟨ew, mi (mem_options.mpr (.inl ⟨ev,fun m => ne (uniq w m ev)⟩))⟩
    have bd := (card_le_card vv).trans (s.common i (fs hi) v vi)
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),card_neighborFinset_eq_degree] at bd
    have q := (big i hi).trans (card_le_card (sub i hi e))
    omega
  have inc : G.neighborFinset v ⊆ options G b z F v := by
    intro i hi
    have e := (G.mem_neighborFinset _ _).mp hi
    exact mem_options.mpr (.inl ⟨e,fun m => touch ⟨i,m,e⟩⟩)
  rw [← card_neighborFinset_eq_degree]
  exact le_trans (min_le_right ..) (card_le_card inc)

omit s in
def delayed (A F : Finset V) (b : V → V) := A ∪ F ∪ F.image b

omit s in
def settled (G : SimpleGraph V) [DecidableRel G.Adj] (A F : Finset V) (a z : V → V) :=
  nb G A ∪ F.image a ∪ F.image z

lemma Switches.options_out (fs : F ⊆ I)
    (far : ∀ i ∈ F, z i ∉ nb G (A ∪ F)) {v w : V}
    (out : v ∉ settled G A F a z) (hw : w ∈ options G b z F v) :
    w ∉ delayed A F b := by
  have ex (u : V) (ua : u ∉ F.image a) (uz : u ∉ F.image z) (e : G.Adj u w) :
      w ∉ F.image b := by
    intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have l := (G.mem_neighborFinset _ _).mpr e.symm
    rw [s.last i (fs hi)] at l
    rcases mem_insert.mp l with eq|eq
    · exact ua (mem_image.mpr ⟨i,hi,eq.symm⟩)
    exact uz (mem_image.mpr ⟨i,hi,(mem_singleton.mp eq).symm⟩)
  simp only [settled,mem_union,not_or] at out
  intro m
  rcases mem_options.mp hw with ⟨e,n⟩|⟨i,hi,_,ne,e⟩
  · rcases mem_union.mp m with q|q
    · exact out.1.1 (mem_nb.mpr ⟨w,(mem_union.mp q).resolve_right n,e⟩)
    exact ex v out.1.2 out.2 e q
  · rcases mem_union.mp m with q|q
    · exact far i hi (mem_nb.mpr ⟨w,q,e⟩)
    obtain ⟨j,hj,eq⟩ := mem_image.mp q
    subst w
    have l := (G.mem_neighborFinset _ _).mpr e.symm
    rw [s.last j (fs hj)] at l
    have neq : z i ≠ a j := by
      intro eq
      have := s.right i (fs hi)
      rw [eq,s.da j (fs hj)] at this
      omega
    have zij := mem_singleton.mp ((mem_insert.mp l).resolve_left neq)
    exact ne (congrArg b (s.inj (fs hi) (fs hj) zij).symm)

omit s in
lemma option_cover (pos : ∀ v, 0 < G.degree v)
    (R : V → Finset V) (size : ∀ v ∈ Sᶜ, min 3 (G.degree v) ≤ (R v).card)
    (avoid : ∀ v ∈ Sᶜ, R v ⊆ Bᶜ) :
    ∃ D, covers R Sᶜ D ∧ 4 * D.card + mass G S + B.card ≤
      2 * Fintype.card V + deficit G 3 := by
  classical
  let R' v := if v ∈ S then G.neighborFinset v else R v
  have ex (v : V) : ∃ T ⊆ R' v, T.card = min 3 (G.degree v) := by
    apply exists_subset_card_eq
    unfold R'
    split
    · rw [card_neighborFinset_eq_degree]; exact min_le_right ..
    · exact size v (mem_compl.mpr (by assumption))
  choose P sub sz using ex
  have ne (v : V) : (P v).Nonempty := card_pos.mp (by rw [sz]; have := pos v; omega)
  have small (v : V) : (P v).card ≤ 3 := by rw [sz]; exact min_le_left ..
  obtain ⟨D, hd, bd, _⟩ := transversal P ne small Sᶜ
  have inc (v : V) (hv : v ∈ Sᶜ) : P v ⊆ R v := by
    simpa only [R',if_neg (mem_compl.mp hv)] using sub v
  refine ⟨D,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,e⟩ := hd v hv
    exact ⟨w,hw,inc v hv e⟩
  have eq : (∑ v ∈ Sᶜ, (4 - (P v).card)) =
      Sᶜ.card + ∑ v ∈ Sᶜ, (3 - G.degree v) := by
    calc
      _ = ∑ v ∈ Sᶜ, (1 + (3 - G.degree v)) := sum_congr rfl fun v _ => by rw [sz]; omega
      _ = _ := by simp [sum_add_distrib]
  have sub' : Sᶜ.biUnion P ⊆ Bᶜ :=
    biUnion_subset.mpr fun v hv => (inc v hv).trans (avoid v hv)
  have := card_le_card sub'
  have := card_add_card_compl S
  have := card_add_card_compl B
  have := sum_add_sum_compl S (fun v => 3 - G.degree v)
  unfold weight at bd
  unfold mass deficit
  omega

lemma Switches.finish (fs : F ⊆ I) {D : Finset V}
    (hd : covers (options G b z F) (settled G A F a z)ᶜ D) :
    G.totalDominationNumber ≤ A.card + D.card + F.card := by
  classical
  let f (i : V) := if hits G D (z i) then i else b i
  let T := A ∪ D ∪ F.image f
  have add (i : V) (hi : i ∈ F) : f i ∈ T :=
    mem_union_right _ (mem_image_of_mem f hi)
  have cover (i : V) (hi : i ∈ F) (e : hits G D (z i)) : i ∈ T := by
    simpa [f,e] using add i hi
  have dt : D ⊆ T := subset_union_right.trans subset_union_left
  have c : T.card ≤ A.card + D.card + F.card :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card_image_le)
  refine le_trans (total_le (A := T) ?_) c
  intro v
  by_cases hv : v ∈ settled G A F a z
  · rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact (mem_nb.mp h).mono (subset_union_left.trans subset_union_left)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine ⟨f i,add i hi,?_⟩
      rw [← G.mem_neighborFinset,s.first i (fs hi)]
      unfold f
      split <;> simp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    by_cases e : hits G D (z i)
    · exact e.mono dt
    exact ⟨b i,by simpa [f,e] using add i hi,(s.bz (fs hi)).symm⟩
  obtain ⟨w,hw,q⟩ := hd v (mem_compl.mpr hv)
  rcases mem_options.mp q with ⟨e,_⟩|⟨i,hi,e,_,p⟩
  · exact ⟨w,dt hw,e⟩
  exact ⟨i, cover i hi ⟨w,hw,p⟩,e⟩

lemma Switches.count_safe (fs : F ⊆ I) (clean : ∀ i ∈ F, a i ∉ nb G A)
    (far : ∀ i ∈ F, z i ∉ nb G (A ∪ F)) :
    mass G (nb G A) + (safe G (nb G A)).card + 5 * F.card ≤
      mass G (settled G A F a z) + (delayed (safe G (nb G A)) F b).card := by
  have ca : (F.image a).card = F.card := card_image_of_injOn (s.a_inj.mono fs)
  have cb : (F.image b).card = F.card := card_image_of_injOn (s.b_inj.mono fs)
  have cz : (F.image z).card = F.card := card_image_of_injOn (s.inj.mono fs)
  have da : Disjoint (nb G A) (F.image a) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact clean i hi
  have dz : Disjoint (nb G A ∪ F.image a) (F.image z) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hm with q|q
    · exact far i hi (nb_mono subset_union_left q)
    obtain ⟨j,hj,eq⟩ := mem_image.mp q
    have := s.da j (fs hj)
    rw [eq] at this
    have := s.right i (fs hi)
    omega
  have dis : Disjoint (safe G (nb G A)) F :=
    Finset.disjoint_right.mpr fun i hi m => clean i hi (mem_safe.mp m _ (s.ax (fs hi)))
  have db : Disjoint (safe G (nb G A) ∪ F) (F.image b) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hm with m|m
    · exact far i hi (nb_mono subset_union_left (mem_safe.mp m _ (s.bz (fs hi))))
    have := s.left _ (fs m)
    have := s.db i (fs hi)
    omega
  have ma : mass G (F.image a) = 2 * F.card := by
    have q : (∑ v ∈ F.image a, (3 - G.degree v)) = ∑ _v ∈ F.image a, 1 := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      rw [s.da i (fs hi)]
    unfold mass
    rw [q,sum_const,ca]
    simp
    omega
  unfold settled delayed
  rw [mass_union G dz,mass_union G da,card_union_of_disjoint db,card_union_of_disjoint dis,ma,cb]
  unfold mass
  omega

lemma Switches.count (sub : A ⊆ I) (fs : F ⊆ I) (dis : Disjoint A F)
    (far : ∀ i ∈ F, z i ∉ nb G (A ∪ F)) :
    mass G (nb G A) + A.card + 5 * F.card ≤
      mass G (settled G A F a z) + (delayed A F b).card := by
  have ca : (F.image a).card = F.card := card_image_of_injOn (s.a_inj.mono fs)
  have cb : (F.image b).card = F.card := card_image_of_injOn (s.b_inj.mono fs)
  have cz : (F.image z).card = F.card := card_image_of_injOn (s.inj.mono fs)
  have da : Disjoint (nb G A) (F.image a) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact s.fresh (fs hi) sub (Finset.disjoint_right.mp dis hi)
  have dz : Disjoint (nb G A ∪ F.image a) (F.image z) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hm with q|q
    · exact far i hi (nb_mono subset_union_left q)
    obtain ⟨j,hj,eq⟩ := mem_image.mp q
    have := s.da j (fs hj)
    rw [eq] at this
    have := s.right i (fs hi)
    omega
  have db : Disjoint (A ∪ F) (F.image b) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have := s.left _ (union_subset sub fs hm)
    have := s.db i (fs hi)
    omega
  have ma : mass G (F.image a) = 2 * F.card := by
    have q : (∑ v ∈ F.image a, (3 - G.degree v)) = ∑ _v ∈ F.image a, 1 := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      rw [s.da i (fs hi)]
    unfold mass
    rw [q,sum_const,ca]
    simp
    omega
  unfold settled delayed
  rw [mass_union G dz,mass_union G da,card_union_of_disjoint db,card_union_of_disjoint dis,ma,cb]
  unfold mass
  omega

lemma Switches.bound (pos : ∀ v, 0 < G.degree v) :
    12 * G.totalDominationNumber + I.card ≤ 6 * Fintype.card V + 3 * deficit G 3 := by
  obtain ⟨A,ai,F,fs,dis,far,sz⟩ := s.split_choices
  let S := settled G A F a z
  have out (v : V) (hv : v ∈ Sᶜ) : v ∉ F.image z := fun m =>
    mem_compl.mp hv (mem_union_right _ m)
  obtain ⟨D,hd,bd⟩ := option_cover (S := S) (B := delayed A F b) pos
    (options G b z F) (fun v hv => s.options_size fs v (out v hv))
    (fun _ hv _ hw => mem_compl.mpr (s.options_out fs far (mem_compl.mp hv) hw))
  have := s.finish fs hd
  have := s.count ai fs dis far
  unfold S at *
  omega


omit s in
def live (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (a z : V → V) (A : Finset V) :=
  I.filter fun i => a i ∉ nb G A ∧ z i ∉ nb G A

omit s in
def benefit (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  mass G (nb G A) + (safe G (nb G A)).card

omit s in
lemma benefit_step (hx : x ∉ safe G (nb G A)) :
    mass G (nb G (insert x A)) + (safe G (nb G A)).card + 1 ≤ benefit G (insert x A) := by
  have sub : insert x (safe G (nb G A)) ⊆ safe G (nb G (insert x A)) :=
    insert_subset (self_safe G _ (mem_insert_self ..)) (safe_mono (nb_mono (subset_insert ..)))
  have := card_le_card sub
  rw [card_insert_of_notMem hx] at this
  unfold benefit
  omega

lemma Switches.loss (hx : x ∈ live G I a z A) :
    (live G I a z A).card ≤ (live G I a z (insert x A)).card +
      (forward G z (live G I a z A) x).card + 1 := by
  have xi := (mem_filter.mp hx).1
  have sub : live G I a z A ⊆ insert x
      (live G I a z (insert x A) ∪ forward G z (live G I a z A) x) := by
    intro i hi
    by_cases ne : i = x
    · exact mem_insert.mpr (.inl ne)
    apply mem_insert_of_mem
    obtain ⟨ii,an,zn⟩ := mem_filter.mp hi
    by_cases e : G.Adj x (z i)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,e⟩)
    apply mem_union_left
    have miss := s.fresh ii (A := {x}) (singleton_subset_iff.mpr xi)
      (by simpa using ne)
    rw [nb_single] at miss
    rw [live,nb_insert]
    exact mem_filter.mpr ⟨ii,fun q => (mem_union.mp q).elim an miss,
      fun q => (mem_union.mp q).elim zn (fun k => e ((G.mem_neighborFinset _ _).mp k))⟩
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))

lemma Switches.extend (B : Finset V) :
    ∃ A F : Finset V, F ⊆ I ∧ (∀ i ∈ F, a i ∉ nb G A) ∧
      (∀ i ∈ F, z i ∉ nb G (A ∪ F)) ∧
      3 * benefit G B + (live G I a z B).card + 12 * A.card ≤
        3 * benefit G A + 3 * F.card + 12 * B.card := by
  let f (A : Finset V) : ℤ := 3 * (benefit G A : ℤ) + (live G I a z A).card - 12 * A.card
  let T := univ.filter fun A => f B ≤ f A
  obtain ⟨A,ha,mx⟩ := exists_max_image T card ⟨B,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have best := (mem_filter.mp ha).2
  let L := live G I a z A
  have sub : L ⊆ I := filter_subset ..
  have out (i : V) (hi : i ∈ L) := (mem_filter.mp hi).2
  have few (x : V) (hx : x ∈ L) : (forward G z L x).card ≤ 1 := by
    have an := (out x hx).1
    have fresh : x ∉ safe G (nb G A) :=
      fun q => an (mem_safe.mp q _ (s.ax (sub hx)))
    have add := benefit_step fresh
    have g := s.growth sub (fun i hi => (out i hi).2) hx an
    have cost := s.loss hx
    have c := card_insert_le x A
    have le : f (insert x A) < f B := by
      by_contra! h
      have bad := mx _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [card_insert_of_notMem (show x ∉ A from fun h => fresh (self_safe G A h))] at bad
      omega
    unfold f at le best
    unfold benefit L at *
    omega
  obtain ⟨F,fs,sz,sep⟩ := sparse_choices G z L few (fun i hi => s.noLoop i (sub hi))
  refine ⟨A,F,fs.trans sub,fun i hi => (out i (fs hi)).1,?_,?_⟩
  · intro i hi
    rw [nb_union]
    intro e
    obtain ⟨j,hj,q⟩ := mem_nb.mp ((mem_union.mp e).resolve_left (out i (fs hi)).2)
    exact sep j hj i hi q.symm
  · unfold f at best
    unfold L at sz
    omega

lemma Switches.after (pos : ∀ v, 0 < G.degree v) (B : Finset V) :
    12 * G.totalDominationNumber + 3 * benefit G B + (live G I a z B).card ≤
      6 * Fintype.card V + 3 * deficit G 3 + 12 * B.card := by
  obtain ⟨A,F,fs,clean,far,sz⟩ := s.extend B
  let S := settled G A F a z
  have out (v : V) (hv : v ∈ Sᶜ) : v ∉ F.image z := fun m =>
    mem_compl.mp hv (mem_union_right _ m)
  have avoid (v : V) (hv : v ∈ Sᶜ) :
      options G b z F v ⊆ (delayed (safe G (nb G A)) F b)ᶜ := by
    intro w hw
    apply mem_compl.mpr
    have no := s.options_out fs far (mem_compl.mp hv) hw
    intro m
    rcases mem_union.mp m with m|m
    · rcases mem_union.mp m with m|m
      · rcases mem_options.mp hw with ⟨e,_⟩|⟨i,hi,_,_,e⟩
        · exact mem_compl.mp hv (mem_union_left _ (mem_union_left _
            (mem_safe.mp m _ e.symm)))
        · exact far i hi (nb_mono subset_union_left (mem_safe.mp m _ e.symm))
      · exact no (mem_union_left _ (mem_union_right _ m))
    exact no (mem_union_right _ m)
  obtain ⟨D,hd,bd⟩ := option_cover pos (options G b z F)
    (fun v hv => s.options_size fs v (out v hv)) avoid
  have := s.finish fs hd
  have := s.count_safe fs clean far
  unfold S benefit at *
  omega


/- ## Recovering a choice when its far end has already been dominated -/

lemma Switches.ab (hi : x ∈ I) : G.Adj (a x) (b x) := by
  rw [← G.mem_neighborFinset,s.first x hi]
  simp

lemma Switches.inside (hi : x ∈ I) : a x ∈ partners G := by
  have an : a x ∉ middle G := by
    intro q
    have q' := (mem_filter.mp (mid_neighbors q (s.ax hi).symm)).2
    have := s.left x hi
    omega
  have bn : b x ∉ middle G := by
    intro q
    have q' := (mem_filter.mp (mid_neighbors q (s.bz hi))).2
    have := s.right x hi
    omega
  have shortA : a x ∈ short G := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,s.da x hi⟩,fun h => ?_⟩
    obtain ⟨v,hv,e⟩ := mem_nb.mp ((mem_union.mp h).resolve_left an)
    rw [← G.mem_neighborFinset,s.first x hi] at e
    rcases mem_insert.mp e with eq|eq
    · subst v
      have := mid_degree hv
      have := s.left x hi
      omega
    exact bn ((mem_singleton.mp eq) ▸ hv)
  have q := (short_structure shortA (s.ab hi) (s.db x hi)).1
  exact (short_incidence (s.da x hi)
    (card_pos.mpr ⟨b x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (s.ab hi),q⟩⟩)).1

lemma Switches.high_contacts (hi : x ∈ I) :
    2 ≤ (G.neighborFinset x \ twos G).card := by
  have sub : (G.neighborFinset x).erase (a x) ⊆ G.neighborFinset x \ twos G := by
    intro v hv
    obtain ⟨ne,m⟩ := mem_erase.mp hv
    have d := s.only x hi v ((G.mem_neighborFinset _ _).mp m) ne
    exact mem_sdiff.mpr ⟨m, fun h => by have := (mem_filter.mp h).2; omega⟩
  have := card_le_card sub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (s.ax hi)),
    card_neighborFinset_eq_degree] at this
  have := s.left x hi
  omega

omit s in
def toll (G : SimpleGraph V) [DecidableRel G.Adj] (I R : Finset V) :=
  ∑ v ∈ R, (G.neighborFinset v ∩ I).card

omit s in
def surplus (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :=
  ∑ v ∈ R, (G.degree v - 3)

lemma Switches.count_contacts (ps : A ⊆ I) (sub : nb G A \ twos G ⊆ S ∪ B) :
    2 * A.card ≤ toll G I S + 3 * B.card + surplus G B := by
  have point (x : V) (hx : x ∈ A) :
      2 ≤ (G.neighborFinset x ∩ S).card + (G.neighborFinset x ∩ B).card := by
    have q : G.neighborFinset x \ twos G ⊆
        (G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ B) := by
      intro v hv
      obtain ⟨m,n⟩ := mem_sdiff.mp hv
      have e := (G.mem_neighborFinset _ _).mp m
      rcases mem_union.mp (sub (mem_sdiff.mpr ⟨mem_nb.mpr ⟨x,hx,e.symm⟩,n⟩)) with l|r
      · exact mem_union_left _ (mem_inter.mpr ⟨m,l⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨m,r⟩)
    exact (s.high_contacts (ps hx)).trans ((card_le_card q).trans (card_union_le ..))
  have h := sum_le_sum point
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,incidences,incidences G A B] at h
  have l : (∑ v ∈ S, (G.neighborFinset v ∩ A).card) ≤ toll G I S :=
    sum_le_sum fun _ _ => card_le_card (inter_subset_inter_left ps)
  have r : (∑ v ∈ B, (G.neighborFinset v ∩ A).card) ≤ 3 * B.card + surplus G B := by
    calc
      _ ≤ ∑ v ∈ B, (3 + (G.degree v - 3)) := by
        apply sum_le_sum
        intro v _
        have t := card_le_card (show G.neighborFinset v ∩ A ⊆ G.neighborFinset v
          from inter_subset_left)
        rw [card_neighborFinset_eq_degree] at t
        omega
      _ = _ := by simp [surplus,sum_add_distrib,mul_comm]
  omega


lemma Switches.recover (pos : ∀ v, 0 < G.degree v)
    (B : Finset V) (clean : ∀ i ∈ I, a i ∉ nb G B) :
    24 * G.totalDominationNumber + 6 * mass G (nb G B) + 2 * I.card +
        surplus G (nb G B) ≤
      12 * Fintype.card V + 6 * deficit G 3 + 18 * B.card + toll G I (nb G B) + excess G := by
  let S := nb G B
  let P := I.filter fun i => z i ∈ S
  let C := B ∪ P
  let H := nb G P \ (S ∪ P.image a)
  have pi : P ⊆ I := filter_subset ..
  have ad : Disjoint S (P.image a) := by
    refine Finset.disjoint_right.mpr ?_
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact clean i (pi hi)
  have hd : Disjoint (S ∪ P.image a) H := sdiff_disjoint.symm
  have eq : nb G C = (S ∪ P.image a) ∪ H := by
    have sub : P.image a ⊆ nb G P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_nb.mpr ⟨i,hi,(s.ax (pi hi)).symm⟩
    unfold C H
    rw [nb_union]
    change S ∪ nb G P = _
    ext v
    simp only [mem_union,mem_sdiff]
    grind
  have ms : mass G (nb G C) ≥ mass G S + 2 * P.card + H.card := by
    have q : (∑ v ∈ P.image a, (3 - G.degree v)) = ∑ _v ∈ P.image a, 1 := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      rw [s.da i (pi hi)]
    rw [eq,mass_union G hd,mass_union G ad]
    unfold mass
    rw [q,sum_const,card_image_of_injOn (s.a_inj.mono pi),smul_eq_mul]
    omega
  have d1 : Disjoint B P := by
    apply Finset.disjoint_right.mpr
    intro i hi h
    exact clean i (pi hi) (mem_nb.mpr ⟨i,h,(s.ax (pi hi)).symm⟩)
  have d2 : Disjoint C (P.image b) := by
    apply Finset.disjoint_right.mpr
    intro v hv hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hm with h|h
    · exact clean i (pi hi) (mem_nb.mpr ⟨b i,h,s.ab (pi hi)⟩)
    have := s.left _ (pi h)
    have := s.db i (pi hi)
    omega
  have ca : C.card = B.card + P.card := card_union_of_disjoint d1
  have sb : C.card + P.card ≤ (safe G (nb G C)).card := by
    have sub : C ∪ P.image b ⊆ safe G (nb G C) := by
      refine union_subset (self_safe G _) ?_
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      apply mem_safe.mpr
      intro w e
      rw [← G.mem_neighborFinset,s.last i (pi hi)] at e
      rw [eq]
      apply mem_union_left
      rcases mem_insert.mp e with rfl|q
      · exact mem_union_right _ (mem_image_of_mem a hi)
      rw [mem_singleton.mp q]
      exact mem_union_left _ (mem_filter.mp hi).2
    have := card_le_card sub
    rwa [card_union_of_disjoint d2,card_image_of_injOn (s.b_inj.mono pi)] at this
  have liveCount : I.card ≤ (live G I a z C).card + P.card + H.card := by
    let T := I \ (live G I a z C ∪ P)
    have sub : T.image z ⊆ H := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      obtain ⟨ii,out⟩ := mem_sdiff.mp hi
      have np : i ∉ P := fun m => out (mem_union_right _ m)
      have nz : z i ∉ S := fun m => np (mem_filter.mpr ⟨ii,m⟩)
      have na : z i ∉ P.image a := by
        intro m
        obtain ⟨j,hj,ej⟩ := mem_image.mp m
        have := s.da j (pi hj)
        rw [ej] at this
        have := s.right i ii
        omega
      by_contra nh
      have no : z i ∉ nb G C := by rw [eq]; simp [nz,na,nh]
      have free : a i ∉ nb G C := by
        unfold C
        rw [nb_union]
        exact fun e => (mem_union.mp e).elim (clean i ii) (s.fresh ii pi np)
      exact out (mem_union_left _ (mem_filter.mpr ⟨ii,free,no⟩))
    have l := card_le_card sub
    rw [card_image_of_injOn (s.inj.mono (show (T : Set V) ⊆ I from
      fun _ h => (mem_sdiff.mp h).1))] at l
    have := card_union_le (live G I a z C) P
    have : I.card ≤ T.card + (live G I a z C ∪ P).card := card_le_card_sdiff_add_card
    omega
  have ct : 2 * P.card ≤ toll G I S + 3 * H.card + surplus G H := by
    refine s.count_contacts pi ?_
    intro v hv
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    by_cases e : v ∈ S
    · exact mem_union_left _ e
    refine mem_union_right _ (mem_sdiff.mpr ⟨m,fun u => ?_⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp u).resolve_left e)
    exact n (mem_filter.mpr ⟨mem_univ _,s.da i (pi hi)⟩)
  have cost : surplus G S + surplus G H ≤ excess G := by
    unfold surplus
    rw [← sum_union (hd.mono_left subset_union_left)]
    exact sum_le_sum_of_subset (subset_univ _)
  have last := s.after pos C
  unfold benefit at last
  unfold S at *
  omega
omit s in
lemma outside_size (G : SimpleGraph V) [DecidableRel G.Adj] (xn : x ∉ I) :
    (insert x (nb G (G.neighborFinset x)) \ I).card + toll G I (G.neighborFinset x) +
      (∑ v ∈ G.neighborFinset x, (3 - G.degree v)) ≤
      1 + 2 * G.degree x + ∑ v ∈ G.neighborFinset x, (G.degree v - 3) := by
  let N := G.neighborFinset x
  let R := fun v => (G.neighborFinset v).erase x \ I
  have sub : insert x (nb G N) \ I ⊆ insert x (N.biUnion R) := by
    intro w hw
    obtain ⟨hw,nw⟩ := mem_sdiff.mp hw
    by_cases eq : w = x
    · simp [eq]
    obtain ⟨v,hv,e⟩ := mem_nb.mp ((mem_insert.mp hw).resolve_left eq)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨eq, (G.mem_neighborFinset _ _).mpr e.symm⟩,nw⟩⟩)
  have b := (card_le_card sub).trans (card_insert_le ..)
  have c : (N.biUnion R).card ≤ ∑ v ∈ N, (R v).card := card_biUnion_le
  have d : (∑ v ∈ N, (R v).card) + toll G I N + (∑ v ∈ N, (3 - G.degree v)) =
      2 * G.degree x + ∑ v ∈ N, (G.degree v - 3) := by
    unfold toll
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ v ∈ N, (2 + (G.degree v - 3)) := by
        apply sum_congr rfl
        intro v hv
        have e := (G.mem_neighborFinset _ _).mp hv
        have pos := (G.degree_pos_iff_exists_adj v).mpr ⟨x,e.symm⟩
        have j : ((G.neighborFinset v).erase x ∩ I) = G.neighborFinset v ∩ I := by
          ext w
          simp only [mem_inter,mem_erase]
          grind
        unfold R
        rw [← j, card_sdiff_add_card_inter]
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.symm),
          card_neighborFinset_eq_degree]
        omega
      _ = _ := by simp [N, sum_add_distrib, mul_comm]
  unfold N at *
  omega

omit s in
lemma outside_cost (xn : x ∉ I) (h : 0 < credit G x) :
    (insert x (nb G (G.neighborFinset x)) \ I).card * credit G x + 18 +
      toll G I (G.neighborFinset x) +
      6 * (G.neighborFinset x ∩ runs G).card ≤
      6 * G.degree x + 6 * (∑ v ∈ G.neighborFinset x, (3 - G.degree v)) +
        3 * (∑ v ∈ G.neighborFinset x, (G.degree v - 3)) := by
  have a := outside_size G xn
  obtain ⟨b,c⟩ := local_count G x
  have d := split_near G x
  have bound : credit G x ≤ 3 := by unfold credit; split_ifs <;> omega
  interval_cases e : credit G x <;> unfold credit at e <;> split_ifs at e <;> omega

omit s in
lemma outside_packing (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (off : Disjoint S I) :
    ∃ A : Finset V, A ⊆ S ∧
      (∑ v ∈ S, credit G v) + 18 * A.card + toll G I (nb G A) + 6 * (nb G A ∩ runs G).card ≤
        6 * (nb G A).card + 6 * (∑ v ∈ nb G A, (3 - G.degree v)) +
          3 * (∑ v ∈ nb G A, (G.degree v - 3)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases sn : S.Nonempty
  · obtain ⟨x,hx,mx⟩ := exists_max_image S (credit G) sn
    by_cases pos : 0 < credit G x
    · let N := G.neighborFinset x
      let C := insert x (nb G N)
      let T := S \ C
      have xc : x ∈ C := mem_insert_self ..
      have sub : T ⊂ S :=
        ⟨sdiff_subset, fun s => (mem_sdiff.mp (s hx)).2 xc⟩
      obtain ⟨A, ha, bound⟩ := ih T sub (off.mono_left sub.1)
      have dis : Disjoint N (nb G A) := by
        refine Finset.disjoint_left.mpr ?_
        intro v hv hn
        obtain ⟨w,hw,e⟩ := mem_nb.mp hn
        exact (mem_sdiff.mp (ha hw)).2 (mem_insert_of_mem (mem_nb.mpr ⟨v,hv,e.symm⟩))
      have loss : (∑ v ∈ S \ T, credit G v) ≤ (C \ I).card * credit G x := by
        have s : S \ T ⊆ C \ I := by
          intro v hv
          refine mem_sdiff.mpr ⟨?_, Finset.disjoint_left.mp off (mem_sdiff.mp hv).1⟩
          by_contra hn
          exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,hn⟩)
        calc
          _ ≤ ∑ _v ∈ S \ T, credit G x := sum_le_sum fun v hv =>
            mx v (mem_sdiff.mp hv).1
          _ = _ := sum_const _
          _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card s)
      have total := sum_sdiff sub.1 (f := credit G)
      have cost := outside_cost (Finset.disjoint_left.mp off hx) pos
      have eq : nb G (insert x A) = N ∪ nb G A := biUnion_insert
      refine ⟨insert x A, insert_subset hx (ha.trans sub.1), ?_⟩
      rw [eq, show toll G I (N ∪ nb G A) = toll G I N + toll G I (nb G A) from sum_union dis, card_union_of_disjoint dis, sum_union dis, sum_union dis]
      have split : ((N ∪ nb G A) ∩ runs G).card ≤ (N ∩ runs G).card + (nb G A ∩ runs G).card := by
        rw [union_inter_distrib_right]
        exact card_union_le ..
      have ca := card_insert_le x A
      unfold C N at *
      rw [card_neighborFinset_eq_degree]
      omega
    · have zero : (∑ v ∈ S, credit G v) = 0 :=
        sum_eq_zero fun v hv => by have := mx v hv; omega
      exact ⟨∅, empty_subset _, by rw [zero]; simp [nb,toll]⟩
  · exact ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp sn,nb,toll]⟩



lemma Switches.combine (pos : ∀ v, 0 < G.degree v) (B : Finset V)
    (clean : ∀ i ∈ I, a i ∉ nb G B) :
    24 * G.totalDominationNumber + 6 * mass G (nb G B) + 2 * I.card +
        2 * (runs G).card + surplus G (nb G B) ≤
      12 * Fintype.card V + 6 * deficit G 3 + 18 * B.card + toll G I (nb G B) +
        excess G + 6 * (nb G B ∩ runs G).card := by
  obtain ⟨A,ha,dis,b⟩ := trim_runs G B
  have clear (i : V) (hi : i ∈ I) : a i ∉ nb G (A ∪ B) := by
    rw [nb_union]
    exact fun h => (mem_union.mp h).elim
      (fun m => (mem_sdiff.mp (mem_inter.mp (s.inside hi)).1).2 (ha m)) (clean i hi)
  have adj (i : V) (hi : i ∈ I) : G.neighborFinset i ∩ nb G A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨e,m⟩ := mem_inter.mp hv
    have ne : v ≠ a i := by rintro rfl; exact clear i hi (nb_mono subset_union_left m)
    have := s.only i hi v ((G.mem_neighborFinset _ _).mp e) ne
    have := (mem_filter.mp (runs_sub G (ha m))).2
    omega
  have zero : toll G I (nb G A) = 0 := by
    unfold toll
    rw [incidences]
    exact sum_eq_zero fun i hi => by rw [adj i hi,card_empty]
  have u := s.recover pos (A ∪ B) clear
  have t : toll G I (nb G A ∪ nb G B) = toll G I (nb G B) := by
    rw [show toll G I (nb G A ∪ nb G B) = toll G I (nb G A) + toll G I (nb G B)
      from sum_union dis,zero,zero_add]
  rw [nb_union,mass_union G dis,run_mass ha,t] at u
  have l : surplus G (nb G B) ≤ surplus G (nb G A ∪ nb G B) :=
    sum_le_sum_of_subset subset_union_right
  have := card_union_le A B
  omega

lemma Switches.credit_le (hi : x ∈ I) : credit G x ≤ 1 := by
  have inc (v : V) (e : G.Adj x v) (d : G.degree v ≤ 2) : v = a x := by
    by_contra n
    have := s.only x hi v e n
    omega
  have n : closeShort G x ≤ 1 := by
    have sub : G.neighborFinset x ∩ short G ⊆ {a x} := by
      intro v hv
      obtain ⟨e,m⟩ := mem_inter.mp hv
      exact mem_singleton.mpr (inc v ((G.mem_neighborFinset _ _).mp e)
        (mem_filter.mp (mem_sdiff.mp m).1).2.le)
    exact (card_le_card sub).trans (card_singleton _).le
  have l : leafCount G x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨e,m⟩ := mem_inter.mp hv
    have d := (mem_filter.mp m).2
    rw [inc v ((G.mem_neighborFinset _ _).mp e) (by omega),s.da x hi] at d
    contradiction
  simp only [credit,if_pos (s.left x hi),l]
  omega

lemma Switches.no_credit (hi : x ∈ I) : credit G (b x) = 0 := by
  have d : leafCount G (b x) = 0 := by
    unfold leafCount
    rw [s.last x hi]
    have h := s.right x hi
    simp [leaves,s.da x hi,show G.degree (z x) ≠ 1 by omega]
  simp [credit,s.db x hi,d]

/-- Each successful switch removes another potential exception in the
count of degree-two vertices lying in isolated pairs. -/
lemma Switches.obstruction (hc : G.Connected) (h : 2 < G.totalDominationNumber)
    (pos : ∀ v, 0 < G.degree v)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    I.card + 8 + 24 * r ≤ (partners G).card + 3 * (leaves G univ).card := by
  let T := Iᶜ \ I.image b
  have off : Disjoint T I := Finset.disjoint_left.mpr fun v hv =>
    mem_compl.mp (mem_sdiff.mp hv).1
  obtain ⟨B,bt,p⟩ := outside_packing G T off
  have clean (i : V) (hi : i ∈ I) : a i ∉ nb G B := by
    intro m
    obtain ⟨v,hv,e⟩ := mem_nb.mp m
    rw [← G.mem_neighborFinset,s.first i hi] at e
    obtain ⟨n,k⟩ := mem_sdiff.mp (bt hv)
    rcases mem_insert.mp e with rfl|e
    · exact mem_compl.mp n hi
    exact k (mem_image.mpr ⟨i,hi,(mem_singleton.mp e).symm⟩)
  have t := s.combine pos B clean
  have eq : ∑ v ∈ T, credit G v = ∑ v ∈ Iᶜ, credit G v := by
    refine sum_subset sdiff_subset ?_
    intro v hv out
    have m : v ∈ I.image b := by
      by_contra hn
      exact out (mem_sdiff.mpr ⟨hv,hn⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact s.no_credit hi
  have c : ∑ v ∈ I, credit G v ≤ I.card := by
    simpa using sum_le_card_nsmul I (credit G) 1 (fun _ hi => s.credit_le hi)
  have u := credit_total hc h pos
  have v := sum_add_sum_compl I (credit G)
  have e : surplus G (nb G B) ≤ excess G := sum_le_sum_of_subset (subset_univ _)
  obtain ⟨d,a⟩ := accounting pos
  have q : (short G).card + (runs G).card = (twos G).card :=
    card_sdiff_add_card_eq_card (runs_sub G)
  unfold mass surplus at *
  omega


end Switches

/- ## Recognizing eligible paths inside the graph -/

def isolatedSupport (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  3 ≤ G.degree x ∧ near G x = 1 ∧ leafCount G x = 0

def clearEnd (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ∀ v, v ≠ x → (G.neighborFinset v ∩ G.neighborFinset x).card ≤ 1

open scoped Classical in
noncomputable def eligible (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (partners G).filter fun u =>
    ∃ x v z, G.Adj x u ∧ G.Adj u v ∧ G.degree v = 2 ∧ G.Adj v z ∧
      isolatedSupport G x ∧ isolatedSupport G z ∧ clearEnd G z

noncomputable def blocked (G : SimpleGraph V) [DecidableRel G.Adj] :=
  partners G \ eligible G

lemma no_square_clear (hs : ¬ square G) (x : V) : clearEnd G x := by
  intro v ne
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨e,f⟩ := mem_inter.mp ha
  obtain ⟨g,h⟩ := mem_inter.mp hb
  simp only [mem_neighborFinset] at e f g h
  exact Classical.byContradiction fun ab => hs ⟨v,a,x,b,e.ne,ne,g.ne,f.ne.symm,ab,h.ne,e,f.symm,h,g.symm⟩

lemma support_unique {u v : V} (h : isolatedSupport G x) (e : G.Adj x u)
    (f : G.Adj x v) (du : G.degree u = 2) (dv : G.degree v = 2) : u = v := by
  have b : (G.neighborFinset x ∩ twos G).card ≤ 1 := h.2.1.le
  exact card_le_one.mp b _
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,mem_filter.mpr ⟨mem_univ _,du⟩⟩) _
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr f,mem_filter.mpr ⟨mem_univ _,dv⟩⟩)

lemma support_others {u v : V} (h : isolatedSupport G x) (e : G.Adj x u)
    (f : G.Adj x v) (du : G.degree u = 2) (ne : v ≠ u) : 3 ≤ G.degree v := by
  have d : G.degree v ≠ 2 := fun dv => ne (support_unique h f e dv du)
  have p := (G.degree_pos_iff_exists_adj v).mpr ⟨x,f.symm⟩
  have l : G.degree v ≠ 1 := by
    intro dv
    have b : 0 < leafCount G x := card_pos.mpr ⟨v,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr f,mem_filter.mpr ⟨mem_univ _,dv⟩⟩⟩
    exact b.ne h.2.2.symm
  omega

lemma partner_degree (hx : x ∈ partners G) : G.degree x = 2 :=
  (mem_filter.mp (mem_inter.mp hx).2).2.1

lemma two_neighbors {u v : V} (hx : G.degree x = 2)
    (e : G.Adj x u) (f : G.Adj x v) (ne : u ≠ v) :
    G.neighborFinset x = {u,v} := by
  symm
  exact eq_of_subset_of_card_le (by simp [insert_subset_iff,e,f])
    (by rw [card_neighborFinset_eq_degree,hx,card_pair ne])

lemma eligible_switches (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∃ (I : Finset V) (a b z : V → V), Switches G I a b z ∧ I.card = (eligible G).card := by
  classical
  have get (u : V) (hu : u ∈ eligible G) :
      ∃ x v z, G.Adj x u ∧ G.Adj u v ∧ G.degree v = 2 ∧ G.Adj v z ∧
        isolatedSupport G x ∧ isolatedSupport G z ∧ clearEnd G z := (mem_filter.mp hu).2
  choose! p q t good using get
  let I := (eligible G).image p
  have pair (u : V) (hu : u ∈ eligible G) : u ∈ partners G := (mem_filter.mp hu).1
  have inj : Set.InjOn p (eligible G) := by
    intro u hu v hv eq
    obtain ⟨e,_,_,_,h,_⟩ := good u hu
    have f := (good v hv).1
    rw [← eq] at f
    exact support_unique h e f (partner_degree (pair u hu)) (partner_degree (pair v hv))
  have pick (x : V) (hx : x ∈ I) : ∃ u ∈ eligible G, p u = x := mem_image.mp hx
  choose! a mem eq using pick
  let b := fun i => q (a i)
  let z := fun i => t (a i)
  have info (i : V) (hi : i ∈ I) : G.Adj i (a i) ∧ G.Adj (a i) (b i) ∧
      G.degree (b i) = 2 ∧ G.Adj (b i) (z i) ∧
      isolatedSupport G i ∧ isolatedSupport G (z i) ∧ clearEnd G (z i) := by
    have val := good _ (mem i hi)
    rw [eq i hi] at val
    exact val
  have da (i : V) (hi : i ∈ I) := partner_degree (pair _ (mem i hi))
  have sep (i : V) (hi : i ∈ I) : i ≠ b i := by
    obtain ⟨_,_,d,_,h,_⟩ := info i hi
    intro he
    have := h.1
    rw [he,d] at this
    omega
  have last (i : V) (hi : i ∈ I) : G.neighborFinset (b i) = {a i,z i} := by
    obtain ⟨_,e,d,f,_,h,_⟩ := info i hi
    refine two_neighbors d e.symm f ?_
    intro he
    have := da i hi
    rw [he] at this
    have := h.1
    omega
  refine ⟨I,a,b,z,?_,card_image_of_injOn inj⟩
  constructor
  · exact fun i hi => (info i hi).2.2.2.2.1.1
  · exact fun i hi => (info i hi).2.2.2.2.2.1.1
  · exact fun i hi => two_neighbors (da i hi) (info i hi).1.symm (info i hi).2.1 (sep i hi)
  · exact last
  · exact da
  · exact fun i hi => (info i hi).2.2.1
  · intro i hi v e ne
    exact support_others (info i hi).2.2.2.2.1 (info i hi).1 e (da i hi) ne
  · intro i hi j hj e
    obtain ⟨_,_,d,f,_,h,_⟩ := info i hi
    obtain ⟨_,g,d',f',_⟩ := info j hj
    rw [← e] at f'
    have ij := support_unique h f.symm f'.symm d d'
    rw [← ij] at g
    have m := (G.mem_neighborFinset _ _).mpr g.symm
    rw [last i hi] at m
    have ne : a j ≠ z i := by
      intro he
      have := da j hj
      rw [he] at this
      have := h.1
      omega
    have same := (mem_insert.mp m).resolve_right (by simpa using ne)
    rw [← eq i hi,← eq j hj,same]
  · intro i hi f
    obtain ⟨e,g,d,k,_,h,c⟩ := info i hi
    have ne : a i ≠ z i := by
      intro he
      have := da i hi
      rw [he] at this
      have := h.1
      omega
    have u := c _ ne
    exact sep i hi (card_le_one.mp u i (by simp [e.symm,f.symm]) (b i) (by simp [g,k.symm]))
  · exact fun i hi => (info i hi).2.2.2.2.2.2

lemma blocked_bound (hc : G.Connected) (hn : 2 < Fintype.card V) (h : 2 < G.totalDominationNumber)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber) :
    8 + 24 * r ≤ (blocked G).card + 3 * (leaves G univ).card := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  classical
  obtain ⟨I,a,b,z,s,sz⟩ := eligible_switches G
  have := s.obstruction hc h pos gap
  have c : (blocked G).card + (eligible G).card = (partners G).card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  omega


lemma partner_mate (hx : x ∈ partners G) :
    ∃ y ∈ partners G, G.Adj x y ∧ ∀ z, G.Adj x z → G.degree z = 2 → z = y := by
  have ne : 0 < near G x := by rw [(mem_filter.mp (mem_inter.mp hx).2).2.2]; decide
  obtain ⟨y,h⟩ := card_pos.mp ne
  have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  obtain ⟨_,u⟩ := short_structure (mem_inter.mp hx).1 e (mem_filter.mp (mem_inter.mp h).2).2
  have q := short_incidence (mem_filter.mp (mem_inter.mp h).2).2
    (card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,(mem_inter.mp hx).1⟩⟩)
  exact ⟨y,q.1,e,u⟩

lemma partner_outer (hx : x ∈ partners G) :
    ∃ w, G.Adj x w ∧ G.degree w ≠ 2 := by
  have lt : (G.neighborFinset x ∩ twos G).card < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree,partner_degree hx]
    exact lt_of_eq_of_lt (mem_filter.mp (mem_inter.mp hx).2).2.2 (by decide)
  obtain ⟨w,hw,no⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨w,(G.mem_neighborFinset _ _).mp hw, fun d => no
    (mem_inter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,d⟩⟩)⟩

def protectedEnd (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ∃ w, G.Adj x w ∧ isolatedSupport G w ∧ clearEnd G w

open scoped Classical in
noncomputable def exceptional (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (partners G).filter fun v => ¬ protectedEnd G v

lemma bad_sides (G : SimpleGraph V) [DecidableRel G.Adj] :
    (blocked G).card ≤ 2 * (exceptional G).card := by
  classical
  have get (x : V) (hx : x ∈ blocked G \ exceptional G) :
      ∃ y ∈ exceptional G, G.Adj y x := by
    obtain ⟨h,e⟩ := mem_sdiff.mp hx
    obtain ⟨hp,ne⟩ := mem_sdiff.mp h
    have px : protectedEnd G x := Classical.byContradiction fun k => e (mem_filter.mpr ⟨hp,k⟩)
    obtain ⟨i,ei,ci,_⟩ := px
    obtain ⟨y,hy,f,_⟩ := partner_mate hp
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,f.symm⟩
    rintro ⟨j,ej,cj,hj⟩
    exact ne (mem_filter.mpr ⟨hp,i,y,j,ei.symm,f,partner_degree hy,ej,ci,cj,hj⟩)
  have u : (blocked G \ exceptional G).card ≤ (exceptional G).card := by
    by_cases sn : (blocked G \ exceptional G).Nonempty
    · let : Nonempty V := ⟨sn.choose⟩
      choose! f sub edge using get
      refine card_le_card_of_injOn f (fun _ hx => sub _ hx) ?_
      intro x hx y hy eq
      obtain ⟨z,_,_,hz⟩ := partner_mate (mem_filter.mp (sub x hx)).1
      have ye := edge y hy
      rw [← eq] at ye
      exact (hz x (edge x hx) (partner_degree (mem_sdiff.mp (mem_sdiff.mp hx).1).1)).trans
        (hz y ye (partner_degree (mem_sdiff.mp (mem_sdiff.mp hy).1).1)).symm
    simp [not_nonempty_iff_eq_empty.mp sn]
  have := card_le_card_sdiff_add_card (s := blocked G) (t := exceptional G)
  omega

omit [DecidableEq V] in
lemma zero_leaves (min : ∀ v, 2 ≤ G.degree v) :
    leaves G univ = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun v hv => by
    have := (mem_filter.mp hv).2
    have := min v
    omega

lemma no_leaf_count (min : ∀ v, 2 ≤ G.degree v) (x : V) : leafCount G x = 0 := by
  simp [leafCount,zero_leaves min]

lemma protected_of_single (min : ∀ v, 2 ≤ G.degree v) (hx : x ∈ partners G)
    (edge : G.Adj x y) (high : 3 ≤ G.degree y) (le : near G y ≤ 1)
    (clear : clearEnd G y) : protectedEnd G x := by
  have p : 0 < near G y := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr edge.symm,mem_filter.mpr ⟨mem_univ _,partner_degree hx⟩⟩⟩
  exact ⟨y,edge,⟨high,by omega,no_leaf_count min y⟩,clear⟩

lemma few_exceptions (hc : G.Connected) (hn : 2 < Fintype.card V)
    [Decidable (square G)]
    (few : 2 * (exceptional G).card + 3 * (leaves G univ).card <
      8 + 24 * (if square G then 0 else 1)) :
    G.totalDominationNumber ≤ G.annihilationNumber + (if square G then 0 else 1) := by
  by_contra! h
  have q := necessary hc hn (allowance hc hn) h
  have b := blocked_bound hc hn (by have := q.low; have := q.many; omega) q.gap
  have := bad_sides G
  omega

/- ## Preselecting vertices supporting multiple pairs -/

variable {D R T I : Finset V}

lemma partner_high_unique (hv : x ∈ partners G) {u w : V}
    (e : G.Adj x u) (f : G.Adj x w) (hu : 3 ≤ G.degree u) (hw : 3 ≤ G.degree w) :
    u = w := by
  obtain ⟨v,hv',g,_⟩ := partner_mate hv
  have dv := partner_degree hv'
  have ne : u ≠ v := by rintro rfl; omega
  rw [← G.mem_neighborFinset,two_neighbors (partner_degree hv) e g ne] at f
  simp only [mem_insert,mem_singleton] at f
  grind

def hubs (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun x => 3 ≤ G.degree x ∧ 2 ≤ (G.neighborFinset x ∩ partners G).card

def boundaryHigh (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  nb G D \ twos G

def outlets (G : SimpleGraph V) [DecidableRel G.Adj] (D I : Finset V) :=
  nb G (boundaryHigh G D) \ (D ∪ I)

def available (G : SimpleGraph V) [DecidableRel G.Adj] (D I : Finset V) :=
  univ.filter fun x => 3 ≤ G.degree x ∧ x ∉ I ∧ x ∉ clash G D

lemma hub_high (hx : x ∈ hubs G) : 3 ≤ G.degree x := (mem_filter.mp hx).2.1

lemma partner_incidence (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (hubs G).card ≤ (nb G (hubs G) ∩ partners G).card := by
  calc
    _ = ∑ _x ∈ hubs G, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ hubs G, (G.neighborFinset x ∩ partners G).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2.2
    _ = _ := by
      have f (v : V) (hv : v ∈ partners G) :
          (G.neighborFinset v ∩ hubs G).card = if v ∈ nb G (hubs G) then 1 else 0 := by
        split
        · rename_i h
          obtain ⟨x,hx,e⟩ := mem_nb.mp h
          apply card_eq_one.mpr
          refine ⟨x,Subset.antisymm (fun y hy => mem_singleton.mpr ?_)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hx⟩))⟩
          exact partner_high_unique hv ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
            e (hub_high (mem_inter.mp hy).2) (hub_high hx)
        · rename_i h
          exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
            h (mem_nb.mpr ⟨w,(mem_inter.mp hw).2,(G.mem_neighborFinset _ _).mp
              (mem_inter.mp hw).1⟩))
      rw [incidences,sum_congr rfl f,← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1
      ext
      simp [and_comm]

omit [DecidableEq V] in
lemma sum_above (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ∑ v ∈ R, G.degree v ≤ 3 * R.card + surplus G R := by
  calc
    _ ≤ ∑ v ∈ R, (3 + (G.degree v - 3)) := sum_le_sum fun _ _ => by omega
    _ = _ := by simp [sum_add_distrib,surplus,mul_comm]

lemma toll_identity (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    toll G A B = toll G B A := incidences G B A

lemma hub_slots (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (high : ∀ v ∈ D, 3 ≤ G.degree v) :
    3 * D.card + (nb G D ∩ partners G).card ≤
      toll G D (boundaryHigh G D) + 2 * (nb G D ∩ twos G).card := by
  let L := nb G D ∩ twos G
  let R := boundaryHigh G D
  have eq : nb G D = R ∪ L := by
    ext; simp only [R,L,boundaryHigh,mem_union,mem_inter,mem_sdiff]; tauto
  have dis : Disjoint R L := sdiff_disjoint.mono_right inter_subset_right
  have cost : 3 * D.card ≤ toll G D R + toll G D L := by
    have c : 3 * D.card ≤ toll G (nb G D) D := by
      calc
        _ = ∑ _v ∈ D, 3 := by simp [mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro v hv
          have sub : G.neighborFinset v ⊆ nb G D := fun w hw =>
            mem_nb.mpr ⟨v,hv,((G.mem_neighborFinset _ _).mp hw).symm⟩
          rw [inter_eq_left.mpr sub,card_neighborFinset_eq_degree]
          exact high v hv
    rw [toll_identity,eq] at c
    unfold toll at *
    rwa [sum_union dis] at c
  have b (v : V) (hv : v ∈ L) :
      (G.neighborFinset v ∩ D).card + (if v ∈ partners G then 1 else 0) ≤ 2 := by
    split
    · rename_i m
      have q : (G.neighborFinset v ∩ D).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        exact partner_high_unique m ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1)
          (high _ (mem_inter.mp hi).2) (high _ (mem_inter.mp hj).2)
      omega
    · rw [add_zero,← (mem_filter.mp (mem_inter.mp hv).2).2,← card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
  have q := sum_le_sum b
  have f : L.filter (fun v => v ∈ partners G) = nb G D ∩ partners G := by
    ext v
    have u (h : v ∈ partners G) : v ∈ twos G := mem_filter.mpr ⟨mem_univ _,partner_degree h⟩
    simp only [L,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib,← sum_filter,f,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
  unfold toll R L at *
  omega

lemma outlet_count (dis : Disjoint D I) :
    (outlets G D I).card + toll G D (boundaryHigh G D) + toll G I (boundaryHigh G D) ≤
      3 * (boundaryHigh G D).card + surplus G (boundaryHigh G D) := by
  let R := boundaryHigh G D
  let C := outlets G D I
  have l : C.card ≤ toll G C R := by
    rw [toll_identity]
    calc
      _ = ∑ _x ∈ C, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨v,hv,e⟩ := mem_nb.mp (mem_sdiff.mp hx).1
        exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hv⟩⟩
  refine (Nat.add_le_add (Nat.add_le_add l (le_refl _)) (le_refl _)).trans ?_
  apply le_trans _ (sum_above G R)
  unfold toll
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have d : Disjoint C (D ∪ I) := sdiff_disjoint
  rw [add_assoc, ← card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, ← card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right), ← card_neighborFinset_eq_degree]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/- ## A directed matching of pairs -/

lemma partial_matching (N : V → Finset V) :
    ∃ S A : Finset V, ∃ f : V → V, Set.InjOn f A ∧ (∀ x ∈ A, f x ∈ N x) ∧
      Sᶜ.card + (S.biUnion N).card ≤ A.card := by
  classical
  obtain ⟨S,_,mx⟩ := exists_max_image (univ : Finset (Finset V))
    (fun s => s.card + Fintype.card V - (s.biUnion N).card) univ_nonempty
  let d := S.card - (S.biUnion N).card
  let M (x : V) := (N x).image (Sum.inl : V → V ⊕ Fin d) ∪ univ.image Sum.inr
  have hall : ∀ T : Finset V, T.card ≤ (T.biUnion M).card := by
    intro T
    by_cases h : T.Nonempty
    · obtain ⟨t,ht⟩ := h
      have sub : (T.biUnion N).image (Sum.inl : V → V ⊕ Fin d) ∪ univ.image Sum.inr ⊆
          T.biUnion M := by
        intro x hx
        rcases mem_union.mp hx with h|h
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          obtain ⟨w,hw,e⟩ := mem_biUnion.mp hv
          exact mem_biUnion.mpr ⟨w,hw,mem_union_left _ (mem_image_of_mem _ e)⟩
        exact mem_biUnion.mpr ⟨t,ht,mem_union_right _ h⟩
      have q := card_le_card sub
      rw [card_union_of_disjoint (by simp [Finset.disjoint_left]),
        card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective,
        card_univ,Fintype.card_fin] at q
      have k := mx T (mem_univ _)
      have := card_le_univ (T.biUnion N)
      have := card_le_univ (S.biUnion N)
      unfold d at q
      omega
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨g,hg,gm⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp hall
  let A := univ.filter fun x => ∃ y ∈ N x, g x = Sum.inl y
  let f (x : V) := (g x).elim id (fun _ => x)
  have eq (x : V) (hx : x ∈ A) : g x = Sum.inl (f x) ∧ f x ∈ N x := by
    obtain ⟨y,hy,e⟩ := (mem_filter.mp hx).2
    simp [f,e,hy]
  refine ⟨S,A,f,fun x hx y hy h => hg (by rw [(eq x hx).1,(eq y hy).1,h]),
    fun x hx => (eq x hx).2,?_⟩
  have sub : Aᶜ.image g ⊆ univ.image (Sum.inr : Fin d → V ⊕ Fin d) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp (gm v) with h|h
    · obtain ⟨w,hw,e⟩ := mem_image.mp h
      exact (mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,w,hw,e.symm⟩)).elim
    exact h
  have j := card_le_card sub
  rw [card_image_of_injective _ hg,card_image_of_injective _ Sum.inr_injective,card_univ,
    Fintype.card_fin] at j
  have t := mx ∅ (mem_univ _)
  simp at t
  have := card_le_univ (S.biUnion N)
  have := card_add_card_compl S
  have := card_add_card_compl A
  unfold d at j
  omega


def route (P : V → Finset V) (I : Finset V) (x : V) :=
  univ.filter fun y => x ≠ y ∧ ∃ i ∈ I, x ∈ P i ∧ y ∈ P i

lemma directed_pairs [Nonempty V] (P : V → Finset V) (H I : Finset V)
    (size : ∀ i ∈ I, (P i).card = 2)
    (sub : ∀ i ∈ I, P i ⊆ G.neighborFinset i \ H) :
    ∃ (D : Finset V) (f g : V → V), Set.InjOn f D ∧
      (∀ x ∈ D, g x ∈ I ∧ x ≠ f x ∧ P (g x) = {x,f x}) ∧
      2 * I.card ≤ 3 * D.card + 2 * surplus G Hᶜ := by
  classical
  obtain ⟨S,D,f,inj,adj,le⟩ := partial_matching (route P I)
  have get (x : V) (hx : x ∈ D) : ∃ i ∈ I, x ≠ f x ∧ P i = {x,f x} := by
    obtain ⟨ne,i,hi,h,k⟩ := (mem_filter.mp (adj x hx)).2
    exact ⟨i,hi,ne,(eq_of_subset_of_card_le (by simp [insert_subset_iff,h,k])
      (by rw [size i hi,card_pair ne])).symm⟩
  choose! g hg using get
  refine ⟨D,f,g,inj,hg,?_⟩
  let R := S.biUnion (route P I)
  have localLe (i : V) (hi : i ∈ I) :
      2 ≤ (G.neighborFinset i ∩ (Sᶜ \ H)).card + (G.neighborFinset i ∩ (R \ H)).card := by
    have inc (B : Finset V) : P i ∩ B ⊆ G.neighborFinset i ∩ (B \ H) := by
      intro v hv
      obtain ⟨a,b⟩ := mem_inter.mp hv
      obtain ⟨c,d⟩ := mem_sdiff.mp (sub i hi a)
      exact mem_inter.mpr ⟨c,mem_sdiff.mpr ⟨b,d⟩⟩
    have j := card_le_card (inc Sᶜ)
    have k := card_le_card (inc R)
    have t := card_inter_add_card_sdiff (P i) S
    rw [← Finset.sdiff_eq_inter_compl] at j
    rw [size i hi] at t
    have h : (P i ∩ S).card ≤ (P i ∩ R).card := by
      obtain ⟨u,v,ne,e⟩ := card_eq_two.mp (size i hi)
      have aux (a b : V) (ha : a ∈ P i) (hb : b ∈ P i) (n : a ≠ b) (m : a ∈ S) :
          b ∈ R := mem_biUnion.mpr ⟨a,m,mem_filter.mpr ⟨mem_univ _,n,i,hi,ha,hb⟩⟩
      have uv := aux u v (by simp [e]) (by simp [e]) ne
      have vu := aux v u (by simp [e]) (by simp [e]) ne.symm
      apply card_le_card_of_injOn (Equiv.swap u v) _ (Equiv.swap u v).injective.injOn
      intro w hw
      obtain ⟨hw,m⟩ := mem_inter.mp hw
      rw [e] at hw
      rcases mem_insert.mp hw with rfl|h
      · rw [Equiv.swap_apply_left]
        exact mem_inter.mpr ⟨by simp [e],uv m⟩
      have := mem_singleton.mp h
      subst w
      rw [Equiv.swap_apply_right]
      exact mem_inter.mpr ⟨by simp [e],vu m⟩
    omega
  have bound (B : Finset V) :
      ∑ i ∈ I, (G.neighborFinset i ∩ (B \ H)).card ≤ 3 * B.card + surplus G Hᶜ := by
    rw [incidences]
    refine le_trans (b := ∑ v ∈ B \ H, G.degree v) ?_ ?_
    · apply sum_le_sum
      intro v _
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    have h := sum_above G (B \ H)
    have q : surplus G (B \ H) ≤ surplus G Hᶜ :=
      sum_le_sum_of_subset fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2
    have t : (B \ H).card ≤ B.card := card_le_card sdiff_subset
    omega
  have q := sum_le_sum localLe
  rw [sum_add_distrib,sum_const,smul_eq_mul] at q
  have := bound Sᶜ
  have := bound R
  change Sᶜ.card + R.card ≤ _ at le
  omega


omit [Fintype V] in
lemma private_count (P : V → Finset V) (D C B : Finset V) (f g : V → V)
    (inj : Set.InjOn f D) (pair : ∀ x ∈ D, x ≠ f x ∧ P (g x) = {x,f x})
    (sub : C ⊆ D.image g)
    (priv : ∀ i ∈ D.image g, i ∉ B → i ∈ C ∧ ∃ v ∈ P i,
      ∀ j ∈ C, v ∈ P j → j = i) :
    D.card + 2 * C.card ≤ 2 * (C.biUnion P).card + 2 * B.card := by
  classical
  let U := C.biUnion P
  let L (v : V) := C.filter fun i => v ∈ P i
  let W (i : V) := (P i).filter fun v => (L v).card = 1
  have deg (v : V) : (L v).card ≤ 2 := by
    let K := D.filter fun x => f x = v
    have k : K.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have inc : L v ⊆ insert (g v) (K.image g) := by
      intro i hi
      obtain ⟨m,n⟩ := mem_filter.mp hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub m)
      rw [(pair x hx).2] at n
      rcases mem_insert.mp n with rfl|h
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(mem_singleton.mp h).symm⟩,rfl⟩)
    have := card_le_card inc
    have := card_insert_le (g v) (K.image g)
    have : (K.image g).card ≤ K.card := card_image_le
    omega
  have size (i : V) (hi : i ∈ D.image g) : (P i).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [(pair x hx).2,card_pair (pair x hx).1]
  have fiber (i : V) (hi : i ∈ D.image g) :
      (D.filter fun x => g x = i).card ≤
        (if i ∈ C then (W i).card else 0) + (if i ∈ B then 2 else 0) := by
    let K := D.filter fun x => g x = i
    have inc : K ⊆ P i := by
      intro x hx
      obtain ⟨m,rfl⟩ := mem_filter.mp hx
      rw [(pair x m).2]
      exact mem_insert_self ..
    have bd := (card_le_card inc).trans (size i hi).le
    by_cases b : i ∈ B
    · rw [if_pos b]
      exact bd.trans (Nat.le_add_left ..)
    obtain ⟨c,v,hv,uniq⟩ := priv i hi b
    rw [if_pos c,if_neg b,add_zero]
    change K.card ≤ _
    by_cases small : K.card ≤ 1
    · apply small.trans
      apply card_pos.mpr
      refine ⟨v,mem_filter.mpr ⟨hv,?_⟩⟩
      exact card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨c,hv⟩,fun j hj => uniq j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩⟩
    have fi : K.image f ⊆ P i := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨m,rfl⟩ := mem_filter.mp hx
      simp [(pair x m).2]
    have allF : P i ⊆ K.image f := (eq_of_subset_of_card_le fi (by
      rw [card_image_of_injOn (inj.mono (show (K : Set V) ⊆ D from fun _ h => (mem_filter.mp h).1)),
        size i hi]
      omega)).symm.subset
    apply card_le_card
    intro w hw
    refine mem_filter.mpr ⟨inc hw,card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨c,inc hw⟩,?_⟩⟩⟩
    intro j hj
    obtain ⟨cj,wj⟩ := mem_filter.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub cj)
    rw [(pair x hx).2] at wj
    rcases mem_insert.mp wj with rfl|h
    · exact (mem_filter.mp hw).2
    obtain ⟨y,hy,e⟩ := mem_image.mp (allF (inc hw))
    rw [inj hx (mem_filter.mp hy).1 ((mem_singleton.mp h).symm.trans e.symm)]
    exact (mem_filter.mp hy).2
  have s := sum_le_sum fiber
  rw [← card_eq_sum_card_image,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul] at s
  have b : ((D.image g).filter fun i => i ∈ B).card ≤ B.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have cnt : 2 * C.card + ∑ i ∈ C, (W i).card ≤ 2 * U.card := by
    have eq (i : V) (hi : i ∈ C) :
        2 + (W i).card = ∑ v ∈ U, if v ∈ P i then 1 + (if (L v).card = 1 then 1 else 0) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
        (show P i ⊆ U from fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩),
        sum_add_distrib,← sum_filter]
      simp [size i (sub hi),W]
    have q := sum_congr (show C = C from rfl) eq
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_comm] at q
    rw [q]
    calc
      _ ≤ ∑ _v ∈ U, 2 := by
        apply sum_le_sum
        intro v _
        rw [← sum_filter,sum_const,smul_eq_mul]
        change (L v).card * _ ≤ _
        have := deg v
        split <;> omega
      _ = _ := by simp [mul_comm]
  change _ ≤ 2 * U.card + _
  omega


lemma swap_ports (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Finset V) (D H : Finset V) (f g b : V → V)
    (inj : Set.InjOn f D) (pair : ∀ x ∈ D, x ≠ f x ∧ P (g x) = {x,f x})
    (off : Disjoint H ((D.image g).biUnion P)) :
    ∃ F ⊆ D.image g, ∃ B ⊆ D.image g,
      ((D.image g) \ F).biUnion P = (D.image g).biUnion P ∧
      let Z := H ∪ (D.image g).biUnion P ∪ nb G (F.image b)
      B.image b ⊆ safe G Z ∧ D.card + 2 * (D.image g).card + 2 * H.card ≤
        2 * Z.card + 2 * B.card := by
  classical
  let T := D.image g
  let U := T.biUnion P
  let Z (F : Finset V) := H ∪ U ∪ nb G (F.image b)
  let ok (F : Finset V) := F ⊆ T ∧ (T \ F).biUnion P = U ∧
    H.card + U.card + F.card ≤ (Z F).card
  have init : ok ∅ := by
    refine ⟨empty_subset _,by simp [U],?_⟩
    rw [card_empty,add_zero,← card_union_of_disjoint off]
    exact card_le_card subset_union_left
  obtain ⟨F,hf,mx⟩ := exists_max_image (univ.filter ok) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨ft,eq,sz⟩ := (mem_filter.mp hf).2
  let B := T.filter fun i => b i ∈ safe G (Z F)
  refine ⟨F,ft,B,filter_subset ..,eq,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have priv (i : V) (hi : i ∈ T) (no : i ∉ B) :
      i ∈ T \ F ∧ ∃ v ∈ P i, ∀ j ∈ T \ F, v ∈ P j → j = i := by
    have ns : b i ∉ safe G (Z F) := fun h => no (mem_filter.mpr ⟨hi,h⟩)
    have nf : i ∉ F := fun h => ns (safe_mono subset_union_right
      (self_safe G _ (mem_image_of_mem _ h)))
    refine ⟨mem_sdiff.mpr ⟨hi,nf⟩,?_⟩
    by_contra! alt
    have zz : Z F ⊂ Z (insert i F) := by
      refine ⟨union_subset_union_right (nb_mono (image_mono b (subset_insert ..))),fun h => ns ?_⟩
      exact safe_mono (subset_union_right.trans h)
        (self_safe G _ (mem_image_of_mem b (mem_insert_self i F)))
    have next : ok (insert i F) := by
      refine ⟨insert_subset hi ft,Subset.antisymm
        (biUnion_subset_biUnion_of_subset_left P sdiff_subset) ?_,?_⟩
      · intro v hv
        rw [← eq] at hv
        obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
        by_cases e : j = i
        · subst j
          obtain ⟨k,hk,m,n⟩ := alt v h
          exact mem_biUnion.mpr ⟨k,by simpa [mem_sdiff,n] using hk,m⟩
        exact mem_biUnion.mpr ⟨j,by simpa [mem_sdiff,e] using hj,h⟩
      have := card_lt_card zz
      rw [card_insert_of_notMem nf]
      omega
    have l := mx _ (mem_filter.mpr ⟨mem_univ _,next⟩)
    rw [card_insert_of_notMem nf] at l
    omega
  have q := private_count P D (T \ F) B f g inj pair sdiff_subset priv
  rw [eq] at q
  have c := card_sdiff_add_card_eq_card ft
  change D.card + 2 * T.card + 2 * H.card ≤ 2 * (Z F).card + 2 * B.card
  omega


def gain (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  H.card + (H ∩ short G).card + (safe G H).card

lemma gain_gap (pos : ∀ v, 0 < G.degree v)
    (gap : G.edgeFinset.card + deficit G 3 + 3 * r < 3 * G.totalDominationNumber)
    (A : Finset V) (l : leaves G univ ⊆ nb G A) :
    3 * gain G (nb G A) + 2 * excess G + 4 * (leaves G univ).card <
      12 * A.card + (short G).card := by
  obtain ⟨B,bs,dis,b⟩ := trim_runs G A
  have e := safe_bound pos (B ∪ A)
  rw [nb_union,mass_union G dis,run_mass bs] at e
  have := safe_join pos dis
  have := card_le_card (self_safe G B)
  have := card_union_le B A
  obtain ⟨d,j⟩ := accounting pos
  have q : (short G).card + (runs G).card = (twos G).card :=
    card_sdiff_add_card_eq_card (runs_sub G)
  have k : (nb G A ∩ runs G).card + (nb G A ∩ short G).card =
      (nb G A ∩ twos G).card := by
    rw [← card_union_of_disjoint (show Disjoint (nb G A ∩ runs G) (nb G A ∩ short G)
      from (sdiff_disjoint.symm.mono inter_subset_right inter_subset_right)),
      ← inter_union_distrib_left]
    rw [show runs G ∪ short G = twos G by
      have h := runs_sub G
      unfold short
      ext v
      simp only [mem_union,mem_sdiff]
      grind]
  have a : mass G (nb G A) = (nb G A).card + 2 * (leaves G univ).card +
      (nb G A ∩ twos G).card := by
    have eq (v : V) : 3 - G.degree v =
        (if v ∈ leaves G univ then 2 else 0) + (if v ∈ twos G then 1 else 0) := by
      simp only [leaves,twos,mem_filter,mem_univ,true_and]
      have := pos v
      split_ifs <;> omega
    unfold mass
    simp_rw [eq]
    rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr l]
    simp [mul_comm,add_assoc]
  unfold gain
  omega


structure Ports (G : SimpleGraph V) [DecidableRel G.Adj] (H I : Finset V)
    (a b : V → V) (P : V → Finset V) : Prop where
  low : ∀ i ∈ I, a i ∈ short G \ H
  ai : Set.InjOn a I
  bi : Set.InjOn b I
  apart : Disjoint I (I.image b)
  first : ∀ i ∈ I, G.neighborFinset i = insert (a i) (P i)
  other : ∀ i ∈ I, G.Adj (b i) (a i)
  size : ∀ i ∈ I, (P i).card = 2
  fresh : ∀ i ∈ I, Disjoint (P i) (H ∪ short G)

lemma ports_gain [Nonempty V] {H : Finset V} {P : V → Finset V} {a b : V → V}
    (s : Ports G H I a b P) (eq : nb G A = H) :
    ∃ M : Finset V, H ⊆ nb G M ∧
      3 * gain G H + I.card + 12 * M.card ≤
        3 * gain G (nb G M) + 12 * A.card + surplus G Hᶜ := by
  classical
  have sub (i : V) (hi : i ∈ I) : P i ⊆ G.neighborFinset i \ H := by
    rw [s.first i hi]
    exact fun _ hv => mem_sdiff.mpr ⟨mem_insert_of_mem hv,
      fun h => Finset.disjoint_left.mp (s.fresh i hi) hv (mem_union_left _ h)⟩
  obtain ⟨D,f,g,inj,d,sz⟩ := directed_pairs P H I s.size sub
  let T := D.image g
  have ti : T ⊆ I := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (d x hx).1
  let K := H ∪ T.image a
  have off : Disjoint K (T.biUnion P) := by
    refine Finset.disjoint_right.mpr fun v hv m => ?_
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    apply Finset.disjoint_left.mp (s.fresh i (ti hi)) h
    rcases mem_union.mp m with m|m
    · exact mem_union_left _ m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_union_right _ (mem_sdiff.mp (s.low j (ti hj))).1
  obtain ⟨F,ft,B,bt,cover,bs,cost⟩ :=
    swap_ports G P D K f g b inj (fun x hx => (d x hx).2) off
  let M := A ∪ (T \ F) ∪ F.image b
  let Z := K ∪ T.biUnion P ∪ nb G (F.image b)
  have km : K ⊆ nb G M := by
    unfold M
    rw [nb_union,nb_union,eq]
    refine union_subset (subset_union_left.trans subset_union_left) ?_
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases h : i ∈ F
    · exact mem_union_right _ (mem_nb.mpr ⟨b i,mem_image_of_mem _ h,(s.other i (ti hi)).symm⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_sdiff.mpr ⟨hi,h⟩,by rw [s.first i (ti hi)]; exact mem_insert_self ..⟩))
  have hm : H ⊆ nb G M := subset_union_left.trans km
  have zm : Z ⊆ nb G M := by
    refine union_subset (union_subset km ?_) (nb_mono subset_union_right)
    rw [← cover]
    intro v hv
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,mem_union_left _ (mem_union_right _ hi),
      (mem_sdiff.mp (sub i (ti (mem_sdiff.mp hi).1) h)).1⟩
  have tm : T ⊆ safe G (nb G M) := by
    intro i hi
    apply mem_filter.mpr
    rw [s.first i (ti hi)]
    exact ⟨mem_univ _,insert_subset (km (mem_union_right _ (mem_image_of_mem _ hi)))
      (fun v hv => zm (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hv⟩))))⟩
  have apart : Disjoint H (T.image a) := by
    refine Finset.disjoint_right.mpr fun v hv => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (s.low i (ti hi))).2
  have ak : K.card = H.card + T.card := by
    unfold K
    rw [card_union_of_disjoint apart,card_image_of_injOn (s.ai.mono ti)]
  have sh : (H ∩ short G).card + T.card ≤ (nb G M ∩ short G).card := by
    rw [← card_image_of_injOn (s.ai.mono (show (T : Set V) ⊆ I from ti)),
      ← card_union_of_disjoint (apart.mono_left inter_subset_left)]
    refine card_le_card (union_subset (inter_subset_inter hm Subset.rfl) ?_)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨km (mem_union_right _ hv),(mem_sdiff.mp (s.low i (ti hi))).1⟩
  have ds : Disjoint (safe G H) (T ∪ B.image b) := by
    refine Finset.disjoint_right.mpr fun v hv h => ?_
    rcases mem_union.mp hv with ht|hb
    · have e : a v ∈ G.neighborFinset v := by rw [s.first v (ti ht)]; exact mem_insert_self ..
      exact (mem_sdiff.mp (s.low v (ti ht))).2 ((mem_filter.mp h).2 e)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (mem_sdiff.mp (s.low i (ti (bt hi)))).2 (mem_safe.mp h _ (s.other i (ti (bt hi))))
  have sa := card_le_card (union_subset (safe_mono hm)
    (union_subset tm (bs.trans (safe_mono zm))))
  have bi : B ⊆ I := bt.trans ti
  rw [card_union_of_disjoint ds,card_union_of_disjoint (s.apart.mono ti (image_mono b bi)),
    card_image_of_injOn (s.bi.mono bi)] at sa
  have mc : M.card ≤ A.card + T.card := by
    have h := card_union_le A (T \ F)
    have j := card_union_le (A ∪ (T \ F)) (F.image b)
    have l : (F.image b).card ≤ F.card := card_image_le
    have t : (T \ F).card + F.card = T.card := card_sdiff_add_card_eq_card ft
    unfold M
    omega
  refine ⟨M,hm,?_⟩
  have zc := card_le_card zm
  change D.card + 2 * T.card + 2 * K.card ≤ 2 * Z.card + 2 * B.card at cost
  unfold gain
  omega


def activeHigh (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  (nb G (short G \ H)).filter fun v => 3 ≤ G.degree v

lemma recognize [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (one : ∀ v, (G.neighborFinset v ∩ (short G \ H)).card ≤ 1) :
    ∃ I : Finset V, ∃ a b P, Ports G H I a b P ∧
      (short G \ H).card ≤ I.card + ((short G \ H) ∩ nb G (leaves G univ)).card +
        toll G (activeHigh G H) H + excess G := by
  classical
  let U := short G \ H
  have unique (v : V) {x y : V} (h : x ∈ U) (k : y ∈ U)
      (e : G.Adj v x) (f : G.Adj v y) : x = y :=
    card_le_one.mp (one v) x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,h⟩)
      y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr f,k⟩)
  have get (x : V) (hx : x ∈ U \ nb G (leaves G univ)) :
      ∃ i, G.Adj i x ∧ 3 ≤ G.degree i := by
    obtain ⟨u,n⟩ := mem_sdiff.mp hx
    obtain ⟨h,m⟩ := mem_sdiff.mp (mem_sdiff.mp u).1
    have out : ¬ G.neighborFinset x ⊆ twos G :=
      fun q => m (mem_union_left _ (mem_filter.mpr ⟨h,q⟩))
    obtain ⟨v,hv,w⟩ := not_subset.mp out
    have e := (G.mem_neighborFinset _ _).mp hv
    have d := (G.degree_pos_iff_exists_adj v).mpr ⟨x,e.symm⟩
    have d1 : G.degree v ≠ 1 := fun dv => n (mem_nb.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,dv⟩,e⟩)
    have d2 : G.degree v ≠ 2 := fun dv => w (mem_filter.mpr ⟨mem_univ _,dv⟩)
    exact ⟨v,e.symm,by omega⟩
  choose! p hp using get
  let X := (U \ nb G (leaves G univ)).image p
  let I := X.filter fun v => G.degree v = 3 ∧ Disjoint (G.neighborFinset v) H
  have xi : I ⊆ X := filter_subset ..
  have sub : X ⊆ activeHigh G H := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_nb.mpr ⟨x,(mem_sdiff.mp hx).1,(hp x hx).1⟩,(hp x hx).2⟩
  have ux : (U \ nb G (leaves G univ)).card ≤ X.card := by
    refine card_le_card_of_injOn p (fun x hx => mem_image_of_mem _ hx) ?_
    intro x hx y hy e
    exact unique _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (hp x hx).1
      (by rw [e]; exact (hp y hy).1)
  have find (i : V) (hi : i ∈ I) :
      ∃ x ∈ U, ∃ y, G.Adj i x ∧ G.Adj y x ∧ i ≠ y := by
    obtain ⟨x,h,e⟩ := mem_nb.mp (mem_filter.mp (sub (xi hi))).1
    have d := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset V).card < (G.neighborFinset x).card by
        rw [card_singleton,card_neighborFinset_eq_degree,d]; decide)
    exact ⟨x,h,y,e,((G.mem_neighborFinset _ _).mp hy).symm,(by simpa using ne : y ≠ i).symm⟩
  choose! a ha b hb using find
  let P (i : V) := (G.neighborFinset i).erase (a i)
  have pa (i : V) (hi : i ∈ I) : p (a i) = i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (xi hi)
    rw [unique _ (ha _ hi) (mem_sdiff.mp hx).1 (hb _ hi).1 (hp x hx).1]
  have ai : Set.InjOn a I := fun x hx y hy e => (pa x hx).symm.trans
    ((congrArg p e).trans (pa y hy))
  refine ⟨I,a,b,P,⟨ha,ai,?_,?_,?_,fun i hi => (hb i hi).2.1,?_,?_⟩,?_⟩
  · intro i hi j hj e
    exact ai hi hj (unique _ (ha i hi) (ha j hj) (hb i hi).2.1
      (by rw [e]; exact (hb j hj).2.1))
  · refine Finset.disjoint_right.mpr fun v hv h => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have e := ai hi h (unique _ (ha i hi) (ha _ h) (hb i hi).2.1 (hb _ h).1)
    exact (hb i hi).2.2 e
  · intro i hi
    exact (insert_erase ((G.mem_neighborFinset _ _).mpr (hb i hi).1)).symm
  · intro i hi
    unfold P
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hb i hi).1),
      card_neighborFinset_eq_degree,(mem_filter.mp hi).2.1]
  · intro i hi
    refine Finset.disjoint_left.mpr fun v hv m => ?_
    obtain ⟨n,h⟩ := mem_erase.mp hv
    have out := Finset.disjoint_left.mp (mem_filter.mp hi).2.2 h
    exact n (unique _ (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left out,out⟩) (ha i hi)
      ((G.mem_neighborFinset _ _).mp h) (hb i hi).1)
  · have bad : (X \ I).card ≤ toll G (activeHigh G H) H + excess G := by
      rw [toll_identity]
      have le (v : V) (hv : v ∈ X \ I) :
          1 ≤ (G.neighborFinset v ∩ H).card + (G.degree v - 3) := by
        obtain ⟨m,n⟩ := mem_sdiff.mp hv
        have d := (mem_filter.mp (sub m)).2
        by_contra! small
        exact n (mem_filter.mpr ⟨m,by omega,disjoint_iff_inter_eq_empty.mpr
          (card_eq_zero.mp (by omega))⟩)
      have k := sum_le_sum le
      rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at k
      exact k.trans (Nat.add_le_add (sum_le_sum_of_subset (sdiff_subset.trans sub))
        (sum_le_sum_of_subset (subset_univ _)))
    have := card_sdiff_add_card_eq_card xi
    have := card_inter_add_card_sdiff U (nb G (leaves G univ))
    unfold U at *
    omega


def roots (G : SimpleGraph V) [DecidableRel G.Adj] :=
  nb G (leaves G univ) ∩ twos G

lemma root_pair (hx : x ∈ roots G) (e : G.Adj x y) (dy : 2 ≤ G.degree y) :
    ∃ z ∈ leaves G univ, G.Adj x z ∧ G.neighborFinset x = {y,z} := by
  obtain ⟨z,hz,f⟩ := mem_nb.mp (mem_inter.mp hx).1
  exact ⟨z,hz,f,two_neighbors (mem_filter.mp (mem_inter.mp hx).2).2 e f
    (by rintro rfl; have := (mem_filter.mp hz).2; omega)⟩

lemma root_unique (hc : G.Connected) (high : ∃ v, 3 ≤ G.degree v)
    (dy : G.degree y = 2) {z : V} (hx : x ∈ roots G) (hz : z ∈ roots G)
    (e : G.Adj x y) (f : G.Adj z y) : x = z := by
  by_contra ne
  obtain ⟨a,ha,xa,ex⟩ := root_pair hx e dy.ge
  obtain ⟨b,hb,zb,ez⟩ := root_pair hz f dy.ge
  have ey := two_neighbors dy e.symm f.symm ne
  let S : Finset V := {y,x,z,a,b}
  have un : S = univ := by
    refine closed hc (insert_nonempty ..) ?_
    intro v hv w adj
    simp only [S,mem_insert,mem_singleton] at hv ⊢
    rw [← G.mem_neighborFinset] at adj
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · rw [ey] at adj
      simp at adj
      tauto
    · rw [ex] at adj
      simp at adj
      tauto
    · rw [ez] at adj
      simp at adj
      tauto
    · exact .inr (.inl (leaf_unique ha ((G.mem_neighborFinset _ _).mp adj) xa.symm))
    exact .inr (.inr (.inl (leaf_unique hb ((G.mem_neighborFinset _ _).mp adj) zb.symm)))
  obtain ⟨v,hv⟩ := high
  have h : v ∈ S := by rw [un]; exact mem_univ _
  have dx := (mem_filter.mp (mem_inter.mp hx).2).2
  have dz := (mem_filter.mp (mem_inter.mp hz).2).2
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  simp only [S,mem_insert,mem_singleton] at h
  grind


def prepared (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  nb G (leaves G univ) ⊆ A ∧ Disjoint A (leaves G univ) ∧
  3 * A.card ≤ (∑ x ∈ A, G.degree x) + (roots G).card ∧
  6 * A.card + (roots G).card + ((short G \ nb G A) ∩ nb G (leaves G univ)).card ≤
    6 * (leaves G univ).card + (nb G A ∩ twos G).card +
    2 * (nb G A ∩ short G).card + 4 * (nb G A ∩ roots G).card

lemma prepare [Nonempty V] (hc : G.Connected) (big : 2 < G.totalDominationNumber)
    (high : ∃ v, 3 ≤ G.degree v) :
    ∃ A, prepared G A := by
  classical
  let L := leaves G univ
  let S := nb G L
  have get (v : V) (hv : v ∈ S) : ∃ w, G.Adj v w ∧ 2 ≤ G.degree w := by
    obtain ⟨w,h,e⟩ := support_neighbor hc big hv
    have p := (G.degree_pos_iff_exists_adj w).mpr ⟨v,e.symm⟩
    exact ⟨w,e,by simp [leaves] at h; omega⟩
  choose! f hf using get
  have base (v : V) (hv : v ∈ S) : 2 ≤ G.degree v := by
    obtain ⟨w,hw,e⟩ := mem_nb.mp hv
    have m := hf v hv
    have ne : w ≠ f v := by
      intro eq
      have := (mem_filter.mp hw).2
      rw [eq] at this
      omega
    rw [← card_neighborFinset_eq_degree,← card_pair ne]
    exact card_le_card (by simp [insert_subset_iff,e,m.1])
  let Q := (roots G).filter fun x => 3 ≤ G.degree (f x)
  let R := roots G \ Q
  let A := S ∪ Q.image f
  let H := nb G A
  have qs : Q ⊆ S := (filter_subset ..).trans inter_subset_left
  have qa : Q ⊆ H ∩ roots G := fun x hx => mem_inter.mpr
    ⟨mem_nb.mpr ⟨f x,mem_union_right _ (mem_image_of_mem _ hx),(hf x (qs hx)).1⟩,
      (mem_filter.mp hx).1⟩
  have qn (x : V) (hx : x ∈ Q) : ∀ y, G.Adj x y → G.degree y ≠ 2 := by
    obtain ⟨z,hz,_,e⟩ := root_pair (mem_filter.mp hx).1 (hf x (qs hx)).1 (hf x (qs hx)).2
    intro y h
    rw [← G.mem_neighborFinset,e] at h
    rcases mem_insert.mp h with rfl|h
    · have := (mem_filter.mp hx).2
      omega
    rw [mem_singleton.mp h,(mem_filter.mp hz).2]
    decide
  have qh : Q ⊆ H ∩ short G := by
    intro x hx
    obtain ⟨h,k⟩ := mem_inter.mp (qa hx)
    refine mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨(mem_inter.mp k).2,?_⟩⟩
    intro m
    rcases mem_union.mp m with a|a
    · exact qn x hx _ (hf x (qs hx)).1
        (mem_filter.mp (mid_neighbors a (hf x (qs hx)).1)).2
    obtain ⟨w,hw,e⟩ := mem_nb.mp a
    exact qn x hx w e (mid_degree hw)
  have rs : R ⊆ S := sdiff_subset.trans inter_subset_left
  have rd (x : V) (hx : x ∈ R) : G.degree (f x) = 2 := by
    have h := (hf x (rs hx)).2
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact le_antisymm (by by_contra! k; exact n (mem_filter.mpr ⟨m,k⟩)) h
  have inj : Set.InjOn f R := by
    intro x hx y hy eq
    exact root_unique hc high (rd x hx) (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (hf x (rs hx)).1 (by rw [eq]; exact (hf y (rs hy)).1)
  have rh (x : V) (hx : x ∈ R) : f x ∈ H := mem_nb.mpr
    ⟨x,mem_union_left _ (rs hx),(hf x (rs hx)).1.symm⟩
  have off : Disjoint Q (R.image f) := by
    refine Finset.disjoint_right.mpr fun v hv h => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact qn _ h _ (hf x (rs hx)).1.symm
      (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hx).1).2).2
  have t : Q.card + R.card ≤ (H ∩ twos G).card := by
    rw [← card_image_of_injOn inj,← card_union_of_disjoint off]
    refine card_le_card (union_subset (fun x hx => mem_inter.mpr
      ⟨(mem_inter.mp (qa hx)).1,(mem_inter.mp (mem_inter.mp (qa hx)).2).2⟩) ?_)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨rh x hx,mem_filter.mpr ⟨mem_univ _,rd x hx⟩⟩
  let M := (short G \ H) ∩ S
  have mr : M ⊆ R := by
    intro x hx
    obtain ⟨m,s⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨s,(mem_sdiff.mp (mem_sdiff.mp m).1).1⟩,
      fun k => (mem_sdiff.mp m).2 (mem_inter.mp (qa k)).1⟩
  have w : Q.card + M.card ≤ (H ∩ short G).card := by
    rw [← card_image_of_injOn (inj.mono (show (M : Set V) ⊆ R from mr)),
      ← card_union_of_disjoint (off.mono_right (image_mono f mr))]
    refine card_le_card (union_subset qh ?_)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨rh x (mr hx),(short_structure
      (mem_sdiff.mp (mem_inter.mp hx).1).1 (hf x (rs (mr hx))).1 (rd x (mr hx))).1⟩
  have deg (x : V) (hx : x ∈ A) : 2 ≤ G.degree x ∧ (G.degree x = 2 → x ∈ roots G) := by
    rcases mem_union.mp hx with h|h
    · exact ⟨base x h,fun d => mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have := (mem_filter.mp hv).2
    exact ⟨by omega,fun d => by omega⟩
  refine ⟨A,subset_union_left,Finset.disjoint_left.mpr (fun x hx m => ?_),?_,?_⟩
  · have := (deg x hx).1
    have := (mem_filter.mp m).2
    omega
  · have j (x : V) (hx : x ∈ A) : 3 ≤ G.degree x + if x ∈ roots G then 1 else 0 := by
      obtain ⟨a,b⟩ := deg x hx
      split <;> grind
    have k := sum_le_sum j
    rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
      smul_eq_mul,mul_one] at k
    have : (A ∩ roots G).card ≤ (roots G).card := card_le_card inter_subset_right
    omega
  have sa : A.card ≤ L.card + Q.card :=
    (card_union_le ..).trans (Nat.add_le_add (supports_card G) card_image_le)
  have rc : R.card + Q.card = (roots G).card := card_sdiff_add_card_eq_card (filter_subset ..)
  have := card_le_card qa
  change 6 * A.card + (roots G).card + M.card ≤ 6 * L.card + (H ∩ twos G).card +
    2 * (H ∩ short G).card + 4 * (H ∩ roots G).card
  omega


lemma saturate (start : ∃ A, prepared G A) :
    ∃ A, prepared G A ∧ ∀ v, (G.neighborFinset v ∩ (short G \ nb G A)).card ≤ 1 := by
  classical
  obtain ⟨C,hc⟩ := start
  obtain ⟨A,ha,mx⟩ := exists_max_image (univ.filter (prepared G)) card
    ⟨C,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  have h := (mem_filter.mp ha).2
  refine ⟨A,h,?_⟩
  intro v
  by_contra! many
  let K := G.neighborFinset v ∩ (short G \ nb G A)
  change 1 < K.card at many
  have ks : K ⊆ short G := inter_subset_right.trans sdiff_subset
  have kt : K ⊆ twos G := ks.trans sdiff_subset
  have d : 3 ≤ G.degree v := by
    by_contra! sm
    have eq : K = G.neighborFinset v :=
      eq_of_subset_of_card_le inter_subset_left (by rw [card_neighborFinset_eq_degree]; omega)
    have vm : v ∈ middle G := by
      rw [eq,card_neighborFinset_eq_degree] at many
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,eq ▸ kt⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
    exact (mem_sdiff.mp (ks hx)).2 (mem_union_right _
      (mem_biUnion.mpr ⟨v,vm,(mem_inter.mp hx).1⟩))
  have no : v ∉ A := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
    exact fun m => (mem_sdiff.mp (mem_inter.mp hx).2).2
      (mem_biUnion.mpr ⟨v,m,(mem_inter.mp hx).1⟩)
  let B := insert v A
  have ab : A ⊆ B := subset_insert ..
  have nm := nb_mono (G := G) ab
  have grow (S : Finset V) (s : K ⊆ S) :
      (nb G A ∩ S).card + K.card ≤ (nb G B ∩ S).card := by
    have dis : Disjoint (nb G A ∩ S) K := Finset.disjoint_right.mpr fun x hx m =>
      (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp m).1
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (inter_subset_inter nm Subset.rfl)
      (fun x hx => mem_inter.mpr ⟨mem_biUnion.mpr
        ⟨v,mem_insert_self ..,(mem_inter.mp hx).1⟩,s hx⟩))
  have bc : B.card = A.card + 1 := card_insert_of_notMem no
  have ok : prepared G B := by
    obtain ⟨p,q,r,s⟩ := h
    refine ⟨p.trans ab,?_,?_,?_⟩
    · refine Finset.disjoint_left.mpr fun x hx m => ?_
      rcases mem_insert.mp hx with rfl|a
      · have := (mem_filter.mp m).2
        omega
      exact Finset.disjoint_left.mp q a m
    · rw [bc,show (∑ x ∈ B, G.degree x) = G.degree v + ∑ x ∈ A, G.degree x from sum_insert no]
      omega
    have := grow _ ks
    have := grow _ kt
    have j : (nb G A ∩ roots G).card ≤ (nb G B ∩ roots G).card :=
      card_le_card (inter_subset_inter nm Subset.rfl)
    have k : ((short G \ nb G B) ∩ nb G (leaves G univ)).card ≤
        ((short G \ nb G A) ∩ nb G (leaves G univ)).card :=
      card_le_card (inter_subset_inter (sdiff_subset_sdiff Subset.rfl nm) Subset.rfl)
    omega
  have := mx B (mem_filter.mpr ⟨mem_univ _,ok⟩)
  omega


lemma prepared_budget (pos : ∀ v, 0 < G.degree v) (h : prepared G A)
    (H : Finset V) (eq : nb G A = H) :
    leaves G univ ⊆ H ∧
    12 * A.card + (H ∩ short G).card + ((short G \ H) ∩ nb G (leaves G univ)).card +
        toll G (activeHigh G H) H ≤
      3 * gain G H + 4 * (leaves G univ).card + surplus G H := by
  let L := leaves G univ
  let J := safe G H ∩ L
  let X := activeHigh G H
  obtain ⟨p,q,d,c⟩ := h
  rw [eq] at c
  have lh : L ⊆ H := by
    intro x hx
    obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj x).mp (pos x)
    rw [← eq]
    exact mem_nb.mpr ⟨w,p (mem_nb.mpr ⟨x,hx,e.symm⟩),e⟩
  refine ⟨lh,?_⟩
  have r : (H ∩ roots G).card ≤ J.card := by
    have sub : H ∩ roots G ⊆ nb G J := by
      intro v hv
      obtain ⟨m,k⟩ := mem_inter.mp hv
      obtain ⟨x,hx,e⟩ := mem_nb.mp (mem_inter.mp k).1
      exact mem_nb.mpr ⟨x,mem_inter.mpr
        ⟨mem_safe.mpr fun w f => by rw [leaf_unique hx f e.symm]; exact m,hx⟩,e⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x ∈ J, 1 := sum_le_sum fun x hx => by
        rw [card_neighborFinset_eq_degree,(mem_filter.mp (mem_inter.mp hx).2).2]
      _ = _ := by simp
  have sa : A ⊆ safe G H := by rw [← eq]; exact self_safe ..
  have sj : A ∪ J ⊆ safe G H := union_subset sa inter_subset_left
  have ds : Disjoint (A ∪ J) X := by
    refine Finset.disjoint_right.mpr fun x hx m => ?_
    obtain ⟨v,hv,e⟩ := mem_nb.mp (mem_filter.mp hx).1
    exact (mem_sdiff.mp hv).2 (mem_safe.mp (sj m) _ e)
  have aj : Disjoint A J := q.mono_right inter_subset_right
  have sk := card_le_card sj
  rw [card_union_of_disjoint aj] at sk
  have count : (∑ x ∈ A, G.degree x) + J.card + toll G X H ≤ ∑ v ∈ H, G.degree v := by
    have a : toll G (A ∪ J) H = (∑ x ∈ A, G.degree x) + J.card := by
      rw [toll_identity]
      unfold toll
      have w : (∑ x ∈ A ∪ J, (G.neighborFinset x ∩ H).card) =
          ∑ x ∈ A ∪ J, G.degree x := by
        refine sum_congr rfl fun x hx => ?_
        rw [inter_eq_left.mpr (mem_filter.mp (sj hx)).2,card_neighborFinset_eq_degree]
      rw [w,sum_union aj]
      congr 1
      exact (sum_congr (show J = J from rfl) (g := fun _ => 1)
        (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2)).trans (by simp)
    rw [← a]
    unfold toll
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    rw [← card_union_of_disjoint (ds.mono inter_subset_right inter_subset_right),
      ← card_neighborFinset_eq_degree]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have bal : (∑ v ∈ H, G.degree v) + 2 * L.card + (H ∩ twos G).card =
      3 * H.card + surplus G H := by
    have aux (x : V) : G.degree x + (if x ∈ L then 2 else 0) +
        (if x ∈ twos G then 1 else 0) = 3 + (G.degree x - 3) := by
      have := pos x
      simp only [L,leaves,twos,mem_filter,mem_univ,true_and]
      split_ifs <;> omega
    have b := sum_congr (show H = H from rfl) fun x _ => aux x
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
      filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr lh,sum_const,sum_const,
      sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at b
    unfold surplus
    omega
  unfold gain
  unfold X L at *
  omega

lemma no_counterexample (hc : G.Connected) (hn : 2 < Fintype.card V)
    (bounds : Necessary G r) : False := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  have big : 2 < G.totalDominationNumber := by
    have := bounds.low
    have := bounds.many
    omega
  have high : ∃ v, 3 ≤ G.degree v := by
    by_contra! small
    have sub : (univ : Finset V) ⊆ leaves G univ ∪ twos G := by
      intro v _
      simp only [mem_union,leaves,twos,mem_filter,mem_univ,true_and]
      have := small v
      have := pos v
      omega
    have all := (card_le_card sub).trans (card_union_le ..)
    have le := total_le (G := G) (A := univ) fun v => by
      obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj v).mp (pos v)
      exact ⟨w,mem_univ _,e⟩
    have := bounds.low
    omega
  obtain ⟨A,ha,one⟩ := saturate (prepare hc big high)
  let H := nb G A
  obtain ⟨l,bud⟩ := prepared_budget pos ha H rfl
  obtain ⟨I,a,b,P,s,c⟩ := recognize G H one
  obtain ⟨M,hm,m⟩ := ports_gain s (show nb G A = H from rfl)
  have gap := gain_gap pos bounds.gap M (l.trans hm)
  have bal : surplus G H + surplus G Hᶜ = excess G := sum_add_sum_compl H (fun v => G.degree v - 3)
  have k := card_inter_add_card_sdiff (short G) H
  rw [inter_comm] at k
  omega

end Attempt298

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open Attempt298 in
open scoped Classical in
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  classical
  by_contra! bad
  have cost := allowance h hn
  have bounds : Necessary G (if square G then 0 else 1) := by
    apply necessary h hn cost
    split at bad
    · rw [if_pos (show square G by assumption)]
      exact bad
    · rw [if_neg (show ¬ square G by assumption)]
      exact bad
  exact no_counterexample h hn bounds

end WrittenOnTheWallII.GraphConjecture298
