#set document(title: "One literal transfers two Resolution lengths to minimally unsatisfiable formulas", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold")[One literal transfers two Resolution lengths \ to minimally unsatisfiable formulas]

Daniel Berlin#footnote[The cut-budget implications and minimality argument are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/minimal-neighbors")[github.com/dberlin/random-agent-research/tree/main/minimal-neighbors].] \
19 December 2026]

*Abstract.* Given any two unsatisfiable CNFs, we construct two minimally unsatisfiable CNFs differing in one literal. If the inputs have $L$ clauses and literal occurrences in total, each output has at most $9L+2$ literals. Its shortest Resolution refutation is at least as long as that of the corresponding input and at most $6L$ steps longer. Earlier selector constructions give witnesses for individual deletions. We determine exactly how many corresponding clauses must be deleted before the sets of satisfying assignments differ: the smaller of the two minimum violation counts of the inputs. In particular, linear and exponential refutation lengths can coexist with identical model sets after every deletion of up to any fixed number of clauses.

= The first visible difference

Deleting any clause of a minimally unsatisfiable formula produces a satisfiable formula. Knowing one satisfying assignment for each deletion gives more information than knowing minimality. Suppose instead that we know _every_ satisfying assignment for every deletion of up to $k$ clauses. Can two formulas agree on all these data yet differ sharply in refutation length, even if only one literal has changed?

Write $H_0,H_1$ for unsatisfiable CNFs on a common variable universe. Their variables may overlap arbitrarily. Each clause is a finite set of literals containing no complementary pair; the empty clause is allowed. We index the two families together by $i in I$, writing $C_i$ for a clause and $b_i in {0,1}$ for its side. Put
$ L = sum_(i in I) (1 + |C_i|), quad d_b = min_alpha |{ i : b_i = b, alpha ⊭ C_i }|. $
Repeated occurrences count toward $L$ and $d_b$, but give no extra power in a proof. Let $R$ count binary Resolution inferences in a shortest DAG refutation, with axioms and weakening free. Count formula size by literal occurrences.

*Theorem.* There is a common CNF $K$ and a clause $S_b$ whose only dependence on $b$ is one positive literal, such that $G_b = K and S_b$ is minimally unsatisfiable, has size at most $9L+2$, and satisfies
$ R(H_b) <= R(G_b) <= R(H_b) + 6L quad (b = 0,1). $
The least number of corresponding clauses one must delete to obtain different model sets is $min(d_0,d_1)$.

The edited clauses correspond to each other; the rest correspond by identity. Deleting the edited clauses makes both remainders identical. Thus only deletions within $K$ can distinguish the formulas. The sets being compared are literal sets of assignments on the same variables, without projection or renaming.

= The construction

Take fresh variables $x_0,x_1,z$ and a private $v_i$ for each index. Abbreviate $D_i = not x_(b_i) or C_i$. The common clauses are
$ A_i &= v_i or D_i, & E_i &= not v_i or z, \
  B_(i,ell) &= not z or v_i or not ell quad (ell in D_i), & T &= not z or ⋁_(i in I) not v_i. $
Complete the formula with the clause
$ S_b = x_b or ⋁_(i in I) v_i. $
Only $T$ and $S_b$ need unbounded width for bounded-width inputs. If $m=|I|$, the $A$ clauses cost $L+m$ literals, the tests $B$ cost $3L$, the links $E$ cost $2m$, and the last two clauses cost $2m+2$. This gives the stated bound since $m <= L$.

When $z=1$, clause $T$ demands some $v_i=0$. At such a row, $A_i$ demands a true literal in $D_i$, while its tests forbid every one. Hence $z=0$. Now the links force all $v_i=0$, so $S_b$ forces $x_b=1$ and the $A$ clauses on side $b$ require a model of $H_b$.

*Minimality.* The two settings of $z$ serve different purposes. With $z=0$, all tests and $T$ hold. Set both $x$'s to zero, so every $D_i$ holds. If $S_b$ is deleted, take all $v_i=0$; if $E_i$ is deleted, take just $v_i=1$ and all other marks zero.

With $z=1$, every link holds. Deleting $T$ permits all marks to be one. For a deletion within row $i$, set just $v_i=0$ and all other marks to one. There is another row since each input is unsatisfiable, so both edited clauses hold. If $A_i$ was deleted, falsify all of $D_i$. If $B_(i,ell)$ was deleted, make $ell$ the only true literal there. Both choices exist since $D_i$ contains no complementary pair. The remaining rows impose no conditions. This proves minimality for each side, including when distinct indices carry the same input clause.

= Exact deletion distance

Fix any budget $k$. Suppose some assignment satisfies the surviving common clauses and distinguishes the two edited clauses. Every $v_i$ must be zero, and exactly one $x_b$ is true. For each false $C_i$ on this side, $A_i$ is false and must have been deleted. These are distinct clauses because each contains its own private mark. Thus at least $d_b$ deletions were made. The argument does not assume that the assignment respects the links or that $T$ survives.

Conversely, choose either side $b$ and an assignment violating at most $k$ of its clauses. Delete precisely the corresponding $A_i$. Set $z$ and all marks to zero, set $x_b=1$ and $x_(1-b)=0$, and keep the original assignment. All surviving common clauses hold and only $S_b$ holds among the two edited clauses. This gives the converse for every budget and proves the distance formula.

For example, repeat each input clause $k+1$ times before the construction. Every set of at most $k$ corresponding deletions now leaves identical model sets. This costs a factor $k+1$ in size; the proof lengths of the inputs themselves have not changed. More generally, inputs with a positive minimum fraction of violations and bounded average width give a distance linear in output size, without repetition.

= Resolution cost

*Lower bound.* Fix all marks and $z$ to zero and fix $x_b=1$, $x_(1-b)=0$. The surviving clauses are precisely $H_b$. Restrict each line of a refutation. A true line can be dropped. For a surviving conclusion, an unset pivot still permits the cut; for a fixed pivot the parent whose pivot literal is false suffices by weakening. No inference is duplicated.

*Upper bound.* For each $i$, resolve $A_i$ against its tests, once for each literal of $D_i$. The result is $v_i or not z$. This costs $L$ cuts in total. Resolve these clauses into $T$ to derive $not z$, then use each link to derive $not v_i$. This costs $2m$ more cuts. The negative units strip $S_b$ to $x_b$ in $m$ cuts and strip all $A_i$ to $D_i$ in another $m$. At most $m$ cuts with $x_b$ recover $H_b$. Reuse these lines and append an input refutation. The extra cost is at most $L+5m <= 6L$. This finishes the proof.

#pagebreak(weak: true)
= What the deletion data miss

For a fixed deletion budget $k$, take a contradictory pair of units on one side and a bounded-degree expander Tseitin contradiction on the other. Repeat each input clause $k+1$ times. With $n$ vertices on the expander side, both outputs have size $O_k(n)$. The unit pair needs one cut, so the first output has a linear refutation. The exponential Resolution lower bound for the second input \[4\] survives unchanged, although the outputs have identical model sets after every deletion within budget.

In this example the threshold is exactly $k+1$: the unit pair always loses one clause before repetition. At the threshold, deleting just the rows corresponding to the copies of that false unit already distinguishes the formulas. The exponential bound is an external application, not a hypothesis of the transfer theorem.

= Relation to earlier work

Papadimitriou and Wolfe \[1\] use selectors to make clauses critical. The construction reproduced by Burjons et al. \[2, Appendix C\] gives explicit witnesses for individual deletions; the all-other-selector disjunctions and pairwise exclusions there cost quadratic size. Berkholz and Micun \[3, §4\] give a different linear construction with private controls for a lift from satisfiable formulas to structured-circuit proof systems. Their implication chain yields a short Resolution refutation independently of the input. Here the tests make each row indispensable in one setting of $z$; the other setting preserves an arbitrary input under restriction. The result concerns the combination of linear size, two independent Resolution costs and exact equality of entire deletion model sets below a sharp threshold.

*Formal statement.* In `Neighbors.lean`, `Input.minimal_neighbors` gives both cut-budget implications, minimality, the literal bound and the equivalence for every deletion budget. `Pair.lean` defines the clauses and the distinguishing predicate. `Resolution.lean` represents a DAG by successive pools of reusable clauses. A cut adds $C$ when the pool contains subclauses of $C or ell$ and $C or not ell$. This is binary Resolution with free weakening: pad the parents to the common remainder, or just weaken one parent if the pivot already occurs there. Conversely an ordinary resolvent is obtained by taking the union of the two remainders. Copying, forgetting and weakening cost zero.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "C. H. Papadimitriou and D. Wolfe.", "The complexity of facets resolved. JCSS, 1988.", "https://doi.org/10.1016/0022-0000(88)90042-6")
#refitem(2, "E. Burjons, F. Frei, E. Hemaspaandra, D. Komm and D. Wehner.", "Finding Optimal Solutions With Neighborly Help. Version 2, 2019.", "https://arxiv.org/abs/1906.10078v2")
#refitem(3, "C. Berkholz and M. Micun.", "Proof Systems Based on Structured Circuits. SAT, 2026.", "https://doi.org/10.4230/LIPIcs.SAT.2026.6")
#refitem(4, "E. Ben-Sasson and A. Wigderson.", "Short proofs are narrow—Resolution made simple. JACM, 2001.", "https://doi.org/10.1145/375827.375835")
