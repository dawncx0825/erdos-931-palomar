# Erdős problem 931 in Lean 4

This is the Lean 4.36 port for Palomar verification. It has its own history
and build. The [original Lean 4.34.1 version](https://github.com/dawncx0825/jsp-000773-erdos-931-lean/tree/ca6f672c0cc866417ea855b7bd82f9da4e2d4237)
remains pinned separately. Consult the workflow for the verification result
of this revision. The earlier verification log applies only to the earlier source.

## Statement

[Erdős problem 931](https://www.erdosproblems.com/931) asks a finiteness question.
Fix natural numbers $k_1 \ge k_2 \ge 3$. Consider all pairs of natural numbers
$(n_1,n_2)$ with $n_1+k_1\le n_2$. For each pair, take the two products

$$
\prod_{i=1}^{k_1}(n_1+i) \qquad \text{and} \qquad
\prod_{j=1}^{k_2}(n_2+j).
$$

Only finitely many pairs give the same set of prime divisors. The lower
endpoints may start at 1, the lengths may coincide, and the two blocks
may be adjacent. The result concerns each fixed pair of lengths and
does not give a uniform bound or enumerate the solutions.

[Challenge.lean](Challenge.lean) states precisely the main proposition from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/931.lean#L38-L43).
Its single deliberate placeholder belongs to the comparison statement.
[Solution.lean](Solution.lean) imports the proof and applies
[`JSP773.erdos_931`](JSP773/Solution.lean) directly. The two modules
are built separately. The comparison target is `Erdos931.erdos_931`.
The additional variants in the source file are outside the scope of the comparison.

## Proof guide

The [companion manuscript](https://github.com/dawncx0825/jsp-000773-erdos-931-paper/blob/17fa50623258952901dfb6aaa0197731ce052c3d/Erdos-931.pdf)
by Xiru An presents this argument. It builds on Peilin Liu's strategy
and finite data. See [sources and credit](NOTICE.md).

1. [The reduction](JSP773/PairReduction.lean) uses radical estimates to
   confine all but finitely many solutions to a finite family of curves.
   The parametrizations lead to one or two poles. The common prime support
   condition leads to matching marked fibres. See [the assembly](JSP773/Final.lean)
   and Sections 1 and 2 of the manuscript.
2. [Equal lengths](JSP773/EqualLengths.lean) and [triples](JSP773/Triples.lean)
   exclude both types of parametrization on the diagonal. The triples case
   uses finite checks on the local expansions at marked points.
3. [Unequal lengths](JSP773/DLinksClosed.lean) combines inequalities for
   ranges of lengths and slopes with explicit rank and local checks. The
   interval arguments cover whole slope ranges. Finitely many rational
   samples would not suffice. See Appendix D, especially Theorem D.5.1.
4. [The final theorem](JSP773/Solution.lean) combines these exclusions.
   Its statement has no assumptions about the certificate generators.

## Reproduction

With elan, Git and enough memory and disk for Mathlib and the generated
proof objects, run the following from this directory.

```sh
lake exe cache get
lake build Challenge
LEAN_NUM_THREADS=2 lake build Solution
lake env lean Audit.lean
```

The generated certificates make this a large CPU and memory workload.
The [workflow](.github/workflows/palomar.yml) requests the registry's
full mechanical checks including Comparator on the exact commit.

## Compact witnesses

The original Python scripts expanded thousands of certificates before building.
This port checks in the pivot selections, grid data and shared basis certificates.
[MakeWitness](JSP773/MakeWitness.lean) performs modular elimination over the
prime field of order 100003 at elaboration time. It emits ordinary lists
of natural numbers for a right inverse and the entrywise quotients.
[RankWitness](JSP773/RankWitness.lean) uses the same operation on projected
matrices. The proof uses the resulting values only through explicit checks
of digit bounds and product identities by Lean's kernel. The soundness arguments
are in [DCheckSound](JSP773/DCheckSound.lean) and [DRank43Thm](JSP773/DRank43Thm.lean).
No Python pre-build, large-file storage, network access during proof elaboration,
or additional decision axiom is required.

[EntLit](JSP773/EntLit.lean) expands the Appendix C table data into literal
constructor terms. The existing proofs check these tables against the
mathematical expansion. Proof-only tables and packed witnesses are marked
`noncomputable` to avoid generating executable copies. They remain transparent
for reduction in the kernel.

The [formalization record](formalization.yaml) describes human and AI contributions.
