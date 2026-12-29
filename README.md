# A greedy permutation and its even runs

**Every positive integer occurs exactly once in [OEIS A382822](https://oeis.org/A382822).**
For every positive integer $L$, the value $2^L$ starts a block of exactly $L$
even terms, with an odd term on each side.

The single compared theorem is
[`OEIS.a382822` in Challenge.lean](Challenge.lean#L255).
It contains the complete recurrence and conclusions in its type.
[Solution.lean](Solution.lean#L59) proves the same statement by a different route.
Both files contain full proofs. They are separate modules and must be inspected
in separate Lean environments because they declare the same theorem name.

## The recurrence

Enrique Navarrete's entry starts with $a(1)=1$. At each step, the history
includes the current term and every earlier term.

* After an odd term, choose the smallest **positive even** integer absent from the history.
* After $2t$, choose $t$ if the history does not contain $t$.
* Otherwise, after $2t$, choose $3t$. This branch makes **no** test of whether
  $3t$ has already appeared. Proving that it is always new is part of the problem.

The positivity convention agrees with James C. McMahon's program and
[table](https://oeis.org/A382822/b382822.txt) in
[revision 35](https://github.com/oeis/oeisdata/blob/30c383550c8059b1712df8e32827d3b203765933/seq/A382/A382822.seq).
For example, after $4$ the half $2$ has occurred, so the next term is $6$.
After $10$ the half $5$ is new and is taken directly.

The entry mentions six as an apparent upper bound on the length of even runs.
The table already gives a counterexample at positions 124 through 132.

| Preceding odd term | Seven even terms starting at position 125 | Following odd term |
| ---: | :--- | ---: |
| 93 | 128, 192, 288, 432, 648, 972, 1458 | 2187 |

The theorem explains what happens for **all** lengths. As a separate check
of the interpretation, an implementation of the three branches reproduced
all 10,000 tabulated terms. The proofs use no table or numerical cutoff.

## Reading the theorem

Lean uses functions on natural numbers. The formal sequence has a padding
value $a(0)=0$ solely to fix a unique total function. The recurrence uses
$b(i)=a(i+1)$, so `used n x` ranges over $a(1),\ldots,a(n+1)$.
Zero never enters that history. The predicate `follows` in the statement
specifies the initial values and the three branches above.

The theorem constructs a witness and proves that **every** function obeying
the same rule equals that witness. It separately proves positivity at all
positive indices, injectivity on those indices, and attainment of every
positive integer. The last conjunct supplies an odd predecessor at index $i$,
the value $2^L$ at $i+1$, even entries at $i+1+j$ for $0\le j<L$, and an odd
entry at $i+1+L$. The separate OEIS observation on fixed points is outside
this comparison.

## Two proofs

**Direct proof.** [Challenge.lean](Challenge.lean) is self-contained.
It ports the direct argument from the earlier project file `A382822.lean`
into the Challenge itself. Its only import is Lean's implicit `Init`, in
accordance with [Palomar’s dependency rule](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#24-dependencies).
An even integer larger than every entry of a finite history is always free.
Descent gives a least free even integer, so recursion constructs the sequence.
Induction on the shared prefix proves uniqueness.

The [history invariant](Challenge.lean#L92) says that whenever $4r$ or $3r$
occurs, $2r$ has appeared earlier. The delicate case is a fallback that
produces a multiple of four. Write it as $12s$. Its predecessor $8s$ had
an earlier $4s$, which in turn had an earlier $2s$. So the step from $4s$
gave $6s$, exactly the required half of $12s$. A repeated fallback $3t$
would now force an earlier occurrence of the current $2t$. The induction
excludes this together with all other repetitions.

Each step from an even term removes exactly one factor of two, since the
optional multiplier is odd.
This brings the sequence back to an odd term. Successive greedy choices
strictly increase, so every positive even value is eventually used. Once
$2x$ occurs, $x$ has appeared by the following step. Finally, for $L>0$
the value $2^L$ cannot be a triple, and the invariant prevents its arrival
by halving a multiple of four. It therefore starts an entire even block.

**Proof by classification.** [GreedyDivision.lean](GreedyDivision.lean)
starts at 1 and replaces the even numbers by the multiples of an integer
$B\ge 2$. At a nonmultiple it selects the least unused positive multiple.
At $Bt$ it takes $t$ if new and otherwise uses a fallback $F(t)$.
For $F(t)=dt$ with integer $d\ge 1$,
[`multiplier_classification`](GreedyDivision.lean#L693) proves

$$
\text{permutation}\quad\Longleftrightarrow\quad
B<d\quad\text{and}\quad
\nexists\,r,s\ge 1\ \text{with}\ d^r=B^s.
$$

The classification separates two ways a greedy rule can fail to give
a permutation. For $B=3,d=2$ every positive integer occurs, yet the
prefix $1,3,2,6,4,9,6$ already contains a repetition. For $B=2,d=4$
the sequence is $1,2,4,8,16,\ldots$. Each half has already occurred,
so the fallback keeps doubling the current value. The terms are distinct
and miss every odd number greater than one.

The Lean proof separates the two questions.

1. For a positive fallback satisfying $F(Bt)=BF(t)$ on positive inputs,
   [coverage](GreedyDivision.lean#L529) fails exactly when
   $F^{\circ r}(x)=B^s x$ for some $x>0$ and $1\le r\le s$.
   On a tail of multiples, $k$ steps give
   $B^k a(p+k)=F^{\circ e}(a(p))$ with $e\le k$.
   Without such an equality of an iterate and a scaled starting value,
   the tail has no repetitions, hence eventually exceeds any fixed bound.
   A sufficiently late fallback would have to reuse a quotient from the tail
   itself, producing a forbidden equality. Only divisions could then remain,
   contradicting unbounded growth. Greedy choices thus recur and exhaust the
   multiples. Conversely, given such an equality, assumed coverage eventually
   forces a tail to stay in the set of values $B^q F^{\circ j}(x)$ with
   $0\le j<r$ and $q+j\ge r$. All are multiples of $B$, a contradiction.
2. For $d>B$, induction shows that every occurrence of $dr$ with $r>0$
   has an earlier $Br$. This prevents repetitions. For $d=B$ the first
   multiple repeats immediately. For $d<B$, coverage gives an occurrence
   of $B^2$, which is followed by $Bd$ after that value has already appeared.

[Solution.lean](Solution.lean) proves equivalence of the two rules at
$B=2,d=3$ and invokes the classification. Positive powers of three are odd,
while positive powers of two are even. For the runs, the standalone
[A382822.lean](A382822.lean) proves by induction on position that $2^L$
with $L>0$ must follow an odd term. Otherwise its predecessor would need to be
the next higher power, selected while the smaller one was still free.
It then tracks the exact power of two left after each step.

## Reproducing the checks

This repository is a standalone Lake project for **Lean 4.37.1** with no
external packages. From the project root, run `lake build` for both modules.
For the standard sandboxed comparison use a fresh checkout with Git,
Lean 4.37.1 and working Linux bubblewrap, then run

```sh
lake comparator --config comparator.json
```

[The configuration](comparator.json) selects exactly one theorem and allows
only `propext`, `Quot.sound` and `Classical.choice`. The two constructions
use classical choice to select a proved minimum. Neither proof depends on
an additional axiom. Both modules can also be inspected with
`#print axioms OEIS.a382822` after importing just one of them.

To replay each proof and its dependencies separately after `lake build`,
run the following in a POSIX shell. It leaves the two exports in the
temporary directory it prints.

```sh
(
  set -eu
  out=$(mktemp -d)
  printf '%s\n' "$out"
  for module in Challenge Solution
  do
    lake env leanexport "$module" -- OEIS.a382822 > "$out/$module.ndjson"
    lake env leanchecker --from-export "$out/$module.ndjson"
    lake env con-ron --jobs=2 --verified "$out/$module.ndjson"
  done
)
```

Local checks used Lean 4.37.1 on Windows without the Linux sandbox. A
separate build of Challenge using Lean directly, with no Lake project
imports, produced a byte-identical export under a fresh module path.
Comparator accepted both comparisons. On the full exports including
Comparator's primitive targets, the bundled `leanchecker`, `con-ron`
(verified mode), `nanoda_bin`, `con-leche` (verified mode),
`leanchecker-paranoid` and `lean4lean` all accepted both proofs.
Palomar's core notation audit printed identical theorem signatures for
the two modules. The local Verso test stopped before producing HTML.
No official [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission),
editorial review or registration has taken place.

## Sources and credit

* [OEIS A382822](https://oeis.org/A382822), Enrique Navarrete, supplies
  the question. The definition, first comment and run observation determine
  the scope of the comparison.
* [Mateusz Kwaśnicki, solution to Clark Kimberling's problem 2548★](https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv30n4.pdf#page=43),
  *Crux Mathematicorum* 30 (2004), no. 4, pp. 235 to 239, gives a related
  multiplicative independence criterion. That process tries floor division
  and otherwise multiplies the current term. Here division must be exact,
  the fallback acts on the quotient and nonmultiples trigger a greedy choice.
* [J. C. Lagarias, E. M. Rains and N. J. A. Sloane, *The EKG Sequence*](https://arxiv.org/abs/math/0204011),
  §2, Lemma 3, uses a related exhaustion argument. Its adjacency condition
  is a common divisor greater than one. Neither background theorem is assumed.

### Who did what

[Jonathan Radeck](https://github.com/JonRad2001) initiated the project,
funded the computing access and set the research priorities. He asked the
teams to look for earlier solutions and counterexamples before making any
claim, required independent checks and a complete Lean proof, and authorized
the release. He maintains the public record.

GPT-6.3 Astra in Codex developed the mathematical
arguments and Lean proofs. Claude Opus 5.6 separately cross-checked the
underlying mathematics. Gemini 4 Neon contributed preliminary research.
The two proofs share project origins. No human mathematical review or
priority claim is made. [formalization.yaml](formalization.yaml) identifies
the earlier Lean 4.33.1 sources by commit and records the roles and scope.

The public Lean 4.33.1 project contains the [original proof of A382822](https://github.com/JonRad2001/integer-sequences-lean/blob/993b6e23293d25dc609beaa2db63ef7ac7bbcf31/A382822.lean),
the [general division theorem](https://github.com/JonRad2001/integer-sequences-lean/blob/993b6e23293d25dc609beaa2db63ef7ac7bbcf31/GreedyDivision.lean) and [additional results on fixed points](https://github.com/JonRad2001/integer-sequences-lean/blob/993b6e23293d25dc609beaa2db63ef7ac7bbcf31/A382822Limit.lean).
This port is self-contained and uses only Lean 4.37.1.

The project files are licensed under [Apache-2.0](LICENSE).
