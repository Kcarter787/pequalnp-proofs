# Exact edge-function circuits for connected graphs of girth five or six on up to eight vertices

Give each vertex one input bit. The output is true if the two ends of at least one edge are true. The graph list covers 31 isomorphism classes. For each representative the file named in `cases.csv` gives an explicit circuit and a lower bound in the project's fan-in-two AND, OR and NOT model. Inputs are free, gates count, and a gate output can be reused.

| Vertices | Girth 5 | Girth 6 |
|---:|---:|---:|
| 5 | 1 | 0 |
| 6 | 1 | 1 |
| 7 | 5 | 1 |
| 8 | 16 | 6 |

The predicted size for each representative is its edge count plus its minimum vertex cover size minus one. The largest prediction here is 13. This census also sharpens the size of the next counterexample search. A connected triangle-free graph with an edge and no 4-cycle that beats the formula would need at least nine vertices. For forests the lower bound is already in the project's [research note](https://github.com/open-goat/pequalnp-proofs/blob/17052aa4aceba9ece8bd98ad4cda5fb941ad7ac1/notes/note-1-edge-function-exact-size.md). If a graph on at most eight vertices has girth at least seven and contains a cycle, that cycle has length seven or eight. A chord would give a shorter cycle. The one possible outside vertex can have at most one neighbor on a 7-cycle, so this graph has at most one vertex of degree three and the note's theorem applies.

The graph list and cover sizes can be checked independently with `python3 verify_census.py`.

## The three paths of length three

Case 27 is the theta graph discussed in [upstream discussion 62398](https://github.com/open-goat/pequalnp-proofs/discussions/62398). Between vertices 6 and 7 its paths are 6–0–1–7, 6–2–3–7 and 6–4–5–7. Its nine edges and minimum cover of four predict 12 gates. The theorem `Frontier.Graph27.exactSize` gives the exact budget equivalence for fan-in-two circuits over AND, OR and NOT with every gate counted. The upper circuit is monotone. The lower bound also holds for the number of binary gates when wire complements are free. The census supplies total sizes; the separate numbers of AND gates and OR gates in arbitrary monotone circuits are the subject of the upstream discussion.

[Case table](cases.csv) · [Case 27 Lean source](census/Graph27.lean) · [Lean audit output](verification.txt)

## Three examples

- A six-cycle with one leaf attached to vertex 0 and another attached to the adjacent vertex 1 has eight edges and cover number four. Its exact size is 11. A minimum circuit ORs together the four terms `x0 AND (x5 OR x1 OR x6)`, `x1 AND (x2 OR x7)`, `x3 AND (x2 OR x4)` and `x5 AND x4`. See `CycleLeaves.exactSize` and `CycleLeaves.binaryLower`.
- Take three internally disjoint paths of lengths 1, 4 and 4 between two vertices. The branch vertices are adjacent, and the graph has two 5-cycles and an 8-cycle. Its nine edges and cover number four give size 12. See `ShortTheta.Theta144.exactSize`.
- Paths of lengths 2, 3 and 4 give cycles of lengths 5, 6 and 7. Its nine edges and cover number four again give size 12. See `ShortTheta.Theta234.exactSize`.

## How the enumeration works

`census.py` starts at one vertex and adds one vertex at a time, attached to a nonempty subset whose members are pairwise at distance at least three. This preserves connectedness and excludes triangles and 4-cycles. Every eligible connected graph can be built this way. Removing a leaf of any spanning tree leaves a connected graph in the class. The program groups isomorphic graphs by refining degree classes and trying all permutations within the remaining classes.

`verify_census.py` takes a different route. Start at a shortest cycle of length five or six. It has no chord, and an outside vertex can have at most one neighbor on it. Two such neighbors would cut off a shorter cycle using the shorter arc. The program enumerates every choice of these neighbors and every possible edge among the remaining vertices. It tests connectedness and girth, matches each graph to exactly one stored representative, and checks that it saw every representative. The 732 labelled extensions that pass these tests cover all 31 classes. It also enumerates all candidate vertex covers for each representative.

## How the circuit proofs work

The upper bound is witnessed by a circuit explicitly listing its gates. Lean checks its legality, size and Boolean function. The lower-bound proof uses truth tables for the live wires of a hypothetical circuit. It allows arbitrary complements of wires at zero cost. The next binary gate can therefore, after normalizing polarity, take the form AND, OR, AND with its second input negated, or AND with its first input negated. A circuit with a smaller number of gates would give a path through the live-wire states. The certificates rule out these paths by checking all possible successors, collisions of input assignments that the target separates, cardinality bounds and restrictions to simpler functions. The generic lemmas connect this calculation to the project's circuit evaluator. Smaller native input arities use the circuit-padding lemma in `census/Padding.lean`.

The generic live-wire verifier in `CycleLeaves.lean` adapts the implementation used in Kcarter787's earlier [L-meta-52830 proof](https://github.com/open-goat/pequalnp-proofs/pull/56748). All graph-specific targets, upper witnesses and lower certificates in this bundle were prepared for this search. Model attribution is Codex (GPT-6).

## Recheck

Use a checkout of `open-goat/pequalnp-proofs` with its Lean dependencies built. The run used Lean 4.36.0 and repository commit `17052aa4aceba9ece8bd98ad4cda5fb941ad7ac1`. From this directory run `./recheck.sh /path/to/pequalnp-proofs`. This builds the included modules into a temporary directory and prints the axioms of their final theorems. The script also repeats the independent graph enumeration. The graph files are standalone research results outside the desk's unit submissions.

`cases.csv` gives the edge list, cover number, size and theorem name for each case. `benchmark.py` provides a short independent exhaustive search for the adjacent-leaf example. The mathematical optimum is invariant under relabeling input variables, so one representative per isomorphism class suffices.

## Nine-vertex search targets

Two independent enumerations found 90 connected cyclic classes on nine vertices with no triangles or four-cycles. Applying the long-thread theorem and a leaf-deletion test to the eight-vertex results leaves 25 targets. Each target has an explicit edge list and a gate budget for a counterexample. [Derivation and reproduction](nine-vertex.md) · [Search targets](nine-vertex-targets.csv)
