# A 25-graph search for a nine-vertex counterexample

For a connected, triangle-free graph with no four-cycle on nine vertices, **25 isomorphism classes remain after the two exclusions below**. Each row in the shortlist gives a labelled edge list and the largest gate budget that would beat the cover construction. Six targets have a budget of 12, twelve have a budget of 13, six have a budget of 14, and one has a budget of 15. Twenty-three have girth five and two have girth six. The optima for the 25 are open in this search.

[25 targets, smallest budget first](nine-vertex-targets.csv) · [All 90 cyclic classes, with exclusion witnesses](nine-vertex.csv) · [Reproduce the classification](nine_vertex.py)

## Why 65 cyclic classes drop out

The forest result in Note 1 already covers trees. Of the 90 remaining cyclic classes, four satisfy the published long-thread hypothesis. For 61 others the table supplies a leaf whose deletion leaves the minimum cover number unchanged. The remaining eight-vertex graph is either one of the certified census cases (58 rows), or has girth at least seven and at most one branch vertex (3 rows). Its optimum is known in both situations. [Note 1, theorem parts (a), (b) and (d)](../../notes/note-1-edge-function-exact-size.md)

To see why the leaf test works, let v be the recorded leaf, H the graph after deleting v, and p its unique neighbor. The edge function depends on v: set just p to one and flip v. Pinning v to zero leaves the nonconstant edge function of H. The project's one-gate elimination theorem therefore turns a circuit of size at most s+1 for G into one of size at most s for H, after relabelling v as the last input. Consequently the optimum for G is at least the optimum for H plus one. Deleting v removes exactly one edge. If the two cover numbers agree, the cover formula also drops by exactly one. The standard cover circuit attains that size for G. [Upstream Lean theorem `gate_elim`](../../lean/PEqualNP/MetaComplexity/Helpers/Elim.lean)

## Reproduction and evidence

Run `python3 nine_vertex.py` from this directory. One enumeration adds a vertex to each eligible connected eight-vertex parent and removes duplicates by canonical labelling. A second enumeration starts from a shortest cycle of each possible length, adds the remaining vertices in all permitted ways, and checks each surviving graph against the representatives by a different isomorphism test. All 12,981 labelled extensions that passed connectedness and girth checks matched exactly one of the 90 classes, and every class appeared. Cover sizes are computed by testing all 512 vertex subsets. For each leaf row the script removes the named vertex, recomputes the cover size, and identifies the applicable eight-vertex result.

The eight-vertex circuit minima have individual Lean certificates. The nine-vertex table combines a computational graph classification with the leaf argument above. The witness budgets in the shortlist are thresholds for a future circuit search.
