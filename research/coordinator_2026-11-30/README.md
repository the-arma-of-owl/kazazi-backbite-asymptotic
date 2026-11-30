# Experiments on the Reversal Lemma (coordinating Claude session, 30 November 2026)

These scripts use only the Python standard library.

- `bfs_twin.py h p k`: finds a shortest connection between the reversal twins in K_{h,h} (b = 2h−1, X = (0, 1, …, 2h−1), block of length k after p vertices). In the examples the walk never uses b, but it does use the second tail vertex as a target.
- `h2test.py n trials seed {bip|min}`: for random twins with a tail of length ≥ 2, finds the smallest j such that the twins connect while (c_{j+1}, …, b) stays fixed. In random edge-minimal Dirac graphs, j = 4 can be needed (n = 10). So "two tail vertices suffice" is false.
- `deep.py`: extracts such an instance. It is the n = 10 example quoted in `../astra_2026-11-30/REQUEST.md`.
- `swap_test.py n trials seed {bip|min}`: plays the game that never cuts the block (A-rotations, tail moves, swaps, target-block moves), finishing by F0 or by extraction. It fails in 114 of 300 near-bipartite instances at n = 10, 51 of 150 at n = 12, and 5 of 300 random edge-minimal Dirac graphs. The Reversal Lemma holds in all of them, so a proof must use moves that cut the block.
