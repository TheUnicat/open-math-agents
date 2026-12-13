# Lower bound e0 ≥ −0.45330 for the spin-1/2 kagome Heisenberg antiferromagnet

`run.py` prints a closed interval `[a, b]` in exact rationals with

- **a ≈ −0.45329985** (the exact value is printed as a fraction), improving on the previous certified
  lower bound −0.454976 (Misguich and Bernu, Phys. Rev. B 71, 2005, note 29; 24-site open cluster);
- **b = −3/8**, the energy per site of singlets on a perfect dimer covering (a trivial explicit state; the contract
  allows −3/8 for a one-sided claim).

It runs with numpy only, single-threaded, in about 3 minutes and 1.4 GB. The certificate data are embedded in
`run.py` (zlib + base64 of JSON).

## The bound

For the translation-invariant cell Hamiltonian, the energy per unit cell of every translation-invariant state equals
the expectation of any cluster operator h whose translates sum to H. So e0 per cell ≥ λ_min(h). We use h on the
24-site hexagon-centred ball of the kagome lattice: the six bond classes of a cell spread over their placements in the
cluster, plus "gauge" terms on every connected shape of at most 6 sites (operators on all translates of a shape
inside the cluster that sum to zero). The gauge terms are SU(2)-invariant and symmetric under the cluster's point group.
They were optimized numerically; λ_min(h)/3 ≈ −0.449782 per site.

λ_min of a 2^24-dimensional operator is too large to verify exactly, so the certificate splits h further:
h = Σ_j h_j, with h_j on the six 18-site pieces "cluster minus six outer sites" (one orbit of the point group, chosen
so every term of h lies in at least two pieces). Then λ_min(h) ≥ Σ_j λ_min(h_j). The split is optimized (a spectral
bundle method) and symmetric, so the six pieces are relabelings of one another and only one has to be checked.

## What run.py checks (exactly)

1. Every term of the representative piece is a symmetric integer matrix (over a common denominator Den) commuting
   exactly with the total spin of its sites.
2. The terms of all six pieces, grouped by translation class (matrices put into sorted site order), sum exactly to
   S·S on each of the six bond classes of a unit cell and to 0 on every other class. So the translation sum of all
   terms is H, and e0 per cell ≥ Σ_j λ_min(h_j) = 6 λ_min(h_rep).
3. The representative piece's term set is invariant under a mirror of the piece. With SU(2) invariance, λ_min is
   attained at S^z = 0, which splits into four sectors of {1, mirror, spin flip, mirror·flip} (dimensions
   12190, 12120, 12190, 12120).
4. On each sector, B = Vᵀ(Den·h_rep − E)V in the unnormalized symmetric basis has exact integer entries below 2^52,
   and a floating-point Cholesky factorization succeeds. By Higham's backward error bound for Cholesky
   (Accuracy and Stability of Numerical Algorithms, Thm 10.3), λ_min(B) ≥ −γ_{N+1} Σ r_ij²; VᵀV is diagonal with
   entries ≥ 4, which turns this into a margin for Den·h_rep − E.

The lower end is a = 6 (E − margin) / Den / 3.

## How the data were made

The run builds the integer terms itself from the embedded data: integer coefficients in the basis P + Pᵀ of
symmetrized site permutations (exactly SU(2)-invariant), mirror pairs and the six pieces by relabeling, and the exact
rounding residual of each translation class spread equally over that class's terms. Rounding is at scale 2^25; the
largest correction per term is 3·10^-7. The numerical work behind the data (gauge optimization on a GPU, symmetry
folding, a spectral bundle method for the split) is not needed to check the bound: whatever the data, the checks
above prove it.

Found with Claude (Anthropic, via Claude Code), working with TheUnicat.
