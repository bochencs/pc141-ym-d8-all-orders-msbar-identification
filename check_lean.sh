#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
export PATH="$HOME/.elan/bin:$PATH"

cd "$LEAN_DIR"
echo "=== Lean toolchain ==="
lean --version | sed -E 's/, [a-z0-9_]+-[a-z0-9_]+-[a-z0-9._]+,/,/'
echo "=== Building YMD8 (warningAsError=true, zero external deps) ==="
lake clean
lake build

echo "=== Axiom audit (#print axioms) ==="
lake env lean --stdin <<'EOF'
import YMD8

#print axioms YMD8.SchemeX.cauchy_op_inverse_unique
#print axioms YMD8.SchemeX.reparamOp_comp
#print axioms YMD8.SchemeX.applyLegs_comp
#print axioms YMD8.SchemeX.schemeX_correlation_invariant
#print axioms YMD8.SchemeX.schemeX_ope_invariant
#print axioms YMD8.SchemeX.omitted_output_inverse_identity
#print axioms YMD8.SchemeX.omitted_output_inverse_order2

#print axioms YMD8.Forest.DisjointFamily.reach_to_contract
#print axioms YMD8.Forest.DisjointFamily.reach_from_contract
#print axioms YMD8.Forest.DisjointFamily.comp_dichotomy
#print axioms YMD8.Forest.DisjointFamily.graft_split
#print axioms YMD8.Forest.DisjointFamily.split_graft
#print axioms YMD8.Forest.sector_sum_bphz_identities
#print axioms YMD8.Forest.IsBridge.inherited_by_subgraph
#print axioms YMD8.Forest.bridge_counterterm_zero

#print axioms YMD8.Benchmarks.trace_SD_minus_SP_shift
#print axioms YMD8.Benchmarks.trace_two_point_coeff
#print axioms YMD8.Benchmarks.one_loop_cA_plus_cS_eq_neg_beta0
#print axioms YMD8.Benchmarks.ward_self_energy_cancels
#print axioms YMD8.Benchmarks.redundant_derivative_lift_shift
#print axioms YMD8.Benchmarks.output_schemeX_exact_cancellation
#print axioms YMD8.Benchmarks.output_omitted_inverse_false_signal
#print axioms YMD8.Benchmarks.axial_curvature_diagonal_all_axes
#print axioms YMD8.Benchmarks.chiral_projector_annihilation
#print axioms YMD8.Benchmarks.sunset_zero_mom_pole_cancels
#print axioms YMD8.Benchmarks.sunset_proper_time_finite_rational
#print axioms YMD8.Benchmarks.sunset_position_space_finite_rational
#print axioms YMD8.Benchmarks.sunset_wrong_trace_order_shift
#print axioms YMD8.Benchmarks.probes_harmonic_cancellation
EOF
echo "=== Sorry scan ==="
if grep -rn '\bsorry\b' YMD8.lean YMD8/; then
  echo "ERROR: sorry found!" >&2
  exit 1
else
  echo "OK: 0 sorry occurrences across all Lean modules."
fi
