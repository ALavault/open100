#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=Open100/Open012Natural
sha256sum -c "$d/frozen.sha256"
sha256sum -c "$d/sources.sha256"
python3 "$d/check.py"
python3 "$d/check89.py"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build Open100.Open012Natural Open100.Open012Natural.PodoliakoBridge Open100.Open012Natural.JacobiFinal | tee "$log"
for th in formula natural_strict alexandersson89 podoliako_from_SYT \
    natural89_not_realRooted natural89_separation natural89_roots \
    natural_negative_roots natural_nonreal_roots natural_small_overhang natural_one_pair \
    natural_jacobi_cut jacobi_cut_signs jacobi_newton natural_seven_cases grid_267 grid_268 \
    graeffe_kurtz_realCount graeffe_kurtz_range \
    finite_4_4 finite_4_5 finite_4_6 finite_4_7 finite_5_5 finite_5_6 \
    first_5_6 first_6_6 first_6_7 first_6_8 first_7_7 threshold_5_6 \
    persistent_not_real natural_seven_persist persist_exact_3_17 persist_exact_4_8 \
    persist_exact_5_6 persist_exact_6_6 persist_exact_6_7 persist_exact_6_8 persist_exact_7_7 \
    natural_three_full natural_five_full natural_box natural_straight natural_sum_bound natural_sum_eleven \
    natural_sum_le_10 natural_sum_le_11_except_56 natural_counterexample_bounds \
    full_3_11 full_3_12 full_3_13 full_3_14 full_3_15 full_3_16 \
    natural_three_exact_boundary natural_a3_real_3_to_16 natural_a3_real_le_16 natural_a3_boundary \
    natural_seven_exact natural_four_thresholds natural_five_thresholds \
    natural_classification_sum_le_11 natural_ray_bounds; do
  grep -F "'Open100.Natural012.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
done
