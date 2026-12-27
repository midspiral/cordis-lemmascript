#!/usr/bin/env bash
set -euo pipefail

# Enforce zero assumes / axioms in committed Dafny proofs
! grep -En '\b(assume|axiom)\b' proofs/src/kernel.dfy proofs/spatiotemporal_laws.dfy

# Verify full spatiotemporal laws (109 VCs across kernel.dfy + spatiotemporal_laws.dfy)
dafny verify --verify-included-files proofs/spatiotemporal_laws.dfy
