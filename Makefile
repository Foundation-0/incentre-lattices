# Incentre lattice: replay every checked result.
#   make verify          run every verifier, rewrite each results/*/certificate.json, then check that
#                        certificates/ and commitment/ still match (about 6 minutes)
#   make verify-fast     the quick targets only (about 30 seconds)
#   make certificates    verify, then regenerate certificates/selected-results.json,
#                        certificates/SHA256SUMS and commitment/ (run this after a deliberate change)
#   make verify-<result> one result: rigidity, radius-ratio, cab6, fold2d, fold3d, fold-cp, fold-exact, fold-m1, fold-continuous,
#                        fold-continuous-hand, fold-tests
#   make verify-certificates-tests
#                        certificate-index and checksum-manifest regression tests
#   make check-hashes    certificate-index tests and hash checks only (no replay)
#   make lean            optional Lean check (not part of verify)
#   make clean           remove __pycache__
# Setup: python -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
# After `make verify`, `git diff --exit-code -- results certificates commitment` must be empty, and so must
#   `git status --porcelain --untracked-files=all -- results certificates commitment` (git diff ignores untracked files).
# All finite checks are labelled as such; see docs/audit.md for what each target does and does not show.

PY ?= python3

# One BLAS thread: multi-threaded reductions round differently from run to run and machine to machine.
export OPENBLAS_NUM_THREADS = 1
export OMP_NUM_THREADS = 1

FAST = verify-certificates-tests verify-rigidity verify-radius-ratio verify-cab6 verify-fold2d verify-fold-tests verify-fold-continuous verify-fold-continuous-hand
SLOW = verify-fold3d verify-fold-cp verify-fold-exact verify-fold-m1   # fold3d about 1 minute; fold-cp about 3 minutes (independent checker interpolates 9 interior sub-states per step); fold-exact about 30 seconds; fold-m1 about 10 seconds

.PHONY: verify verify-fast certificates check-hashes clean help lean $(FAST) $(SLOW)

help:
	@sed -n '2,17p' Makefile

verify: $(FAST) $(SLOW)
	$(PY) tools/build_certificates.py --check
	$(PY) tools/sha256check.py certificates/SHA256SUMS
	$(PY) tools/sha256check.py commitment/SHA256SUMS

verify-fast: $(FAST)

certificates: $(FAST) $(SLOW)
	$(PY) tools/build_certificates.py --write
	$(PY) tools/sha256check.py certificates/SHA256SUMS
	$(PY) tools/sha256check.py commitment/SHA256SUMS

check-hashes: verify-certificates-tests
	$(PY) tools/build_certificates.py --check
	$(PY) tools/sha256check.py certificates/SHA256SUMS
	$(PY) tools/sha256check.py commitment/SHA256SUMS

verify-certificates-tests:  # standard-library regression tests; in-memory filesystem or a temporary directory only
	$(PY) -B tools/test_build_certificates.py
	$(PY) -B tools/test_sha256check.py

verify-rigidity:
	$(PY) results/rigidity-nd/verify.py

verify-radius-ratio:
	$(PY) results/radius-ratio/verify.py

verify-cab6:
	$(PY) results/cab6-packing/verify.py

verify-fold2d:
	$(PY) results/fold-2d/verify.py

verify-fold3d:   # slow
	$(PY) results/fold-3d-cubic/verify.py

verify-fold-cp:  # slow: runs both checkers on the hcp path and on the fcc extension; the second checker and the path generator are hash-locked
	$(PY) tools/sha256check.py results/fold-close-packing/checkers.sha256 results/fold-close-packing --expect chk_independent.py make_fcc_path.py
	$(PY) tools/sha256check.py autoresearch-fold/verify.sha256 autoresearch-fold --expect verify.py
	$(PY) results/fold-close-packing/verify.py

verify-fold-exact:  # exact (integer) closed forms of the hcp and fcc end states
	$(PY) results/fold-end-exact/verify.py

verify-fold-m1:  # m = 1 paths to hcp and fcc (both checkers, exact end states, monotone fcc path); both checkers are hash-locked
	$(PY) tools/sha256check.py results/fold-close-packing/checkers.sha256 results/fold-close-packing --expect chk_independent.py make_fcc_path.py
	$(PY) tools/sha256check.py autoresearch-fold/verify.sha256 autoresearch-fold --expect verify.py
	$(PY) results/fold-m1/verify.py

verify-fold-continuous:  # exact all-parameter certificate; standard library only
	$(PY) results/fold-continuous-fcc/verify.py

verify-fold-continuous-hand:  # sympy identity check of the written proof HAND-PROOF.md; replayed, not hashed into the certificate
	$(PY) results/fold-continuous-fcc/hand_proof_check.py

verify-fold-tests:  # the locked checker's own unit tests, and its hash lock
	$(PY) tools/sha256check.py autoresearch-fold/verify.sha256 autoresearch-fold --expect verify.py
	$(PY) -B autoresearch-fold/test_verify.py

clean:
	find . -name __pycache__ -type d -prune -exec rm -rf {} +

lean:  # optional: needs Lean 4 on PATH (CI uses v4.36.0); not part of `make verify`
	lean formal/Arithmetic.lean
	lean formal/KappaKernel.lean
