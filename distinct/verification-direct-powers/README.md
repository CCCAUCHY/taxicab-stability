# Referee instructions: direct positive-power proof

From an extracted **source snapshot**, on x86_64 Linux with Nix, Python 3 and GNU Coreutils, run:

    sh verification-direct-powers/verify-linux.sh --offline

Omit --offline to fetch missing signed toolchain packages only from cache.nixos.org. No private mathematical source is transmitted by these scripts. Allow approximately 15 GiB plus temporary object space. The verifier always checks the contents and official signatures of the transitive Nix closure; no skip-content flag is provided. It also requires that the complete path→NAR-hash map be identical to the packaged 82-entry inventory. The independently built status of the mathematical result must be judged from the final process exit code and full log, not the staging summary.

1. Check SHA256SUMS and the exact file and directory inventory, rejecting symlinks, hard links, special files, extra directories and missing or extra files.
2. Verify the pinned Linux Lean 4.29.0/Mathlib closure. No cached project object is permitted as an input. A conservative source preflight rejects unfinished stubs and off-project imports. This is hygiene, not a substitute for the kernel.
3. In a new empty work directory, ask Lean --src-deps to resolve the direct project graph rooted at DistinctPower.Universal. Each project module must be under DistinctPower; unused sources and unfamiliar dependencies are errors. Every source header and the resulting local graph must agree with the closed source inventory. Before each compilation, Lean --deps must name only signed dependency objects or already built local objects from this run.
4. Compile every project module serially into the empty output tree, then replay the declarations of **each** module with the pinned official leanchecker. Treat warnings about sorry/untrusted proof shortcuts as failures. Compile and kernel-replay the separate raw audit fixture. Recheck all source/harness fingerprints before reporting success. The kernel replay uses trusted imports for each module, but all its project imports are themselves checked individually; the signed Lean standard library and Mathlib are not rebuilt.
5. Never run the referee script in the editable work tree. First run checks/stage-direct-audit.py with the pathname of a **new** directory. It copies only reachable project sources and referee inputs. Staging is not certification. A local manifest gives integrity relative to its recorded digest, not an external signature or attestation of authorship or originality.

## What the raw statement tests

For every exponent k≥2 and positive frequency m, one coefficient vector v and one threshold J work for every row j≥J. There is a positive n equal to the binomial polynomial above the staircase; exactly m unordered j-element sets of strictly positive integer bases sum to n in degree k, and **every smaller integer** z has count different from m. The participants in two different sets need not be disjoint. Finiteness is tested explicitly. This independent contract is not written using the project's notion of minimum or representation in its statement. Its unchanged source prefix is pinned in PROVENANCE.md. The k=1 criteria carry separate gates, not an extension of the k≥2 existence assertion.

The checked axiom allowlist for the named endpoints is exactly propext, Classical.choice, Quot.sound. Endpoints include the direct head classification, exact increment, reflected cell, initial cell, higher-degree lift, general result, least-profile refinement, and the three distinct k=1 criteria. No per-author or third-party peer review is implied.
