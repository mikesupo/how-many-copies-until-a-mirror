# How Many Copies Until a Mirror?

**Michael S. Moniz** · Solo Artificial Intelligence Laboratory (S.A.I.L.)  
Preprint v1.0 · 18 December 2026 · Not peer reviewed  
[Zenodo record and downloads](https://doi.org/10.5281/zenodo.25392973) · [ORCID](https://orcid.org/0009-0002-7869-5183)

Start with two 2s and eight 21s. Add copies of 19. A mirror first becomes possible on the ninth addition. Even the more permissive free order fails through the eighth. For any starting list of ten positive lengths, if interlacing ever succeeds, nine additions suffice.

The preprint proves a sharper bound that accounts for multiplicities. It also describes a replacement that can erase an arbitrarily long finite wait, and gives an exact formula for two distinct replacement costs.

## Reproduce the checks

Extract the ZIP or clone this repository. Use Python 3.10 or later and Lean 4.19.0 with its standard library. No mathlib or third-party Python packages are required. From the folder containing `verify.py`, run

```sh
python -I verify.py --lean /path/to/lean
```

On Windows, supply the path to `lean.exe`. If Lean 4.19.0 is on your PATH, `python -I verify.py` suffices. For just the Python checks use `python -I verify.py --python-only`.

The runner checks file hashes, then copies each program to its own temporary directory, runs it and compares its output with the corresponding `.expected.txt` file. Use LF line endings to reproduce the file hashes. The runner makes no network requests. With elan, install the pinned toolchain before working offline.

## What the checks establish

| File | Scope |
| --- | --- |
| [Paper](SAIL_Waiting_Times_v1_0.pdf) and [plain text](Manuscript.txt) | The proofs, including the reduction to signed counts and the construction attaining the bound. |
| [Threshold.py](Threshold.py) | Recursive decisions, witnesses for the two examples on page 10, constructions, bounds and endpoint tests. |
| [Independent.py](Independent.py) | A second implementation with state sweeps, a meet-in-the-middle method and signed-list comparisons. |
| [MirrorDeadline.lean](MirrorDeadline.lean) | Integer mirror bound and sharp families. |
| [TwoCosts.lean](TwoCosts.lean) | The two endpoint criteria for the signed integer minimum in Corollary 8. |
| [Probe.lean](Probe.lean) | Five additional examples using the endpoint criteria. |

The page 10 exclusions are computer-assisted. The general arguments about orders and the reduction in Theorem 7 are mathematical proofs in the paper. The Lean files formalize selected results. The general case of three or more distinct costs remains open here.

## Credit and reuse

Michael S. Moniz, *How Many Copies Until a Mirror?* (2026), v1.0, [doi:10.5281/zenodo.25392973](https://doi.org/10.5281/zenodo.25392973). See page 12 for the roles of ChatGPT (Astra) and Claude. Claude supplied the separate implementation and probe examples.

The PDF and its text are © 2026 Michael S. Moniz under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Code and accompanying verification materials are distributed under [Apache 2.0](LICENSE).
