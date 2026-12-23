# Verification record — 23 December 2026

The release preserves every original continuation file, including the original Markdown statements, checkers, price rows and archived output files. The 28 needed sibling dependency files match their previously published all-orders source blobs. Exact Git identity and SHA-256 are recorded in `SOURCE-BLOBS.tsv`; all included payload and generated reader-guide files are covered by `SHA256SUMS`.

## Reproduce the finite computations

From this directory, using Python 3.10+ with assertions enabled:
```sh
sha256sum -c SHA256SUMS
cd stahl-next
python3 check_radius.py
python3 neighborhoods.py
python3 five.py
python3 four.py
```

The four scripts are standard-library only. The fresh independent computational replay on this date executed the exact Python source strings and numeric input files in an in-memory harness with Python assertions enabled and no filesystem writes. Imports and `Path.read_text()` for the two named price files were mapped to the corresponding exact source/input bytes, not implemented afresh or replaced by numerical approximations. All four routines exited successfully. The printed five.py and four.py output matched `five.txt` and `four.txt` byte for byte. See [the full fresh replay log](REPLAY.txt).

- Radius construction checks passed through rank eight.
- The local palette search passed for ranks two through five, including the five-subset ten-point split condition.
- The five-subset checker verifies 713 exact positive separating margins and reproduces the remaining sufficient-test frontiers. These are unresolved tests, not successful witnesses or a proof of the full size-five case.
- The four-subset checker replayed both cycle-completion checks, the integer capacity and profile calculations including 12 total two-view restorations (11 profiles at order 15 and one at order 16); all orders excluded.

These checks support the finite steps only. The full written combinatorial proof depends on the cited and linked structural results and their hypotheses. The independent audit and Lean progress in the earlier all-orders draft does not automatically carry over to this new stronger result. No new formal Lean proof or full human referee review is claimed.
