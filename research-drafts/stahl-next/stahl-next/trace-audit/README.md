# Four-point deletions at sixteen

Independent research note and verification programs, 25 December 2026.

The source of the note is Trace-Audit.tex. Run pdflatex twice to build it. This dated audit records the proof as of the cited revisions. See the parent handoff for later results.

## Independent checks

Run with Python 3.10 or later and a C++17 compiler. Keep assertions enabled.

```sh
python3 -B arithmetic.py
python3 -B selection.py
g++ -std=c++17 -O3 pools.cpp -o pools
./pools
```

Compare with arithmetic.log, selection.log and pools.log. The 25 unresolved four-triple rows in the selection log refer to the intermediate orientation test. The note treats these cases separately. The programs verify finite steps of the argument. The note states the mathematical inputs and proves the reductions.

## Original checks

original-replay.log records output from the repository programs. The first three Python checks and the three C++ checks are those in the verification handoff at 93372ed7. The joint selection checker comes from 9810dd2b. The log also includes the earlier projection checks. The last page of the note gives the source references. The repository programs are separate from the independent programs in this archive.

