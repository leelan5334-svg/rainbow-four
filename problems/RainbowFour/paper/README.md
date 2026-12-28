# Rainbow progressions and sets avoiding ternary averages

1. [Rainbow progressions on intervals and subdivided graphs](../output/pdf/punctured-progressions.pdf) · [TeX](punctured-progressions.tex)
2. [A finite construction for sets avoiding averages of three integers](../output/pdf/ternary-averages.pdf) · [TeX](ternary-averages.tex)

[Project overview](../README.md) · [Audit](../lean/Audit.lean) · [Recorded rebuild](../verification/full.txt) · [Sources and attribution](../references/README.md)

These are private working drafts dated 27 December 2026. No authors or affiliations have been assigned. AI tools assisted with the research, formalization, programs and writing. The work has not been submitted or externally reviewed. Before any public use, check attribution, the current literature, the mathematical arguments and the disclosure requirements of the intended venue.

## Results and scope

The uniform interval comparison, the equal-arm product theorem and the general subdivision theorem are formalized. All three limits for the four-arm example, the star threshold, and the 34-point witness for every length at least 64 are also checked in Lean. The Rankin-type bound for punctured progressions, including the polynomial recursion on arbitrary rational index sets and both graph applications, is formalized. The separate thin-shell estimate has a paper proof. The companion paper gives a stronger result for four terms, with exponent constant below 2.751. Its proof, including the finite grid and the transfer to graph distances, is formalized in Lean. The project has 189 audited declarations. For lengths 2 through 12 the exact values are obtained separately by exhaustive search.

## Rebuild the proof

Run the commands from the project directory containing `lean/`, `paper/` and `tools/`. The recorded run used Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3.12. The package contains the toolchain selector, dependency manifest and local proof sources. The compiler, dependencies and build caches are external.

For an existing checkout, set `RAINBOW_PROJECT` to the directory containing `.lake/packages` for the pinned project. Optionally set `RAINBOW_LEAN` to the Lean binary. Run the following command, or use `& .\verify.ps1` on Windows.

~~~text
python -B -X utf8 tools/verify.py
~~~

This checks the toolchain and all nine Git revisions, compiles each project module with warnings as errors, and inspects the output from `#print axioms`. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Use `--lean-only` to skip the finite Python checks. On a newly provisioned machine, the alternative Lake route is to enter `lean/`, retain the pinned manifest and run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`. Provisioning may require network access.

## Reproduce the finite examples

~~~text
python -B tools/check_graph.py
python -B tools/check_witness.py
python -B tools/check_averages.py
python -B tools/check_rankin.py
python -B tools/small_exact.py --end 6
~~~

The averages script checks the polynomial certificate in the Bernstein basis using exact fractions and enumerates 940 relations on three finite grids. The Rankin script enumerates 232,462 assignments at interpolation nodes and checks translated layers and an unsafe-base control. The full small search is available with `python -B tools/small_exact.py`. It needs a C compiler with `unsigned __int128` support. This auxiliary enumeration is separate from the default rebuild. The twelve-page Chinese edition uses `tools/make_pdf.py`, ReportLab, the Windows fonts named in the script and `verification/small.txt`.

## Typeset both papers

Each TeX source contains its own references. With a populated local Tectonic bundle and an existing `output/pdf/` directory, run

~~~text
tectonic -C --untrusted -o output/pdf paper/punctured-progressions.tex
tectonic -C --untrusted -o output/pdf paper/ternary-averages.tex
~~~

The `-C` flag restricts Tectonic to cached resources. Alternatively run XeLaTeX twice. Both PDFs are supplied for reading without a TeX installation.
