# Building the paper

[Read the PDF](CompleteFactorisation20261216.pdf) or start at [CompleteFactorisation20261216.tex](CompleteFactorisation20261216.tex). All section files, the [bibliography](CompleteFactorisation20261216.bib) and the [paper licence](LICENSE) are in this folder. No Lean installation or external figure files are needed to typeset it.

Use pdfLaTeX and BibTeX. The build was tested with TeX Live 2026 and the Libertine fonts. A minimal installation may need the TeX Live packages `pgf` (TikZ), `libertine`, `microtype`, `fancyhdr`, `mathtools`, `enumitem`, `booktabs`, `geometry`, `amsmath`, `amsfonts`, `amscls`, `xcolor` and `hyperref`.

From the repository root, `python -B scripts/paper` compiles in a temporary directory and writes `paper/CompleteFactorisation20261216.pdf`. It checks for overfull boxes, missing glyphs, unresolved references and unused or duplicate bibliography keys.

For a manual build, from this directory run

```sh
pdflatex -no-shell-escape -halt-on-error CompleteFactorisation20261216.tex
bibtex CompleteFactorisation20261216
pdflatex -no-shell-escape -halt-on-error CompleteFactorisation20261216.tex
pdflatex -no-shell-escape -halt-on-error CompleteFactorisation20261216.tex
pdflatex -no-shell-escape -halt-on-error CompleteFactorisation20261216.tex
```

Both methods produce the same filename. TeX package versions can change pagination and PDF bytes.
