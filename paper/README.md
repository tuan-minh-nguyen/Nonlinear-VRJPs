# Pinned mathematical source

**Paper.** A. Collevecchio and T.-M. Nguyen, *Strongly vertex-reinforced jump
process on graphs with bounded degree* (latest revision, LaTeX source supplied
by the second author on 2026-12-12).

| File | Role |
| --- | --- |
| `main.tex` | Authoritative source for the formalization (line-addressable). |
| `mybib.bib` | Bibliography used by `main.tex`. |

## Pin

The formalization cites `paper/main.tex` by line number at the commit that adds it.

| File | SHA-256 |
| --- | --- |
| `main.tex` (this repository) | `7b64afd0d5030604dbfdd5f76dd85e8f3b6e338337c53cee0429da6ba414b72b` |
| `main.tex` (as supplied) | `c13d04d4d0e0a6de00bde4763d038c7685db03c61aef2472d202471d94336722` |
| `mybib.bib` (unchanged) | `f1d549a53854cfee95cc0fff7857f9db95b5890932ae5c26c20947579388d0b6` |

The only difference between the supplied `main.tex` and this copy is the
removal of trailing whitespace on 149 lines; the typeset document is unchanged.

## Building the PDF

```bash
cd paper
latexmk -pdf main.tex
```

Requires a TeX distribution with `amsart`, `newtx` and `amsaddr`
(e.g. Debian/Ubuntu `texlive-latex-extra` and `texlive-fonts-extra`).
The build gives 53 pages with no undefined references or citations.
