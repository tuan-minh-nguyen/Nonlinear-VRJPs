# Pinned mathematical source

**Paper.** A. Collevecchio and T.-M. Nguyen, *Strongly vertex-reinforced jump
process on graphs with bounded degree* (latest revision, LaTeX source supplied
by the second author on 2026-12-13).

| File | Role |
| --- | --- |
| `main.tex` | Authoritative source for the formalization (line-addressable). |
| `mybib.bib` | Bibliography used by `main.tex`. |

## Pin

The formalization cites `paper/main.tex` by line number at the commit that adds it.

| File | SHA-256 |
| --- | --- |
| `main.tex` (this repository) | `c49446a14798383f5dab12f63270ebbd668394da814f3dcb0d38d7d9ddfd0e5e` |
| `main.tex` (as supplied) | `0f65027e7bbef146ce2f9462a5a96bf5fcd2982e1e8e1ba9dad618018f7871ac` |
| `mybib.bib` | `61cf2d90289d4abf1cbc734a452f5b4694ee5d384a3e26df1d5c6d68b2250f00` |

The only difference between the supplied `main.tex` and this copy is the
removal of trailing whitespace on 151 lines; the typeset document is unchanged.

## Building the PDF

```bash
cd paper
latexmk -pdf main.tex
```

Requires a TeX distribution with `amsart`, `newtx` and `amsaddr`
(e.g. Debian/Ubuntu `texlive-latex-extra` and `texlive-fonts-extra`).
The build gives 54 pages with no undefined references or citations.
