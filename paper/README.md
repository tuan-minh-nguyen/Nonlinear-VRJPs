# Pinned mathematical source

**Paper.** A. Collevecchio and T.-M. Nguyen, *Strongly vertex-reinforced jump
process on graphs with bounded degree* (latest revision, LaTeX source supplied
by the second author on 2026-12-16).

| File | Role |
| --- | --- |
| `main.tex` | Authoritative source for the formalization (line-addressable). |
| `mybib.bib` | Bibliography used by `main.tex`. |

## Pin

The formalization cites `paper/main.tex` by line number at the commit that adds it.

| File | SHA-256 |
| --- | --- |
| `main.tex` (this repository) | `26ab282aabb70ab954edb9554e923426b1446515c535ca26887f80da0cfa4a44` |
| `main.tex` (as supplied) | `1823abd2394756acd26c5fff549770e2a55b2e660a2d02c136dac90825381276` |
| `mybib.bib` | `45c6ca54708d8ea4e99c081e52d724238f7dd16e55a756e895822c39b2aa484c` |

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
