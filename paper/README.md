# What Survives the Proof?

**Credit Assignment in a Lean Formalization of Ramanujan's 1103 Series**

Zehao Lin · MemTensor (Shanghai) Technology Co., Ltd.

[Read the manuscript](what-survives.pdf) · [Source](main.tex) · [Replication guide](../research/trajectory/README.md)

From the repository root, run the following with Python 3.10+ and pdfLaTeX (TeX Live with Latin Modern, microtype, amsmath, amssymb, booktabs, xcolor, fancyhdr, geometry and hyperref).

~~~sh
python3 research/trajectory/analyze.py
sh paper/build.sh
~~~

The script regenerates Figure 1, embeds it into a standalone main.tex, produces .local/what-survives-arxiv.zip and compiles the same source twice. The bibliography is inline. The PDF is a preprint. No arXiv identifier has been assigned here.

The paper reports the v1.0.0 proof. The later community refactor changes the proof graph.
