#!/usr/bin/env python3
"""r75 DET: K10 (r74/tw witness, n = 16) at the pairs of its four tau-fixed vertices, with the r74
`pin_probe` (full PC+ hypotheses).  Explicit graph only; evidence, not a result.
At (13, 14): one raw phantom, it survives the profile (prof = 1) and is rejected only by the
multiplicity / 2-card-count hypotheses (full = 0)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'r74', 'pc'))
import networkx as nx
import pin_probe
g = nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'OQ`@Wys]FByUBK?rWFp`~'))
pin_probe.probe('K10', g, pairs=[(13, 14), (12, 13), (12, 15), (14, 15), (0, 1), (0, 2)])
