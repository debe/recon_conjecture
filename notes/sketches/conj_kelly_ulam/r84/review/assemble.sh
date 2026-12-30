#!/bin/bash
# from lean/: frame_card.lean + Pin body + review delta
cd "$(dirname "$0")"
{ grep -v '^#print' ../r84_twin/frame_card.lean; sed '/^import/d;/^#print/d' ../r84_marking/Pin.lean; cat delta.lean.txt; } > review.lean
