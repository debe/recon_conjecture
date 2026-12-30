#!/bin/bash
# wrapper: run a script of this directory with the scratch virtualenv (python-sat) and the system networkx/sympy
export PYTHONPATH=/home/db/.pyenv/versions/3.12.7/lib/python3.12/site-packages
exec /tmp/claude-1000/s/425738153279/scratchpad/venv/bin/python "$@"
