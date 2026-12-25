#!/bin/bash
# Runs every line "NAME OPTIONS" of queue.txt that has no result in the data
# folder yet, and appends the statistics of the run to runs.jsonl.
cd "$(dirname "$0")" || exit 1
data=../../data/published_code
mkdir -p "$data/raw"
while read -r name options; do
  [ -f "$data/raw/$name.json" ] && continue
  ./ubdriver $options out="$data/raw/$name" || exit 1
  python3 ubanalyze.py "$data/raw/$name" --tag production || exit 1
done < queue.txt
python3 ubfit.py
