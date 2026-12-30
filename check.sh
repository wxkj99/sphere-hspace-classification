#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec "${AGDA:-agda}" --no-libraries --safe --cubical --guardedness \
  --no-import-sorts -WnoUnsupportedIndexedMatch -i src -i vendor/cubical \
  src/MereHSpaceClassificationComplete.agda \
  +RTS -N1 -M2700M -A12M -F1.65 -I0 -RTS
