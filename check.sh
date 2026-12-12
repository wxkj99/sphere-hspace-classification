#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Separate Agda processes release memory between the large independent proofs.
for entry in MereS7Witness Hopf/StableRecognitionBorelActualPageEvaluation \
             Hopf/ShortStableRecognition Hopf/CriticalIntegralPrimitiveValue \
             Hopf/Main MereHSpaceClassificationComplete; do
  agda --no-libraries --safe --cubical --guardedness --no-import-sorts \
    -WnoUnsupportedIndexedMatch -i src -i vendor/cubical \
    "src/$entry.agda" +RTS -N1 -M16G -A64M -RTS
done
