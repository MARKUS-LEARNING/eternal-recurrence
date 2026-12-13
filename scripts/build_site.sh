#!/bin/sh
# Assemble the GitHub Pages site in OUT_DIR (default: _site).
# The page reads the claim register and the axiom report from data/, copied here from docs/,
# so the site always shows what the repository says.
set -eu
out="${1:-_site}"
rm -rf "$out"
mkdir -p "$out/data"
cp site/index.html site/favicon.svg site/og.png "$out/"
cp docs/ClaimRegister.md docs/AxiomReport.txt "$out/data/"
touch "$out/.nojekyll"
echo "site assembled in $out"
