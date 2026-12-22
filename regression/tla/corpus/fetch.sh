#!/bin/bash
# Downloads the TLA+ corpus used for cross-checking the EBMC TLA+
# front-end.  The downloaded files are not committed (see .gitignore)
# and are not run by `make test`.
#
# Usage: regression/tla/corpus/fetch.sh
#
# The commits are pinned so that MANIFEST.md stays reproducible.

set -e

cd "$(dirname "$0")"

EXAMPLES_COMMIT=efba04f0a2b0bafea3959d7564c0a3d4019b1cea
COMMUNITY_COMMIT=debd73dfc00836b85ce6691ca6a1273c4308f68c
TLAPM_COMMIT=main
TLA2TOOLS_URL=https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar

fetch_repo()
{
  local dir=$1 url=$2 commit=$3
  if [ ! -d "$dir/.git" ]; then
    git clone -q "$url" "$dir"
  fi
  git -C "$dir" fetch -q origin "$commit" || true
  git -C "$dir" checkout -q "$commit"
}

fetch_repo examples https://github.com/tlaplus/Examples.git "$EXAMPLES_COMMIT"
fetch_repo community https://github.com/tlaplus/CommunityModules.git \
  "$COMMUNITY_COMMIT"

# The standard modules ship inside tla2tools.jar.
mkdir -p standard
if [ ! -f standard/tla2tools.jar ]; then
  curl -sSL -o standard/tla2tools.jar "$TLA2TOOLS_URL"
fi
(cd standard && unzip -o -q -j tla2tools.jar 'tla2sany/StandardModules/*.tla')

# TLAPS.tla (proof pragmas, imported by many examples) comes from tlapm.
curl -sSL -o standard/TLAPS.tla \
  "https://raw.githubusercontent.com/tlaplus/tlapm/$TLAPM_COMMIT/library/TLAPS.tla"

echo "corpus fetched into $(pwd)"
