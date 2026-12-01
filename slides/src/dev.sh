#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# Live-edit the paralever slides.
#
#   bash slides/src/dev.sh
#
# Watches slides/src/*.lean and *.css; on every save it re-runs `lake -q exe slides`,
# and a browser-sync server auto-reloads the page in your browser.
#
# Notes
#   * CSS edits (lean.css / paralever.css) are cheap — the theme is read at
#     runtime, so no Lean is recompiled; the rebuild is ~1-2s.
#   * Content edits (main/Slides.lean, isp/IspSlides.lean) recompile that deck's
#     module (a few seconds) — inherent to a compiled-Lean deck, not something a
#     watcher removes.
#   * The sources are `slides/src/`; the generated decks are `slides/` beside it,
#     which is the server's root, so `/` is the hand-written deck list and each
#     deck is one folder below it. The watcher never sees the output, so a
#     rebuild cannot retrigger itself.
#   * A failed build leaves the last good page up; fix the error and save again.
#   * Ctrl-C stops both the watcher and the server.
# ---------------------------------------------------------------------------
set -uo pipefail

# repo root = two levels up from this script (slides/src/dev.sh)
cd "$(dirname "$(readlink -f "$0")")/../.."

OUT="slides"
SRC="slides/src"
PORT="${PORT:-3000}"

DECK="${1:-}"
case "$DECK" in
  ""|main|isp) ;;
  *) echo "usage: bash dev.sh [main|isp]"; exit 2 ;;
esac

# Lake 4.36 prints "`Task.get` called from a `(sync := true)` task" plus a 20-line C
# backtrace for every job it runs. It comes from Lake's own `Lake.Module.computeExportInfo`
# (Lake/Build/Module.lean:529 awaits twice inside a `mapM (sync := true)`), not from
# anything here, and it is harmless to the build.
#
# It is not harmless to the *trace files*. Lake stores each job's log inside that job's
# `.trace` and replays a cached log into whatever job reads it later
# (`SavedTrace.replayIfUpToDate`, Lake/Build/Common.lean:242), which then stores it again.
# So the deck's log is re-recorded with every rebuild and grows by a factor each time:
# 16 MB, then 445 MB, then 12 GB. At that size Lake can no longer read its own trace back —
# `Lean.Json.Parser.arrayCore` recurses once per array element, so a few million log
# entries overflow the stack and the build aborts.
#
# Two guards, in order:
#   * LEAN_BACKTRACE=0 drops the C backtrace, so each entry is one line instead of ~2.7 KB.
#     Lean error messages and Lake diagnostics are unaffected.
#   * prune_traces drops any trace that has grown three orders of magnitude past the ~3 KB
#     a module's trace should be. The cost is one module rebuild; the growth resets.
# `set -o pipefail` is on above, so the pipe still reports the build's exit status and
# errors and warnings pass through untouched.
prune_traces() {
  find .lake/build/lib/lean -maxdepth 1 -name '*.trace' -size +4M -print -delete 2>/dev/null |
    sed 's|.*/|  ⌫ dropped oversized Lake trace: |'
}

build_slides() {
  prune_traces
  LEAN_BACKTRACE=0 lake -q exe slides 2>&1 | grep -v \
    -e '^`Task.get` called from' \
    -e '^backtrace:$' \
    -e '^info: stdout/stderr:$' \
    -e '^/home/.*/lib/lean/lib.*\.so' \
    -e '^/lib/[a-z0-9_]*-linux-gnu/lib'
}

# An editor's Lean server for this project competes with the rebuild for cores and for the Lake
# lock, and it is far hungrier than the batch build: the deck is a *single* `#doc` command, so the
# file worker re-elaborates all 1700 lines on every keystroke and holds several generations at once.
# One window left open on IspSlides.lean reached 16 GB RSS here, and a second VS Code window had
# kept its own server alive for six days. Neither is reaped when a window is merely idle, so report
# them and let the user decide -- a build script does not kill an editor.
report_lean_servers() {
  local root; root="$PWD"
  ps -eo pid=,etimes=,rss=,args= 2>/dev/null |
    grep -F -- "$root" | grep -E 'lean --(server|worker)|lake serve' | grep -v grep |
    while read -r pid secs rss _; do
      [ "$secs" -gt 1800 ] || [ "$rss" -gt 4194304 ] || continue
      printf '  ⚠ Lean server pid %s — %s h old, %s GB. Close the deck tab or restart that window; `kill %s` drops it.\n' \
        "$pid" "$((secs / 3600))" "$((rss / 1048576))" "$pid"
    done
}

command -v inotifywait >/dev/null || { echo "need inotifywait (apt install inotify-tools)"; exit 1; }
command -v npx         >/dev/null || { echo "need node/npx for the live-reload server"; exit 1; }

report_lean_servers
echo "▶ initial build…"
build_slides || echo "  ✗ initial build failed — fix and save to retry"

# live-reload static server: serves $OUT.  It watches nothing — the rebuild
# loop below tells it when to reload, so the only inotify watch this script
# takes is inotifywait's on $SRC.
# LAN IP others on your Wi-Fi can reach (e.g. 10.x / 192.168.x)
IP=$(ip route get 8.8.8.8 2>/dev/null | grep -oP 'src \K[0-9.]+')
[ -z "$IP" ] && IP=$(hostname -I 2>/dev/null | awk '{print $1}')
[ -z "$IP" ] && IP=127.0.0.1
echo "▶ serving (first run downloads browser-sync)…"
echo "    Local:    http://localhost:$PORT"
echo "    Network:  http://$IP:$PORT   ← open on your phone / share on Wi-Fi"
echo "    Decks:    /main/index.html  (the project talk)   /isp/index.html  (ISP)"
npx --yes browser-sync start \
    --server "$OUT" --startPath /index.html \
    --no-notify --port "$PORT" &
SERVER_PID=$!

cleanup() { echo; echo "▶ stopping…"; kill "$SERVER_PID" 2>/dev/null; exit 0; }
trap cleanup INT TERM

echo "▶ watching $SRC — edit a .lean or .css file and save (Ctrl-C to stop)"
while true; do
  if ! changed=$(inotifywait -r -q -e close_write,create,moved_to --format '%w%f' "$SRC"); then
    echo "  ✗ inotifywait failed — most likely out of file watchers."
    echo "    sudo sysctl -w fs.inotify.max_user_watches=524288"
    cleanup
  fi
  case "$changed" in
    *.lean|*.css) ;;
    *) continue ;;
  esac
  echo "  ↻ $changed → rebuilding…"
  report_lean_servers
  if build_slides; then
    echo "  ✓ rebuilt"
    # a .css change is injected without losing the current slide; anything else
    # changed the generated HTML, so the page is reloaded.
    case "$changed" in
      *.css) npx --yes browser-sync reload --port "$PORT" --files "$(basename "$changed")" ;;
      *)     npx --yes browser-sync reload --port "$PORT" ;;
    esac >/dev/null 2>&1
  else
    echo "  ✗ build failed — page unchanged; fix and save again"
  fi
done
