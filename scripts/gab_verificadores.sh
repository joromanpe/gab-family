#!/usr/bin/env bash
# GAB · R1 y R2: pasa los módulos por todos los verificadores de Lean instalados.
# Solo lee la base congelada. Escribe en verificadores_R1_R2. 26 de diciembre de 2026.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
PROYECTO="$HOME/DODO-MATH/proyectos/collatz/COLLATZ_MAZUR_DODO_R1/proyecto"
OUT="$HOME/DODO-MATH/proyectos/gab/verificadores_R1_R2"
V="$HOME/DODO-MATH/verificadores"
EXPORTA="$V/lean4export-4.30/.lake/build/bin/lean4export"
L4L="$V/lean4lean-4.30/.lake/build/bin/lean4lean"
TC="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin"
MODULOS="GAB_N1 GAB_N2 GAB_N3 GAB_R1_criba"
EXTRA="${GAB_EXTRA:-}"
RES="$OUT/resumen.txt"; : > "$RES"
di() { echo "$*" | tee -a "$RES"; }

for f in "$EXPORTA" "$L4L" "$TC/lake" "$TC/con-leche" "$OUT/GAB_R1_criba.olean"; do
  [ -e "$f" ] || { echo "FALTA: $f"; exit 1; }
done
cd "$PROYECTO" || exit 1
RUTA="$(lake env printenv LEAN_PATH 2>/dev/null || true)"
export LEAN_PATH="${RUTA:+$RUTA:}$OUT"
en430() { lake env env LEAN_PATH="$LEAN_PATH" "$@"; }

cat > "$OUT/Lista.lean" <<'EOF'
import Lean
open Lean
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let m := a.head!.toName
  let env ← importModules #[{module := m}] {} 0
  let some i := env.getModuleIdx? m | throw (IO.userError "módulo")
  for n in env.header.moduleData[i]!.constNames do
    unless n.isInternalDetail || n.hasNum || n.hasMacroScopes do IO.println n
EOF
# Demostración falsa a propósito: todos deben rechazarla.
cat > "$OUT/Malo.lean" <<'EOF'
import Lean
open Lean
run_elab modifyEnv fun env => (env.addDeclCore 0 (.thmDecl {name := `falso, levelParams := [], type := .const ``False [], value := .const ``True.intro []}) none (doCheck := false)).toOption.getD env
EOF
en430 lean --root="$OUT" -o "$OUT/Malo.olean" "$OUT/Malo.lean" || { echo "No se pudo crear la prueba falsa"; exit 1; }

linea() { # nombre, módulo, log, texto que aparece en lake check
  if grep -q "^$4 accepts the solution" "$3"; then r=ACEPTA
  elif grep -q "^$4 rejected the solution" "$3"; then r=RECHAZA
  else r="SIN VEREDICTO"; fi
  di "$(printf '%-14s %-14s %s' "$2" "$1" "$r")"
}

di "GAB R1 y R2 · verificadores · $(date '+%Y-%m-%d %H:%M')"
for m in $MODULOS Malo; do
  if [ "$m" = Malo ]; then L=(falso); else
    en430 lean --root="$OUT" --run "$OUT/Lista.lean" "$m" > "$OUT/$m.lista" 2> "$OUT/$m.lista.err"
    mapfile -t L < "$OUT/$m.lista"
  fi
  if [ "${#L[@]}" -eq 0 ]; then di "$m: lista vacía, no se verifica"; continue; fi
  if ! en430 "$EXPORTA" "$m" -- "${L[@]}" > "$OUT/$m.ndjson" 2> "$OUT/$m.exporta.err"; then
    di "$m: no se pudo exportar"; continue; fi
  echo "... $m: ${#L[@]} nombres. Puede tardar unos minutos"
  LOG="$OUT/$m.lake_check.log"
  # Desde OUT: aquí no hay proyecto y solo se lee el archivo exportado.
  (cd "$OUT" && env -u LEAN_PATH PATH="$TC:$PATH" "$TC/lake" check --from-export "$OUT/$m.ndjson" --paranoid $EXTRA) > "$LOG" 2>&1
  if [ "$m" != Malo ]; then
    n=$(sed -n 's/^con-leche: accepted \([0-9]*\) declarations.*/\1/p' "$LOG")
    di "$m: ${#L[@]} nombres, ${n:-0} declaraciones. $(grep -m1 '^Uses' "$LOG")"
  fi
  linea "Lean 4.37"     "$m" "$LOG" "Lean default kernel"
  linea "Lean Paranoid" "$m" "$LOG" "Lean paranoid kernel"
  linea "Nanoda"        "$m" "$LOG" "nanoda kernel"
  linea "ConLeche"      "$m" "$LOG" "con-leche kernel"
  linea "ConRon"        "$m" "$LOG" "con-ron kernel"
  # Lean4Lean: la versión 4.37 no entiende Lean 4.30, se usa la 4.30.
  G="$OUT/$m.lean4lean.log"; nota=""
  (en430 "$L4L" "$m") > "$G" 2>&1; c=$?
  if [ $c -gt 1 ] && [ "$m" != GAB_N1 ]; then
    nota=" (se cerró mal, repetido con --fresh)"
    (en430 "$L4L" --fresh "$m") > "$G" 2>&1; c=$?
  fi
  if [ $c -eq 0 ] && grep -q '^checked [1-9]' "$G"; then r="ACEPTA$nota"
  elif [ $c -eq 1 ] && grep -q 'found a problem' "$G" && ! grep -q 'incompatible header' "$G"; then r="RECHAZA$nota"
  else r="SIN VEREDICTO, código $c"; fi
  di "$(printf '%-14s %-14s %s' "$m" "Lean4Lean 4.30" "$r")"
done
A=$(grep -v '^Malo' "$RES" | grep -c ' ACEPTA'); R=$(grep '^Malo' "$RES" | grep -c 'RECHAZA')
di "Módulos aceptados: $A de 24 comprobaciones (4 módulos x 6 verificadores)"
di "Prueba falsa rechazada por: $R de 6"
(cd "$OUT" && sha256sum GAB_*.olean GAB_*.ndjson *.log > SHA256SUMS_verificadores)
