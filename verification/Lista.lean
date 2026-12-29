import Lean
open Lean
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let m := a.head!.toName
  let env ← importModules #[{module := m}] {} 0
  let some i := env.getModuleIdx? m | throw (IO.userError "módulo")
  for n in env.header.moduleData[i]!.constNames do
    unless n.isInternalDetail || n.hasNum || n.hasMacroScopes do IO.println n
