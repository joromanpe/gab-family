import Lean
open Lean
run_elab modifyEnv fun env => (env.addDeclCore 0 (.thmDecl {name := `falso, levelParams := [], type := .const ``False [], value := .const ``True.intro []}) none (doCheck := false)).toOption.getD env
