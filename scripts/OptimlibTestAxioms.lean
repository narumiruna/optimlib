module

import Lean.Elab.Command
import all Lean.Util.CollectAxioms

open Lean Elab Command

namespace OptimlibTestAxioms

local instance : Inhabited CollectAxioms.State := ⟨{}⟩

builtin_initialize cache : EnvExtension CollectAxioms.State ←
  registerEnvExtension (pure default) (asyncMode := .local)

@[builtin_command_elab Lean.Parser.Command.printAxioms]
def printAxioms : CommandElab
  | `(#print%$tk axioms $id) => withRef tk do
    if (← getEnv).header.isModule then throwUnsupportedSyntax
    let names ← liftCoreM <| realizeGlobalConstWithInfos id
    let env ← getEnv
    let (results, state) := ((names.mapM CollectAxioms.collectAndGet).run { env }).run
      (cache.getState env)
    if results.any (!·.unresolved.isEmpty) then throwUnsupportedSyntax
    modifyEnv fun env => cache.setState env state
    for name in names, result in results do
      if result.axioms.isEmpty then
        logInfo m!"'{name}' does not depend on any axioms"
      else
        logInfo m!"'{name}' depends on axioms: {result.axioms.map MessageData.ofConstName |>.toList}"
  | _ => throwUnsupportedSyntax

end OptimlibTestAxioms
