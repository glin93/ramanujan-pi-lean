import Routes
import Lean
open Lean

run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    let mod := m.toString
    if mod.contains "." && !mod.startsWith "RamanujanPi." then continue
    for ci in data.constants do
      let mut uses := ci.type.getUsedConstants
      match ci with
      | .thmInfo v => uses := uses ++ v.value.getUsedConstants
      | .opaqueInfo v => uses := uses ++ v.value.getUsedConstants
      | .defnInfo v => uses := uses ++ v.value.getUsedConstants
      | _ => pure ()
      let kind := if !ci.isTheorem then "D" else if ci.type.getForallBody.isConstOf ``RamanujanPi.Formula then "F" else "T"
      IO.println s!"{mod}\t{kind}\t{ci.name}\t{String.intercalate " " (uses.toList.map Name.toString)}"
