import Bagchi.Interface
import Lean

/- Run after `lake build`. Print the roots for leanexport, including private
proofs. This inspection script is outside the proof's import graph. -/

open Lean
set_option autoImplicit false

#eval show CoreM Unit from do
  let env ← getEnv
  let witness ← getConstInfo `Bagchi.explicit_witness
  let used := witness.type.getUsedConstants
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Bagchi).isPrefixOf mod then
      for n in data.constNames do
        if used.contains n then throwError "project constant {n} in the witness type"
        for ax in ← collectAxioms n do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{n} depends on {ax}"
        let info ← getConstInfo n
        if info.isUnsafe then throwError "unsafe declaration {n}"
        if info.isPartial then
          -- Lean also emits partial executable copies of recursive functions.
          unless (`_unsafe_rec).isSuffixOf n do throwError "partial declaration {n}"
        else
          IO.println n
