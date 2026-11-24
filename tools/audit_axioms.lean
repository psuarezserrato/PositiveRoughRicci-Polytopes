/-
Copyright (c) 2026 Pablo Suárez-Serrato. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use;
see LICENSE.md for details.
This project is licensed under non-commercial use. If you wish to use this software in a
commercial product, service, or enterprise environment, please contact the developer to purchase
a commercial license or negotiate royalty terms.
Authored by Pablo Suárez-Serrato (November 2026).
-/
import RoughRicciPolytopes
import Checks
import Lean

open Lean Elab Command

namespace RoughRicciPolytopes.Audit

/--
Recursively eliminate unused (`decorative`) `have` and `let` bindings from an expression.
If bound variable `#0` does not occur in `body`, `val` is a decorative binding that does not
contribute to the proof term and is stripped.
-/
partial def pruneDecorativeBindings (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    if let some cached := (← get)[e]? then
      return cached
    let res ←
      match e with
      | .app f a => do
        let f' ← go f
        match f' with
        | .lam _ _ body _ =>
          if !body.hasLooseBVar 0 then
            go (body.lowerLooseBVars 1 1)
          else do
            let a' ← go a
            pure (.app f' a')
        | _ => do
          let a' ← go a
          pure (.app f' a')
      | .letE n t v b nonDep => do
        let b' ← go b
        if !b'.hasLooseBVar 0 then
          go (b'.lowerLooseBVars 1 1)
        else do
          let t' ← go t
          let v' ← go v
          pure (.letE n t' v' b' nonDep)
      | .lam n t b bi => do
        let t' ← go t
        let b' ← go b
        pure (.lam n t' b' bi)
      | .forallE n t b bi => do
        let t' ← go t
        let b' ← go b
        pure (.forallE n t' b' bi)
      | .mdata _ b =>
        go b
      | .proj s i b => do
        let b' ← go b
        pure (.proj s i b')
      | _ => pure e
    modify fun cache => cache.insert e res
    return res

/-- Extract constants referenced in the pruned proof/value body of `ci`. -/
def getPrunedValueConstants (ci : ConstantInfo) (includeType : Bool := false) :
    Array Name := Id.run do
  let mut consts : Lean.NameSet := {}
  let addExpr (e : Expr) (s : Lean.NameSet) : Lean.NameSet :=
    let pruned := pruneDecorativeBindings e
    pruned.getUsedConstants.foldl (init := s) fun acc c => acc.insert c
  if includeType then
    consts := addExpr ci.type consts
  match ci with
  | .defnInfo v   => consts := addExpr v.value consts
  | .thmInfo v    => consts := addExpr v.value consts
  | .opaqueInfo v => consts := addExpr v.value consts
  | .inductInfo v =>
    for c in v.ctors do
      consts := consts.insert c
  | _ => pure ()
  return consts.toArray

/-- Compute the transitive closure of constants genuinely used in the proof term of `root`. -/
def getProofTransitiveClosure (root : Name) (env : Environment) : Lean.NameSet := Id.run do
  let mut visited : Lean.NameSet := {}
  let some rootCi := env.find? root | return visited
  let mut queue : Array Name := getPrunedValueConstants rootCi (includeType := false)
  while !queue.isEmpty do
    let c := queue.back!
    queue := queue.pop
    if visited.contains c then
      continue
    visited := visited.insert c
    let some ci := env.find? c | continue
    let direct := getPrunedValueConstants ci (includeType := false)
    for d in direct do
      if !visited.contains d then
        queue := queue.push d
  return visited

/-- Resolve a candidate name in the environment (`RoughRicciPolytopes.*`, `TauCeti.*`, or exact). -/
def resolveDeclName (env : Environment) (raw : Name) : Option Name :=
  if env.contains raw then
    some raw
  else if env.contains (`RoughRicciPolytopes ++ raw) then
    some (`RoughRicciPolytopes ++ raw)
  else if env.contains (`Checks ++ raw) then
    some (`Checks ++ raw)
  else if env.contains (`TauCeti ++ raw) then
    some (`TauCeti ++ raw)
  else
    none

/-- Verify that every name in `required` is in the pruned proof closure of `root`. -/
def verifyWiring (env : Environment) (rootRaw : Name) (requiredRaw : List Name) :
    CommandElabM Unit := do
  let some root := resolveDeclName env rootRaw |
    throwError m!"[FAIL] #audit_wiring: root declaration '{rootRaw}' not found in environment"
  let some rootCi := env.find? root |
    throwError m!"[FAIL] #audit_wiring: root declaration '{root}' not found"

  let closure := getProofTransitiveClosure root env
  if closure.contains ``sorryAx then
    throwError m!"[FAIL] #audit_wiring: '{root}' depends on sorryAx"
  match rootCi with
  | .thmInfo v =>
    if v.value.getUsedConstants.contains ``sorryAx then
      throwError m!"[FAIL] #audit_wiring: '{root}' has direct sorryAx in proof term"
  | .defnInfo v =>
    if v.value.getUsedConstants.contains ``sorryAx then
      throwError m!"[FAIL] #audit_wiring: '{root}' has direct sorryAx in value term"
  | _ => pure ()

  let mut missing : List Name := []
  for reqRaw in requiredRaw do
    let req := (resolveDeclName env reqRaw).getD reqRaw
    if closure.contains req then
      logInfo m!"[PASS] #audit_wiring: '{root}' transitively uses '{req}'"
    else
      logError
        m!"[FAIL] #audit_wiring: '{root}' does NOT genuinely use '{req}' (missing or decorative)"
      missing := req :: missing

  if !missing.isEmpty then
    throwError
      m!"#audit_wiring FAILED for '{root}': missing {missing.length} required: {missing.reverse}"
  else
    logInfo
      m!"[OK] #audit_wiring PASSED for '{root}' ({requiredRaw.length} dependencies verified)"

syntax (name := auditWiringCmd) "#audit_wiring " ident " [" ident,* "]" : command

@[command_elab auditWiringCmd]
def elabAuditWiring : CommandElab := fun stx => do
  match stx with
  | `(#audit_wiring $rootId:ident [ $[$reqIds:ident],* ]) =>
    let env ← getEnv
    let rootName := rootId.getId
    let reqNames := reqIds.toList.map (·.getId)
    verifyWiring env rootName reqNames
  | _ => throwUnsupportedSyntax

def isAllowedAxiom (a : Name) : Bool :=
  a == ``propext || a == ``Classical.choice || a == ``Quot.sound

def isRRPModule (modName : Name) : Bool :=
  modName == `RoughRicciPolytopes || (`RoughRicciPolytopes).isPrefixOf modName ||
  modName == `Checks || (`Checks).isPrefixOf modName

def isAuditHelperName (n : Name) : Bool :=
  (`RoughRicciPolytopes.Audit).isPrefixOf n ||
    (n.toString.splitOn "RoughRicciPolytopes.Audit").length > 1 ||
    (n.toString.splitOn "auditWiringCmd").length > 1

def shouldAuditDecl (env : Environment) (n : Name) : Bool :=
  if isAuditHelperName n then
    false
  else
    match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if modName == `RoughRicciPolytopes.Audit ||
          (`RoughRicciPolytopes.Audit).isPrefixOf modName then
        false
      else
        isRRPModule modName
    | none =>
      if (`RoughRicciPolytopes).isPrefixOf n || (`Checks).isPrefixOf n ||
          (`_private).isPrefixOf n then
        true
      else
        !n.isInternal

elab "#audit_rrp_axioms" : command => do
  let env ← getEnv
  let mut auditedCount : Nat := 0
  let mut violations : Array (Name × Array Name) := #[]

  for (n, _) in env.constants.toList do
    if shouldAuditDecl env n then
      auditedCount := auditedCount + 1
      let axs ← liftCoreM (Lean.collectAxioms n)
      let bad := axs.filter (fun a => !isAllowedAxiom a)
      if !bad.isEmpty then
        violations := violations.push (n, bad)
        logError m!"[FAIL] Declaration '{n}' depends on disallowed axiom(s): {bad.toList}"

  logInfo m!"[Axiom Audit] Audited {auditedCount} declaration(s) in RoughRicciPolytopes / Checks."
  if !violations.isEmpty then
    throwError
      m!"Axiom audit FAILED: {violations.size} declaration(s) use non-standard axioms"
  else
    logInfo
      m!"[OK] All audited declarations use only \{propext, Classical.choice, Quot.sound}."

  let wiringRootOpt ← IO.getEnv "AUDIT_WIRING_ROOT"
  let wiringReqOpt ← IO.getEnv "AUDIT_WIRING_REQUIRED"
  if let some rootStr := wiringRootOpt then
    let cleanRoot := rootStr.trimAscii.toString
    if !cleanRoot.isEmpty then
      let reqStr := (wiringReqOpt.getD "").trimAscii.toString
      let reqNames :=
        (reqStr.splitOn ",").filterMap fun s =>
          let t := s.trimAscii.toString
          if t.isEmpty then none else some t.toName
      verifyWiring env cleanRoot.toName reqNames

#audit_rrp_axioms

end RoughRicciPolytopes.Audit
