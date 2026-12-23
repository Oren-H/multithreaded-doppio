-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Positivity
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The record -/

structure MemberShape where
  /-- the member's type former at its telescope, what the block's check reads
  (`reduceMember`) -/
  cvT : CValH
  /-- the member's type former as the stream declares it, what is installed -/
  declared : CValH
  /-- the member's index count -/
  nIdx : Nat
  /-- the member's constructors in block order, each with its field count -/
  ctors : List (CValH × Nat)
  deriving Repr, Inhabited

structure RecShape where
  /-- the recursor's constant -/
  cvR : CValH
  rP : Nat
  mI : Nat
  /-- the member its MAJOR names -/
  tgt : Nat
  /-- the recursor's rules as exported -/
  rules : List RecRuleH
  isK : Bool := false
  deriving Repr, Inhabited

def MemberShape.structCtor? (ms : MemberShape) : Option (CValH × Nat) :=
  match ms.ctors with
  | [c] => if ms.nIdx == 0 then some c else none
  | _ => none

structure BlockShape where
  /-- the members in block order -/
  members : List MemberShape
  /-- the block's recursors, in the stream's order -/
  recs : List RecShape
  /-- the shared parameter count -/
  nP : Nat
  /-- the recursors' fresh elimination level parameter (`large` only) -/
  elim : Handle
  /-- the result sort -/
  resSort : Handle
  /-- large eliminator -/
  large : Bool
  /-- the result sort is provably `Prop` -/
  isProp : Bool
  /-- the feature flags the members' records declare, in member order: `none`
  when no record carries them, the block then checked at the derived ones
  (`BlockShape.flagsAt`) -/
  flags : Option (List IndFlags) := none
  deriving Repr, Inhabited

/-! ## The feature flags -/

def BlockShape.derivedFlags (p : BlockShape) (i : Nat) : IndFlags :=
  let sf : Bool × Bool := match p.members[i]? with
    | some ms =>
      match ms.ctors with
      | [c] => (ms.nIdx == 0, c.2 == 0)
      | _ => (false, false)
    | none => (false, false)
  let isK : Bool := if p.members.length == 1 then (if p.isProp then sf.2 else false) else false
  { isImpredicative := p.isProp
    isK := isK
    hasProjections := sf.1
    hasEta := sf.1
    hasLargeElim := p.large }

def BlockShape.flagsAt (p : BlockShape) (i : Nat) : IndFlags :=
  match p.flags with
  | some fl => fl.getD i default
  | none => p.derivedFlags i

def BlockShape.noRules (p : BlockShape) : Bool :=
  match p.flags with
  | some _ => if p.large then false else true
  | none => false

def BlockShape.boundedProp (p : BlockShape) : Bool :=
  if p.isProp then
    if p.large then false
    else if (p.flagsAt 0).isImpredicative then false
    else true
  else false

def BlockShape.projAllowed (p : BlockShape) (i : Nat) : Bool :=
  (p.flagsAt i).hasProjections

def projMembersFrom (p : BlockShape) : Nat → List MemberShape → List MemberShape
  | _, [] => []
  | i, ms :: rest =>
    if p.projAllowed i then ms :: projMembersFrom p (i + 1) rest else projMembersFrom p (i + 1) rest

def BlockShape.projMembers (p : BlockShape) : List MemberShape :=
  projMembersFrom p 0 p.members

def BlockShape.formers (p : BlockShape) : List CValH := p.members.map (·.cvT)

def BlockShape.memberCtors (p : BlockShape) : List (List (CValH × Nat)) :=
  p.members.map (·.ctors)

def BlockShape.ctorGroups (p : BlockShape) : List (Handle × List (CValH × Nat)) :=
  p.members.map fun ms => (ms.cvT.name, ms.ctors)

def numCtorsOf : List MemberShape → Nat
  | [] => 0
  | ms :: rest => ms.ctors.length + numCtorsOf rest

def BlockShape.k (p : BlockShape) : Nat := p.members.length

def BlockShape.numCtors (p : BlockShape) : Nat := numCtorsOf p.members

def BlockShape.memberNames (p : BlockShape) : List Handle := p.members.map (·.cvT.name)

def BlockShape.nIdxs (p : BlockShape) : List Nat := p.members.map (·.nIdx)

def BlockShape.lps (p : BlockShape) : List Handle :=
  match p.members with
  | [] => []
  | m :: _ => m.cvT.levelParams

def BlockShape.allCtors (p : BlockShape) : List (CValH × Nat) :=
  (p.members.map (·.ctors)).flatten

def BlockShape.rulePrefixAt (p : BlockShape) (r : Nat) : Nat :=
  match p.recs[r]? with
  | some rc => rc.rP
  | none => 0

def BlockShape.majorIdxAt (p : BlockShape) (r : Nat) : Nat :=
  match p.recs[r]? with
  | some rc => rc.mI
  | none => 0

def BlockShape.withSort (p : BlockShape) (s : Handle) : AM σ BlockShape := do
  let z ← zeroLevel
  let eq ← lvlEq? s z
  let isProp : Bool := match eq with
    | some true => true
    | some false => false
    | none => false
  pure { p with resSort := s, isProp := isProp }

/-! ## Recognition -/

def blockSplitRecs : List CInfoH →
    Option (List (CValH × Nat × Nat × Bool × List RecRuleH))
  | [] => some []
  | .recInfo cvR mI rP isK rules :: rest =>
    match blockSplitRecs rest with
    | some rs => some ((cvR, mI, rP, isK, rules) :: rs)
    | none => none
  | _ :: _ => none

def blockSplitCtors : List CInfoH →
    Option (List (CValH × Nat × Nat) ×
      List (CValH × Nat × Nat × Bool × List RecRuleH))
  | .ctorInfo cvC nP nF _ :: rest =>
    match blockSplitCtors rest with
    | some q => some ((cvC, nP, nF) :: q.1, q.2)
    | none => none
  | rest =>
    match blockSplitRecs rest with
    | some rs => some ([], rs)
    | none => none

def blockSplit : List CInfoH →
    Option (List CValH × List (CValH × Nat × Nat) ×
      List (CValH × Nat × Nat × Bool × List RecRuleH))
  | .indInfo cvT _ :: rest =>
    match blockSplit rest with
    | some q => some (cvT :: q.1, q.2)
    | none => none
  | rest =>
    match blockSplitCtors rest with
    | some q => some ([], q.1, q.2)
    | none => none

def recTargetOf (names : List Handle) (mI : Nat) (ty : Handle) : AM σ Nat := do
  let none' : Nat := names.length
  match ← stripPis mI ty with
  | none => pure none'
  | some q =>
    if (← tagOf q.2) == ETag.forallE then
      match ← viewBind q.2 with
      | none => failDanglingE
      | some (dom, _) => do
        let hd ← getAppFn coreWalkFuel dom
        if (← tagOf hd) == ETag.const then
          match ← viewConst hd with
          | none => failDanglingE
          | some (n, _) =>
            match names.findIdx? (· == n) with
            | some t => pure t
            | none => pure none'
        else pure none'
    else pure none'

def recCountsError : CheckError :=
  .invalid "the argument counts of a recursor do not fit the block"

def blockCounts (nPd k nC nR : Nat) (cvT : CValH) (r : Option (Nat × Nat)) :
    AM σ (Except CheckError (Nat × Nat)) := do
  let (bs, res) ← piBinders coreWalkFuel cvT.type
  match ← view res with
  | .sort _ =>
    let n := bs.length
    if nPd ≤ n then pure (.ok (nPd, n - nPd))
    else pure (.error (.invalid "inductive type declares more parameters than its type has binders"))
  | _ =>
    match r with
    | none => pure (.error (.invalid "no recursor of the block eliminates the inductive type"))
    | some (mI, rP) =>
      let ck ← addWord nC k
      if rP < ck || mI < rP then pure (.error recCountsError)
      else if rP - ck == nPd then pure (.ok (nPd, mI - rP))
      else if k < nR then
        let s ← addWord (← addWord nPd nR) nC
        if s ≤ rP then pure (.ok (nPd, mI - rP))
        else pure (.error recCountsError)
      else pure (.error recCountsError)

def ctorMember? (names : List Handle) (lvls : Handle) (nP : Nat) (c : CValH × Nat) :
    AM σ (Option Nat) := do
  match ← stripPis (nP + c.2) c.1.type with
  | none => pure none
  | some q => do
    let hd ← getAppFn coreWalkFuel q.2
    memberIdxAt? names lvls hd

def blockGroups (names : List Handle) (lvls : Handle) (nP k : Nat)
    (cs : List (CValH × Nat)) : AM σ (List (List (CValH × Nat))) := do
  if k == 1 then pure [cs]
  else
    (List.range k).mapM fun m =>
      cs.filterM fun c => do
        match ← ctorMember? names lvls nP c with
        | some t => pure (t == m)
        | none => pure false

def blockRecLpsOk (p : BlockShape) : Bool :=
  let lps := p.lps
  p.recs.all fun rc =>
    if p.large then rc.cvR.levelParams == p.elim :: lps
    else rc.cvR.levelParams == lps

def blockRecNameSetOk (members : List MemberShape) (recs : List RecShape) : AM σ Bool := do
  let want ← members.mapM fun ms => do internNNode (.str ms.cvT.name (← internS "rec"))
  let got := recs.map (·.cvR.name)
  pure (got.length == want.length &&
    want.all (fun n => got.contains n) && got.all (fun n => want.contains n))

def blockRecNamesUnreserved : List RecShape → AM σ Bool
  | [] => pure true
  | rc :: rest => do
    if ← reservedRecName rc.cvR.name then pure false
    else blockRecNamesUnreserved rest

def blockMemberCounts (nPd k nC : Nat) (names : List Handle)
    (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) :
    Nat → List CValH → AM σ (Except CheckError (List Nat))
  | _, [] => pure (.ok [])
  | m, cvT :: ts => do
    let q ← rs.findM? fun q => do pure ((← recTargetOf names q.2.1 q.1.type) == m)
    let r : Option (Nat × Nat) := match q with
      | some q => some (q.2.1, q.2.2.1)
      | none => none
    match ← blockCounts nPd k nC rs.length cvT r with
    | .error e => pure (.error e)
    | .ok c =>
      match ← blockMemberCounts nPd k nC names rs (m + 1) ts with
      | .error e => pure (.error e)
      | .ok ns => pure (.ok (c.2 :: ns))

def blockFlagRecs : List CInfoH → List (Option IndFlags)
  | .indInfo _ caps :: rest => caps.flags :: blockFlagRecs rest
  | _ => []

def blockFlagsOf (block : List CInfoH) : Option (List IndFlags) :=
  (blockFlagRecs block).mapM id

def readBlockShape (nPd : Nat) (block : List CInfoH) :
    AM σ (Except CheckError BlockShape) := do
  match blockSplit block with
  | none => pure (.error (.invalid
      "inductive block: its records are not the inductive types, then the constructors, then the recursors"))
  | some (cvTs, cs, rs) =>
    match cvTs, rs with
    | cvT0 :: _, (cvR0, _, _, _, _) :: _ =>
      let names := cvTs.map (·.name)
      let k := cvTs.length
      match ← blockMemberCounts nPd k cs.length names rs 0 cvTs with
      | .error e => pure (.error e)
      | .ok nIdxs =>
        let lps := cvT0.levelParams
        let nP := nPd
        if !(cvTs.all fun c => c.levelParams == lps) then
          pure (.error (.invalid
            "inductive type declares other universe parameters than the block's first type"))
        else if !(cs.all fun c => c.2.1 == nP) then
          pure (.error (.invalid "constructor declares another parameter count than the block"))
        else if !(cs.all fun c => c.1.levelParams == lps) then
          if k == 1 then
            pure (.error (.invalid "constructor declares other universe parameters than its type"))
          else
            pure (.error (.invalid
              "constructor declares other universe parameters than the block's inductive types"))
        else
          let s ← match ← stripPis (nP + nIdxs.headD 0) cvT0.type with
            | some q => do
              match ← view q.2 with
              | .sort s => pure s
              | _ => zeroLevel
            | none => zeroLevel
          let z ← zeroLevel
          let eq ← lvlEq? s z
          let isProp : Bool := match eq with
            | some true => true
            | some false => false
            | none => false
          let ctors : List (CValH × Nat) := cs.map fun c => (c.1, c.2.2)
          let lvls ← paramLevels lps
          let groups ← blockGroups names lvls nP k ctors
          let members : List MemberShape := ((cvTs.zip nIdxs).zip groups).map
            fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩
          let recsL ← rs.mapM fun r => do
            let tgt ← recTargetOf names r.2.1 r.1.type
            pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : RecShape)
          let large? : Option Handle := match cvR0.levelParams with
            | [] => none
            | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
          match large? with
          | some elim => pure (.ok ⟨members, recsL, nP, elim, s, true, isProp, none⟩)
          | none => do
            let anon ← internNNode .anonymous
            pure (.ok ⟨members, recsL, nP, anon, s, false, isProp, none⟩)
    | [], _ => pure (.error (.invalid "inductive block declares no inductive type"))
    | _ :: _, [] => pure (.error (.invalid
        "inductive block carries no recursor records; the input must carry the recursors of every inductive block"))

def readBlock (nPd : Nat) (block : List CInfoH) : AM σ (Except CheckError BlockShape) := do
  match ← readBlockShape nPd block with
  | .error e => pure (.error e)
  | .ok p => pure (.ok { p with flags := blockFlagsOf block })

end ConLecheX86.Model.Ind
