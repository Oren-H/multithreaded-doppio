module

public import ConLecheX86.M4a.Real
public import ConLecheX86.F2.Models.DefeqGLink
public import ConLecheX86.F2.Models.PropIrrelLink
public import ConLecheX86.F2.Models.FusedLink
public import ConLecheX86.F2.Models.LamWantedSpine
public import ConLecheX86.Hand.Model.ProjLazy
public import ConLecheX86.Hand.Link.ProjLazy

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def m3BodiesU5 (fe : EnvV) : Bodies where
  whnfCore := fun eager k c => ConLecheX86.Hand.Model.ProjLazy.whnfCoreBodyP fe eager k c
  whnf := M3c.whnfBodyFH fe
  infer := inferSWB fe
  inferIO := inferIOB fe
  defeq := M3c.defeqBodyBG (fun _ k => M3c.propIrrelSH k fe) (fun eager k => M3c.lazyDeltaStepFH eager k fe) fe
  inferW := fun eager k d e p => inferLamWH (probeU fe eager .infer) k d p e

theorem m3BodiesU5_fields (fe : EnvV) :
    m3BodiesU5 fe = { m3Bodies fe with
      whnfCore := fun eager k c => ConLecheX86.Hand.Model.ProjLazy.whnfCoreBodyP fe eager k c
      whnf := M3c.whnfBodyFH fe
      infer := inferSWB fe
      defeq := M3c.defeqBodyBG (fun _ k => M3c.propIrrelSH k fe) (fun eager k => M3c.lazyDeltaStepFH eager k fe) fe
      inferW := fun eager k d e p => inferLamWH (probeU fe eager .infer) k d p e } :=
  rfl

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

theorem m3BodiesU5_ok : ArmsOK m3BodiesU5 := fun {P env fe} henv =>
  { whnfCore := ConLecheX86.Hand.Link.ProjLazy.whnfCoreBodyP_spec P env fe henv
    whnf := M3c.whnfBodyFH_spec henv
    infer := inferSWB_link henv
    inferW := fun eager k hk => inferLamWH_specW henv hk
    inferIO := inferIOB_link henv
    defeq := M3c.defeqBodyBG_spec
      (fun _ _ hk => fun hs ha hb hwa hwb => M3c.propIrrelSH_spec hk hs ha hb hwa hwb)
      (fun _ _ hk henv => fun hs ha hb hwa hwb => M3c.lazyDeltaStepFH_spec hk henv hs ha hb hwa hwb) henv }

theorem theCheckerU5_pureAccepts {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theChecker m3BodiesU5 room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3BodiesU5)} {rs : List DeclH},
      frontH (knotCore m3BodiesU5) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theChecker_pureAccepts m3BodiesU5_ok hcap1 hcap2 h hpins

end ConLecheX86.Link
